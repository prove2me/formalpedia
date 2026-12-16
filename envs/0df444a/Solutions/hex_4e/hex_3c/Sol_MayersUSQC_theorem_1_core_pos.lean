-- Prove2me | solution 1 for MayersUSQC.theorem_1_core_pos
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T23:54:39.408189+00:00
-- url     : https://prove2.me/submissions/b9c12f88-4520-44be-95eb-2049addeed74

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling
import Theorems.hex_0d.hex_8f.Thm_MayersUSQC_proposition_4
import Theorems.hex_29.hex_be.Thm_MayersUSQC_lemma_6
import Theorems.hex_c9.hex_ca.Thm_MayersUSQC_mod_bad_code_mass
import Theorems.hex_47.hex_e0.Thm_MayersUSQC_sphere_key_l1

open MayersUSQC Matrix Classical
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 800000
private lemma finitePub (N : ℕ) : Finite (PubPre N) := by
  apply Finite.of_injective (fun q : PubPre N => (q.a,q.b,q.R,q.gR,q.D,q.hR))
  rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
  simp

private noncomputable def weigh {X : Type} [Fintype X] (f p : X → ℝ) := ∑ x, f x * p x

private lemma weighSum {X I : Type} [Fintype X] [Fintype I] (f : X → ℝ) (p : X → I → ℝ) :
    weigh f (fun x => ∑ i, p x i) = ∑ i, weigh f (fun x => p x i) := by
  unfold weigh
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma weighHit {X : Type} [Fintype X] [DecidableEq X] (f : X → ℝ) (y : X) (a : ℝ) :
    weigh f (fun x => if y = x then a else 0) = f y * a := by
  simp [weigh, mul_ite]

private lemma finitePre (N : ℕ) : Finite (ModPre N) := by
  apply Finite.of_injective (fun q : ModPre N => (q.bt, q.a, q.R, q.h, q.gEbar))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp

private lemma unitBB {N : ℕ} (x : Fin N → ZMod 2) (bt : Fin N → Bool) :
    star (bb84 x bt) ⬝ᵥ bb84 x bt = 1 := by
  have hu (b : ZMod 2) (a : Bool) :
      ∑ y, star (qubitState b a y) * qubitState b a y = 1 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
    have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
    have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
    rw [h0,h1]
    have h : b = 0 ∨ b = 1 := by revert b; decide
    rcases h with rfl | rfl <;> cases a <;> simp [qubitState] <;>
      field_simp <;> ring_nf <;> simp [hs]
  unfold dotProduct bb84
  simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => star (qubitState (x i) (bt i) y) * qubitState (x i) (bt i) y)]
  exact Finset.prod_eq_one fun i _ => hu _ _

private lemma mass {N : ℕ} {rule : CodeRule N} {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (bt a : Fin N → Bool) (x : Fin N → ZMod 2) :
    ∑ h, (expectation (bb84 x a) (A.Mh bt h)).re = 1 := by
  unfold expectation
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, (A.Mh_povm bt).2,
    Matrix.one_mulVec, unitBB, Complex.one_re]

section
variable {N : ℕ} {rule : CodeRule N} {J : Type} [Fintype J]
private lemma modPositive (P : Params) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (A : EveBobAttack N rule J) (x) : 0 ≤ modLaw P rule A x := by
  unfold modLaw
  repeat' (apply Finset.sum_nonneg; intro _ _)
  dsimp only
  split
  · apply mul_nonneg
    · unfold tapePrior
      have : 0 ≤ 1 - P.pT := sub_nonneg.mpr hpT1
      positivity
    exact ((A.M_psd _ _).dotProduct_mulVec_nonneg _).1
  exact le_rfl

private lemma normMod [Fintype (ModPre N)] (P : Params) (A : EveBobAttack N rule J) :
    weigh (fun _ => 1) (modLaw P rule A) = 1 := by
  unfold modLaw
  rw [weighSum]
  simp only [weighSum, weighHit, one_mul]
  have hs (bt a : Fin N → Bool) (R : Finset (Fin N)) (g : Fin N → ZMod 2) (h : Outcome N) :
      let q := modPre bt a R g h
      let s := rule.F q.toPub *ᵥ (fun i => g i.1)
      (∑ K : Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet (ZMod 2), ∑ j : J,
        tapePrior P.pT R * ((2:ℝ)^(rule.m0 q.toPub * q.toPub.nE))⁻¹ *
        (star (bb84 g a) ⬝ᵥ (A.M ⟨q,s,K⟩ j *ᵥ bb84 g a)).re) =
      tapePrior P.pT R * (expectation (bb84 g a) (A.Mh bt h)).re := by
    intro q s
    have hc : (Fintype.card (Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet (ZMod 2)) : ℝ) =
        2^(rule.m0 q.toPub * q.toPub.nE) := by
      change (Fintype.card (Fin (rule.m0 q.toPub) → q.toPub.keySet → ZMod 2) : ℝ) = _
      simp [ZMod.card, PubPre.nE, ← pow_mul, Nat.mul_comm]
    conv_lhs =>
      enter [2,K]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, A.marginal]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    change _ * (_ * _ * (expectation (bb84 g a) (A.Mh bt h)).re) = _
    field_simp
  simp_rw [hs]
  have hsum (bt a : Fin N → Bool) (R : Finset (Fin N)) (g : Fin N → ZMod 2) :
      ∑ h, tapePrior P.pT R * (expectation (bb84 g a) (A.Mh bt h)).re = tapePrior P.pT R := by
    rw [← Finset.mul_sum, mass, mul_one]
  simp_rw [hsum]
  have hr := Finset.sum_pow_mul_eq_add_pow P.pT (1-P.pT) (Finset.univ : Finset (Fin N))
  simp [show P.pT + (1-P.pT) = 1 by ring] at hr
  have hh : (∑ R : Finset (Fin N), tapePrior P.pT R) = ((1/2:ℝ)^N)^3 := by
    unfold tapePrior
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hr]; ring
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hh]
  simp [ZMod.card]; field_simp
end
section
variable {N : ℕ} {rule : CodeRule N} {J bS e : Type} [Fintype bS] [DecidableEq bS]
  [Fintype e] [DecidableEq e] [Fintype J]
  (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (hB : IsBobDetector B)
  (S : EveStrategy N rule bS e J)

private def forget (v : ModView N rule J) : OrigView N rule J :=
  (⟨v.1.1.toPub,v.1.2⟩,v.2)

private noncomputable def lower (P : Params) (X1 : PubPre N → Prop)
    (x : KeyView (ModView N rule J) (modLen rule)) :
    KeyView (OrigView N rule J) (finalLen P rule X1) :=
  ⟨forget x.1, finalKey P rule X1 (forget x.1) x.2⟩

private noncomputable def lifted (S : EveStrategy N rule bS e J) (hb : IsBobDetector B) : EveBobAttack N rule J where
  M c j := S.Vᴴ * (B c.1.bt c.1.h ⊗ₖ S.meas ⟨c.1.toPub,c.2⟩ j) * S.V
  Mh bt h := S.Vᴴ * (B bt h ⊗ₖ (1 : Matrix e e ℂ)) * S.V
  Mh_povm bt := by
    constructor
    · intro h
      exact (((hb bt).1 h).kronecker Matrix.PosSemidef.one).conjTranspose_mul_mul_same _
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hh : ∑ h, B bt h ⊗ₖ (1 : Matrix e e ℂ) = (∑ h, B bt h) ⊗ₖ (1 : Matrix e e ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [hh, (hb bt).2, one_kronecker_one, Matrix.mul_one, S.isometry]
  M_psd c j := (((hb _).1 _).kronecker ((S.meas_povm _).1 j)).conjTranspose_mul_mul_same _
  marginal c := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 2
    rw [← (S.meas_povm ⟨c.1.toPub,c.2⟩).2]
    ext i j
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

private lemma publicEq (bt a : Fin N → Bool) (R : Finset (Fin N))
    (g : Fin N → ZMod 2) (h : Outcome N) :
    (modPre bt a R g h).toPub = pubPre a (flipOutside bt R) R g h := by
  unfold ModPre.toPub modPre pubPre
  dsimp only
  congr 1
  funext i
  by_cases hi : i ∈ R <;> simp [restrictOutcome, maskOn, PubPre.keySet,hi]

private def flipE (R : Finset (Fin N)) : (Fin N → Bool) ≃ (Fin N → Bool) :=
  Function.Involutive.toPerm (flipOutside · R) (by
    intro b; funext i; by_cases hi : i ∈ R <;> simp [flipOutside,hi])
private lemma transferLaw [Fintype (ModPre N)] [Fintype (PubPre N)]
    (P : Params) (X1 : PubPre N → Prop)
    (f : KeyView (OrigView N rule J) (finalLen P rule X1) → ℝ) :
    weigh f (origLaw P rule X1 B S true) =
    weigh (fun x => f (lower P X1 x)) (modLaw P rule (lifted B S hB)) := by
  unfold origLaw modLaw
  rw [weighSum, weighSum (fun x => f (lower P X1 x))]
  simp only [weighSum, weighHit, if_true]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R _
  rw [← Equiv.sum_comp (flipE R)]
  refine Finset.sum_congr rfl fun bt _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun h _ => ?_
  let term (p : PubPre N) :=
    let gE : p.keySet → ZMod 2 := fun i => g i.1
    let s := rule.F p *ᵥ gE
    let ψ := S.V *ᵥ bb84 g a
    ∑ K : Matrix (Fin (rule.m0 p)) p.keySet (ZMod 2), ∑ j : J,
      let v : OrigView N rule J := (⟨p,s,K⟩,j)
      f ⟨v,finalKey P rule X1 v (K *ᵥ gE)⟩ * (tapePrior P.pT R * ((2:ℝ)^(rule.m0 p * p.nE))⁻¹ *
        (star ψ ⬝ᵥ ((B bt h ⊗ₖ S.meas ⟨p,s,K⟩ j) *ᵥ ψ)).re)
  have hf : flipOutside (flipE R bt) R = bt := (flipE R).left_inv bt
  rw [hf]
  change term (pubPre a (flipOutside bt R) R g h) = _
  rw [← publicEq]
  unfold term
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [lower, forget, lifted]
  rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl
end
private lemma testWeights (m : ℕ) (p : Bits m → ℝ) (hp : ∀ k, 0 ≤ p k)
    (r η : ℝ) (hr : 0 < r) (he : 0 ≤ η) :
    ∃ z : Bits m → ℝ, (∑ k, z k) = 0 ∧ (∀ k, |z k| ≤ 2*(1+r)) ∧
      r * (∑ k, if ¬ |p k / (∑ l, p l) - ((2:ℝ)^m)⁻¹| ≤ ((2:ℝ)^m)⁻¹ * (η+r)
        then p k else 0) ≤ ∑ k, z k * p k := by
  let S := ∑ k, p k
  let n := (2:ℝ)^m
  let w := n⁻¹ * S
  let u := fun k => if w ≤ p k then (1:ℝ) else -1
  let a := n⁻¹ * (∑ k, u k)
  have hn : 0 < n := by unfold n; positivity
  have card : ((Finset.univ : Finset (Bits m)).card : ℝ) = n := by simp [n,Bits,ZMod.card]
  have hu (k) : |u k| ≤ 1 := by unfold u; split <;> norm_num
  have ha : |a| ≤ 1 := by
    unfold a
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn, mul_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hu k).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card]
  refine ⟨fun k => (1+r)*(u k-a), ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card]
    unfold a
    rw [mul_inv_cancel_left₀ hn.ne',sub_self,mul_zero]
  · intro k
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1+r), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hu k])) (by positivity)
  have eq : ∑ k, (1+r)*(u k-a)*p k = ∑ k, (1+r)*|p k-w| := by
    have d (k) : |p k-w| = u k * (p k-w) := by
      unfold u
      split
      · next h => rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
      · next h => rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    simp only [d, mul_assoc, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    unfold a w S
    ring
  rw [eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  split
  next h =>
    have hs : 0 ≤ S := Finset.sum_nonneg fun l _ => hp l
    have h1 := mul_le_mul_of_nonneg_right (le_of_not_ge h) hs
    have h2 : w*r ≤ |p k-w| := by
      rcases hs.eq_or_lt with hz|hz
      · simp [w, ← hz]
      change n⁻¹ * (η+r) * S ≤ |p k/S - n⁻¹| * S at h1
      rw [← abs_of_pos hz, ← abs_mul, abs_of_pos hz, sub_mul, div_mul_cancel₀ _ hz.ne'] at h1
      unfold w
      linarith [mul_nonneg (mul_nonneg (inv_pos.mpr hn).le he) hs]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (p k-w)) hr.le]
  next => rw [mul_zero]; positivity

private lemma constants (γ η r : ℝ) (hg : 0 < γ) (he : η = 2 * Real.sqrt γ + γ)
    (hr : 0 < r) (hs : r^2 = 2*η) (h : η+2*r < 1) :
    2*(1+r)*(η+γ) ≤ r*(η+2*r) := by
  have hη : 0 < η := by rw [he]; positivity
  have ht : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hg
  have ht2 := Real.sq_sqrt hg.le
  have hr' : r < 1/2 := by linarith
  have he' : η < 1/4 := by nlinarith
  have ht' : Real.sqrt γ < 1/4 := by linarith
  have hγ : 4*γ ≤ η := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hγ hr.le]

private lemma coarse {V : Type} [Fintype V] {m : V → ℕ} (p : KeyView V m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (valid dist : V → Prop)
    (r η : ℝ) (hr : 0 < r) (he : 0 ≤ η) :
    ∃ f : KeyView V m → ℝ,
      r * probEvent p (fun x => valid x.1 ∧ ¬ IsInformative p (η+r) x) ≤ weigh f p ∧
      (∀ v, ¬ valid v → ∀ k, f ⟨v,k⟩ = 0) ∧
      (∀ v, valid v → ¬ dist v → ∀ k, f ⟨v,k⟩ = r) ∧
      (∀ v, valid v → dist v → (∑ k, f ⟨v,k⟩) = 0 ∧ ∀ k, |f ⟨v,k⟩| ≤ 2*(1+r)) := by
  choose z hz using fun v : V => testWeights (m v) (fun k => p ⟨v,k⟩) (fun _ => hp _) r η hr he
  let f := fun x : KeyView V m => if valid x.1 then (if dist x.1 then z x.1 x.2 else r) else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · unfold probEvent weigh
    rw [tsum_fintype, Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : valid v
    · by_cases hd : dist v
      · simp only [hv, true_and, f, hd, if_true, IsInformative, condKey, probView]
        have h := (hz v).2.2
        exact h
      simp only [hv, true_and, f, hd, if_false, if_true, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ hr.le
      split
      · exact le_rfl
      exact hp _
    simp [hv,f]
  · intro v h k; simp [f,h]
  · intro v h d k; simp [f,h,d]
  · intro v h d
    simp only [f,h,d,if_true]
    exact ⟨(hz v).1,(hz v).2.1⟩

private lemma linearBound {I : Type} [Fintype I] (z p : I → ℝ) (c C T : ℝ)
    (hz : ∑ k, z k = 0) (hb : ∀ k, |z k| ≤ C) (hC : 0 ≤ C)
    (h : ∑ k, |p k-c| ≤ T) : ∑ k, z k * p k ≤ C*T := by
  have hh : ∑ k, z k * (p k-c) = ∑ k, z k * p k := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  rw [← hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hC)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb k) (abs_nonneg _)

private lemma validSum {N : ℕ} {rule : CodeRule N} {J : Type} (P : Params)
    (X1 : PubPre N → Prop) (v : OrigView N rule J) (hv : Valid P rule X1 v.1.1)
    (f : Bits (finalLen P rule X1 v) → ℝ) :
    ∑ k, f (finalKey P rule X1 v k) = ∑ k, f k := by
  have hl : finalLen P rule X1 v = rule.m0 v.1.1 := if_pos hv
  have hi : Function.Injective (finalKey P rule X1 v) := by
    intro k l h
    funext i
    have eq := congrFun h (⟨i.val,by rw [hl]; exact i.isLt⟩ : Fin (finalLen P rule X1 v))
    simpa only [finalKey, dif_pos hv] using eq
  have hb := (Fintype.bijective_iff_injective_and_card (finalKey P rule X1 v)).mpr
    ⟨hi,by rw [hl]⟩
  exact Equiv.sum_comp (Equiv.ofBijective _ hb) f
private lemma eventSum {V : Type} [Fintype V] {m : V → ℕ}
    (p : KeyView V m → ℝ) (E : V → Prop) [DecidablePred E] :
    probEvent p (fun x => E x.1) = ∑ v, if E v then probView p v else 0 := by
  classical
  unfold probEvent
  rw [tsum_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : E v <;> simp [h, probView]

section
variable {N : ℕ} {rule : CodeRule N} {J : Type} [Fintype J]

private def distant (rule : CodeRule N) (P : Params) (v : OrigView N rule J) : Prop :=
  dWGe (rule.F v.1.1) v.1.2.2 (2 * (dPlus P P.ε v.1.1 : ℝ))

private lemma fineBound [Fintype (ModPre N)] (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (hτ : 0 < P.τ) (X1 : PubPre N → Prop)
    (A : EveBobAttack N rule J)
    (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r)
    (hγeq : γ = Real.sqrt (fictiveMu P.δ P.pT (1-P.pT) P.ε P.nOmin))
    (f : KeyView (OrigView N rule J) (finalLen P rule X1) → ℝ)
    (h0 : ∀ v, ¬ Valid P rule X1 v.1.1 → ∀ k, f ⟨v,k⟩ = 0)
    (h1 : ∀ v, Valid P rule X1 v.1.1 → ¬ distant rule P v → ∀ k, f ⟨v,k⟩ = r)
    (h2 : ∀ v, Valid P rule X1 v.1.1 → distant rule P v →
      (∑ k, f ⟨v,k⟩) = 0 ∧ ∀ k, |f ⟨v,k⟩| ≤ 2*(1+r)) :
    weigh (fun x => f (lower P X1 x)) (modLaw P rule A) ≤
      r * (2:ℝ)^(-(P.τ * P.nEmin)) + 2*(1+r)*((2*Real.sqrt γ + γ)+γ) := by
  let p := modLaw P rule A
  let η := 2*Real.sqrt γ + γ
  have he : 0 < η := by unfold η; positivity
  let C := 2*(1+r)
  have hc : 0 < C := by unfold C; positivity
  let bad := fun v : ModView N rule J => X2' P rule v.1.1.toPub ∧ X3 P rule v.1.1.toPub ∧
    ¬ distant rule P (forget v)
  let miss := fun v : ModView N rule J => PT P v.1.1.toPub ∧ P.nOmin ≤ v.1.1.toPub.nOmega ∧
    ¬ SmallSphere P rule A γ (dPlus P P.ε v.1.1.toPub) v
  have hb : probEvent p (fun x => bad x.1) ≤ (2:ℝ)^(-(P.τ * P.nEmin)) :=
    mod_bad_code_mass N P hδ hpT hpT1 hε hτ rule A
  have hm : probEvent p (fun x => miss x.1) ≤ γ := by
    unfold miss
    rw [hγeq]
    exact lemma_6 N P hδ hpT hpT1 hε rule A
  rw [eventSum p bad] at hb
  rw [eventSum p miss] at hm
  have ht : (∑ v, probView p v) = 1 := by
    have hh := normMod P A
    unfold weigh at hh
    simp only [one_mul, Fintype.sum_sigma] at hh
    exact hh
  unfold weigh
  rw [Fintype.sum_sigma]
  refine le_trans (b := ∑ v, (r * (if bad v then probView p v else 0) +
    C * (η*probView p v + (if miss v then probView p v else 0)))) ?_ ?_
  · apply Finset.sum_le_sum
    intro v _
    let z := fun k : Bits (modLen rule v) => f (lower P X1 ⟨v,k⟩)
    let a := fun k : Bits (modLen rule v) => p ⟨v,k⟩
    have ha (k) : 0 ≤ a k := modPositive P hpT hpT1 A _
    have hv : 0 ≤ probView p v := Finset.sum_nonneg fun k _ => ha k
    have hb' : 0 ≤ r * (if bad v then probView p v else 0) := by split <;> positivity
    have hm' : 0 ≤ (if miss v then probView p v else 0) := by split <;> positivity
    have hu : 0 ≤ C * (η*probView p v + (if miss v then probView p v else 0)) :=
      mul_nonneg hc.le (add_nonneg (mul_nonneg he.le hv) hm')
    change ∑ k, z k * a k ≤ _
    by_cases hd : Valid P rule X1 (forget v).1.1
    swap
    · have hz (k) : z k = 0 := h0 _ hd _
      simp only [hz,zero_mul,Finset.sum_const_zero]
      exact add_nonneg hb' hu
    by_cases hw : distant rule P (forget v)
    swap
    · have hz (k) : z k = r := h1 _ hd hw _
      have hbad : bad v := ⟨hd.2.2.1,hd.2.2.2,hw⟩
      simp only [hz,← Finset.mul_sum, if_pos hbad]
      exact le_add_of_nonneg_right hu
    obtain ⟨hz,hz'⟩ := h2 _ hd hw
    have hz0 : ∑ k, z k = 0 :=
      (validSum P X1 (forget v) hd (fun k => f ⟨forget v,k⟩)).trans hz
    apply le_add_of_nonneg_of_le hb'
    have aux : ∃ c : ℝ, ∑ k, |a k-c| ≤ η*probView p v + (if miss v then probView p v else 0) := by
      have hh : ∑ k, |a k-0| = probView p v := by
        simp only [sub_zero,abs_of_nonneg (ha _)]
        rfl
      by_cases hm0 : miss v
      · exact ⟨0,by rw [hh, if_pos hm0]; exact le_add_of_nonneg_left (by positivity)⟩
      rcases hv.eq_or_lt with hzero|hpos
      · exact ⟨0,by rw [hh,← hzero, if_neg hm0]; simp⟩
      have hs : SmallSphere P rule A γ (dPlus P P.ε v.1.1.toPub) v :=
        Classical.byContradiction fun h => hm0 ⟨hd.1,hd.2.2.2.2.1,h⟩
      obtain ⟨c,hc'⟩ := sphere_key_l1 N P hδ hpT hpT1 hε rule A γ hγ v hpos hs hw
      exact ⟨c,hc'.trans (le_add_of_nonneg_right hm')⟩
    obtain ⟨c,hh⟩ := aux
    exact linearBound z a c C _ hz0 (fun _ => hz' _) hc.le hh
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ht, mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left hb hr.le)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hc.le)
end

private lemma fromTransfer {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (g : Y → X) (hq : ∀ y, 0 ≤ q y) (ht : weigh (fun _ => 1) q = 1)
    (he : ∀ f, weigh f p = weigh (fun y => f (g y)) q) :
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 := by
  constructor
  · intro x
    have h := he (fun z => if z = x then 1 else 0)
    simp only [weigh, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [h]
    apply Finset.sum_nonneg
    intro y _
    split
    · exact hq _
    exact le_rfl
  · simpa [weigh] using (he (fun _ => 1)).trans ht

theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (hB : IsBobDetector B)
    (hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) (hmmax : 0 < P.mmax) :
    let μ := fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin
    let γ := Real.sqrt μ
    let η := 2 * Real.sqrt γ + γ
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let ξ := γ + lam + η + 2 * Real.sqrt (2 * η)
    let σ := η + Real.sqrt (2 * η)
    IsKeyViewLaw (origLaw P rule X1 B S false) ∧
    (∀ v : OrigView N rule J, finalLen P rule X1 v ≤ P.mmax) ∧
    probEvent (origLaw P rule X1 B S false)
      (fun x => Valid P rule X1 x.1.1.1 ∧
        ¬ IsInformative (origLaw P rule X1 B S false) σ x) ≤ ξ := by

  intro μ γ η lam ξ σ
  let : Fintype (ModPre N) := @Fintype.ofFinite _ (finitePre N)
  let : Fintype (PubPre N) := @Fintype.ofFinite _ (finitePub N)
  rw [← proposition_4 N P hδ hpT hpT1 hε hτ rule X1 B hB hdet S]
  let p := origLaw P rule X1 B S true
  let A := lifted B S hB
  have tr : ∀ f, weigh f p = weigh (fun y => f (lower P X1 y)) (modLaw P rule A) :=
    transferLaw B hB S P X1
  obtain ⟨hp,ht⟩ := fromTransfer p (modLaw P rule A) (lower P X1)
    (modPositive P hpT hpT1 A) (normMod P A) tr
  refine ⟨⟨hp,Set.toFinite _,by rw [tsum_fintype]; exact ht⟩,?_,?_⟩
  · intro v
    unfold finalLen
    split
    · next h => exact h.2.2.2.2.2
    exact Nat.zero_le _
  have hμ : 0 < μ := Real.exp_pos _
  have hg : 0 < γ := Real.sqrt_pos.mpr hμ
  have he : 0 < η := by unfold η; positivity
  have hl : 0 < lam := by unfold lam; positivity
  let r := Real.sqrt (2*η)
  have hr : 0 < r := by unfold r; positivity
  by_cases h : η+2*r < 1
  · obtain ⟨f,hf,h0,h1,h2⟩ := coarse p hp (fun v => Valid P rule X1 v.1.1)
      (distant rule P) r η hr he.le
    apply le_of_mul_le_mul_left _ hr
    refine hf.trans ((tr f).trans_le ?_)
    refine (fineBound P hδ hpT hpT1 hε hτ X1 A γ r hg hr rfl f h0 h1 h2).trans ?_
    have hc := constants γ η r hg rfl hr (Real.sq_sqrt (by positivity)) h
    change r*lam + 2*(1+r)*(η+γ) ≤ r*(γ+lam+η+2*r)
    linarith [mul_pos hr hg]
  · unfold probEvent
    rw [tsum_fintype]
    refine le_trans (b := ∑ x, p x) (Finset.sum_le_sum fun x _ => ?_) ?_
    · split
      · exact le_rfl
      exact hp _
    rw [ht]
    change 1 ≤ γ+lam+η+2*r
    linarith

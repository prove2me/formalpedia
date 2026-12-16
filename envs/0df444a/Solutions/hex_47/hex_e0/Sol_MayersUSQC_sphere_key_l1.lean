-- Prove2me | solution 1 for MayersUSQC.sphere_key_l1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T23:39:52.650195+00:00
-- url     : https://prove2.me/submissions/767d546a-08e9-41ab-a450-a847acb77899

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified

open MayersUSQC Matrix
open scoped ComplexOrder
set_option maxHeartbeats 800000

private abbrev Bit := ZMod 2
private noncomputable def χ (b : Bit) : ℂ := if b = 0 then 1 else -1

private lemma bitCases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

private lemma chiAdd (x y : Bit) : χ (x + y) = χ x * χ y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [χ, CharTwo.add_eq_zero]

private lemma chiStar (x : Bit) : star (χ x) = χ x := by unfold χ; split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma chiDot (x y : ι → Bit) : χ (x ⬝ᵥ y) = ∏ i, χ (x i * y i) := by
  unfold dotProduct
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chiAdd, ih]

private lemma orth (y : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) = if y = 0 then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  split
  · rename_i h
    simp [h, χ]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change y i ≠ 0 at hi
    simp_rw [chiDot]
    rw [← Fintype.prod_sum (fun j (b : Bit) => χ (b * y j))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv (fun b => χ (b * y i)), Fin.sum_univ_two]
    change χ (0 * y i) + χ (1 * y i) = 0
    simp [χ, hi]

private lemma delta (y z : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) * χ (x ⬝ᵥ z) =
      if y = z then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  have eq : y + z = 0 ↔ y = z := by simp [funext_iff, CharTwo.add_eq_zero]
  simp_rw [← chiAdd, ← dotProduct_add, orth, eq]

variable {r m : ℕ} (F : Matrix (Fin r) ι Bit) (K : Matrix (Fin m) ι Bit)
  (s : Fin r → Bit)

private lemma fiberFourier (k : Fin m → Bit) (z : ι → Bit) :
    ((Fintype.card (Fin r → Bit) : ℂ) * Fintype.card (Fin m → Bit)) *
      (∑ x ∈ consistentSK F K s k, χ (z ⬝ᵥ x)) =
    ∑ u : Fin r → Bit, ∑ w : Fin m → Bit,
      (χ (u ⬝ᵥ s) * χ (w ⬝ᵥ k)) *
        ∑ x : ι → Bit, χ (x ⬝ᵥ (u ᵥ* F + w ᵥ* K + z)) := by
  unfold consistentSK
  rw [Finset.sum_filter, Finset.mul_sum]
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2,u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r → Bit)))]
  apply Finset.sum_congr rfl
  intro x _
  have he (u : Fin r → Bit) (w : Fin m → Bit) :
      χ (u ⬝ᵥ s) * χ (w ⬝ᵥ k) * χ (x ⬝ᵥ (u ᵥ* F + w ᵥ* K + z)) =
        (χ (u ⬝ᵥ (F *ᵥ x)) * χ (u ⬝ᵥ s)) *
        (χ (w ⬝ᵥ (K *ᵥ x)) * χ (w ⬝ᵥ k)) * χ (z ⬝ᵥ x) := by
    rw [dotProduct_comm x, add_dotProduct, add_dotProduct, chiAdd, chiAdd,
      dotProduct_mulVec, dotProduct_mulVec]
    ring
  simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, delta]
  by_cases hf : F *ᵥ x = s <;> by_cases hk : K *ᵥ x = k <;> simp [hf,hk]

private lemma fiberSame (k k' : Fin m → Bit) (z : ι → Bit) (hz : z ∉ kCombos F K) :
    ∑ x ∈ consistentSK F K s k, χ (z ⬝ᵥ x) =
    ∑ x ∈ consistentSK F K s k', χ (z ⬝ᵥ x) := by
  apply mul_left_cancel₀ (show (Fintype.card (Fin r → Bit) : ℂ) *
    Fintype.card (Fin m → Bit) ≠ 0 by simp [Bit, ZMod.card])
  rw [fiberFourier, fiberFourier]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · simp [hw]
  · have hn : u ᵥ* F + w ᵥ* K + z ≠ 0 :=
      fun h => hz ⟨u,w,hw,funext fun i => (CharTwo.add_eq_zero.mp (congrFun h i : (u ᵥ* F + w ᵥ* K) i + z i = 0)).symm⟩
    rw [orth, if_neg hn, mul_zero, mul_zero]

private lemma qubitChange (x y : Bit) (a : Bool) :
    qubitState x a y = ∑ b : Bit,
      χ (b*x) * ((Real.sqrt 2 : ℂ)⁻¹ * qubitState b (!a) y) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [h0, h1]
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    cases a <;> simp [qubitState, χ] <;> field_simp <;> ring_nf <;> simp [hs]

private lemma weightTriangle (b c h : ι → Bit) :
    hammingWt (b+c) ≤ hamDist b h + hamDist c h := by
  unfold hammingWt hamDist
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
    Pi.add_apply, ne_eq, CharTwo.add_eq_zero] at hi ⊢
  by_cases he : b i = h i
  · exact Or.inr (fun e => hi (he.trans e.symm))
  · exact Or.inl he

private lemma operatorSum {I : Type} [Fintype I] (M : Matrix I I ℂ) (hm : M.IsHermitian)
    (ψ : (ι → Bit) → I → ℂ) (h : ι → Bit) (d : ℝ)
    (hv : ∀ b, d ≤ (hamDist b h : ℝ) → M *ᵥ ψ b = 0)
    (hd : dWGe F K (2*d)) (k k' : Fin m → Bit) :
    let state := fun x : ι → Bit => ∑ b : ι → Bit, χ (b ⬝ᵥ x) • ψ b
    ∑ x ∈ consistentSK F K s k, expectation (state x) M =
    ∑ x ∈ consistentSK F K s k', expectation (state x) M := by
  intro state
  let B := fun b c => star (ψ b) ⬝ᵥ (M *ᵥ ψ c)
  have he (l : Fin m → Bit) :
      ∑ x ∈ consistentSK F K s l, expectation (state x) M =
        ∑ b, ∑ c, B b c * ∑ x ∈ consistentSK F K s l, χ ((b+c) ⬝ᵥ x) := by
    have ex (x : ι → Bit) : expectation (state x) M =
        ∑ b, ∑ c, B b c * χ ((b+c) ⬝ᵥ x) := by
      unfold expectation state
      rw [star_sum, Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [star_smul, chiStar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, add_dotProduct, chiAdd]
      unfold B
      ring
    simp_rw [ex, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he, he]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : d ≤ (hamDist c h : ℝ)
  · simp [B, hv c hc]
  by_cases hb : d ≤ (hamDist b h : ℝ)
  · have bz : B b c = 0 := by
      unfold B
      rw [dotProduct_mulVec, ← show Mᴴ = M from hm, ← star_mulVec, hv b hb]
      simp
    simp [bz]
  have hout : b+c ∉ kCombos F K := by
    intro hmem
    have ht : (hammingWt (b+c) : ℝ) ≤ (hamDist b h : ℝ) + hamDist c h := by
      exact_mod_cast weightTriangle b c h
    linarith [hd _ hmem]
  rw [fiberSame F K s k k' (b+c) hout]

variable {N : ℕ}
private def fill (E : Finset (Fin N)) (g : Fin N → Bit) (x : E → Bit) (i : Fin N) :=
  if hi : i ∈ E then x ⟨i,hi⟩ else g i

private lemma basis (E : Finset (Fin N)) (g : Fin N → Bit) (a : Fin N → Bool) (x : E → Bit) :
    bb84 (fill E g x) a =
      ∑ b : E → Bit, χ (b ⬝ᵥ x) • ((∏ _i : E, (Real.sqrt 2 : ℂ)⁻¹) •
        bb84 (fill E g b) (fun i => if i ∈ E then !a i else a i)) := by
  funext y
  have split (z : E → Bit) (t : Fin N → Bool) :
      bb84 (fill E g z) t y = (∏ i : E, qubitState (z i) (t i) (y i)) *
      ∏ i : {j // j ∉ E}, qubitState (g i) (t i) (y i) := by
    unfold bb84
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ E)]
    congr 1
    · exact Finset.prod_congr (by ext; simp) fun i _ => by simp [fill, i.property]
    · exact Finset.prod_congr rfl fun i _ => by simp [fill, i.property]
  rw [split, Finset.sum_apply]
  conv_lhs =>
    lhs
    enter [2,i]
    rw [qubitChange]
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.smul_apply, smul_eq_mul, split, chiDot, Finset.prod_mul_distrib]
  have ho (i : {j // j ∉ E}) : i.val ∉ E := i.property
  simp [ho]
  ring

variable {rule : CodeRule N} {J : Type} [Fintype J]
private abbrev Word (N : ℕ) := Fin N → ZMod 2
private abbrev Basis (N : ℕ) := Fin N → Bool
private abbrev Op (N : ℕ) := Matrix (Word N) (Word N) ℂ

private lemma qubitOrtho (b c : ZMod 2) (a : Bool) :
    ∑ y, star (qubitState b a y) * qubitState c a y = if b = c then 1 else 0 := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  rw [show (ZMod.finEquiv 2).toEquiv 0 = 0 from rfl,
    show (ZMod.finEquiv 2).toEquiv 1 = 1 from rfl]
  have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases cases2 b with rfl|rfl <;> rcases cases2 c with rfl|rfl <;> cases a <;>
    simp [qubitState] <;> field_simp <;> ring_nf <;> simp [hs]

private lemma qubitComplete (b c : ZMod 2) (a : Bool) :
    ∑ y, qubitState y a b * star (qubitState y a c) = if c = b then 1 else 0 := by
  rw [← qubitOrtho c b a]
  refine Finset.sum_congr rfl fun y _ => ?_
  have sym (i j : ZMod 2) : qubitState i a j = qubitState j a i := by
    simp [qubitState, and_comm, eq_comm]
  rw [sym y b, sym y c, mul_comm]

private lemma ortho (b c : Word N) (a : Basis N) :
    star (bb84 b a) ⬝ᵥ bb84 c a = if b = c then 1 else 0 := by
  unfold dotProduct bb84
  simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => star (qubitState (b i) (a i) y) * qubitState (c i) (a i) y)]
  simp only [qubitOrtho, Finset.prod_boole, Finset.mem_univ, forall_const, funext_iff]

private lemma fiberState (T : Finset (Fin N)) (a bt : Basis N)
    (ha : ∀ i ∈ T, a i = bt i) (u : T → ZMod 2) :
    ∑ g ∈ Finset.univ.filter (fun g : Word N => (fun i : T => g i) = u), pureState (bb84 g a) =
    ∑ g ∈ Finset.univ.filter (fun g : Word N => (fun i : T => g i) = u), pureState (bb84 g bt) := by
  classical
  ext i j
  let f (b : Basis N) (l : Fin N) (x : ZMod 2) :=
    if ∀ h : l ∈ T, x = u ⟨l,h⟩ then qubitState x (b l) (i l) * star (qubitState x (b l) (j l)) else 0
  have he (b : Basis N) :
      (∑ g ∈ Finset.univ.filter (fun g : Word N => (fun i : T => g i) = u),
        pureState (bb84 g b)) i j = ∏ l, ∑ x, f b l x := by
    rw [Matrix.sum_apply, Finset.sum_filter, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold f
    rw [Fintype.prod_ite_zero]
    have hh : (fun i : T => g i) = u ↔ ∀ l, ∀ h : l ∈ T, g l = u ⟨l,h⟩ := by
      simp [funext_iff, Subtype.forall]
    simp only [hh, pureState, vecMulVec_apply, Pi.star_apply, bb84, star_prod,
      Finset.prod_mul_distrib]
  rw [he, he]
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : l ∈ T
  · simp only [f, ha l hl]
  · simp only [f, hl, IsEmpty.forall_iff, if_true, qubitComplete]

private lemma projectedState (E : Finset (Fin N)) (bt : Basis N) (h : Outcome N)
    (d : ℤ) (x : Word N) :
    piZero E bt h d *ᵥ bb84 x bt =
      if d ≤ (distOn E x h : ℤ) then bb84 x bt else 0 := by
  rw [piZero, Matrix.sum_mulVec]
  have he (y : Word N) : pureState (bb84 y bt) *ᵥ bb84 x bt =
      if y = x then bb84 x bt else 0 := by
    rw [pureState, vecMulVec_mulVec, ortho]
    by_cases hh : y = x <;> simp [hh]
  simp_rw [he]
  simp

private lemma quad (Q M : Op N) (hQ : Qᴴ = Q) (ψ : Word N → ℂ) :
    trace (M * Q * pureState ψ * Q) = expectation (Q *ᵥ ψ) M := by
  rw [pureState, mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
    expectation, star_mulVec, hQ, mulVec_mulVec]

private lemma herm (E : Finset (Fin N)) (bt : Basis N) (h : Outcome N) (d : ℤ) :
    (piZero E bt h d)ᴴ = piZero E bt h d := by
  simp only [piZero, conjTranspose_sum, pureState, conjTranspose_vecMulVec, star_star]

private lemma supported (P : Params) (A : EveBobAttack N rule J) (v : ModView N rule J)
    (hv : 0 < probView (modLaw P rule A) v) :
    ∀ i ∈ v.1.1.toPub.keySet, v.1.1.gEbar i = none := by
  classical
  intro i hi
  by_contra hne
  have hz : probView (modLaw P rule A) v = 0 := by
    unfold probView modLaw
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun bt _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun R _ =>
      Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ =>
      Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun j _ => ?_
    apply if_neg
    intro e
    have he : modPre bt a R g h = v.1.1 := congrArg (fun y => y.1.1.1) e
    rw [← he] at hi hne
    apply hne
    change (if i ∈ (modPre bt a R g h).toPub.keySet then none else some (g i)) = _
    rw [if_pos hi]
  exact hv.ne' hz

private def fits (rule : CodeRule N) (v : ModView N rule J) (g : Word N) : Prop :=
  (∀ i, i ∉ v.1.1.toPub.keySet → v.1.1.gEbar i = some (g i)) ∧
    rule.F v.1.1.toPub *ᵥ (fun i : v.1.1.toPub.keySet => g i.1) = v.1.2.1

private noncomputable def factor (P : Params) (rule : CodeRule N) (q : ModPre N) : ℝ :=
  tapePrior P.pT q.R * ((2:ℝ)^(rule.m0 q.toPub * q.toPub.nE))⁻¹

open Classical in
private lemma expand (P : Params) (A : EveBobAttack N rule J) (v : ModView N rule J)
    (Q : Op N) (hQ : Qᴴ = Q) (a : Basis N) (ha : v.1.1.a = a) :
    (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re =
    ∑ g : Word N, if fits rule v g then factor P rule v.1.1 *
      (expectation (Q *ᵥ bb84 g a) (A.M v.1 v.2)).re else 0 := by
  unfold rhoCQMod
  dsimp only
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : fits rule v g
  · rw [if_pos h]
    unfold fits at h
    rw [if_pos h, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      quad Q _ hQ, ha, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  · rw [if_neg h]
    unfold fits at h
    rw [if_neg h]

omit [Fintype J] in
private lemma equalSum (M : Op N) (hm : M.IsHermitian) (v : ModView N rule J) (d : ℝ)
    (hssp : ∀ x : Word N, d ≤ (distOn v.1.1.toPub.keySet x v.1.1.h : ℝ) →
      M *ᵥ bb84 x (fun i => if i ∈ v.1.1.toPub.keySet then v.1.1.bt i else v.1.1.a i) = 0)
    (hdW : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2*d))
    (g : Fin N → Bit) (_hg : ∀ i, i ∉ v.1.1.toPub.keySet → v.1.1.gEbar i = some (g i))
    (k k' : Bits (modLen rule v)) :
    let q := v.1.1
    let E := q.toPub.keySet
    let value := fun x : E → Bit => expectation (bb84 (fill E g x) q.a) (M)
    ∑ x ∈ consistentSK (rule.F q.toPub) v.1.2.2 v.1.2.1 k, value x =
    ∑ x ∈ consistentSK (rule.F q.toPub) v.1.2.2 v.1.2.1 k', value x := by
  intro q E value
  let h : E → Bit := fun i => (q.h i).getD 0
  let θ := fun i => if i ∈ E then !q.a i else q.a i
  let ψ := fun b : E → Bit => (∏ _i : E, (Real.sqrt 2 : ℂ)⁻¹) • bb84 (fill E g b) θ
  have hv (b : E → Bit) (hb : d ≤ (hamDist b h : ℝ)) : M *ᵥ ψ b = 0 := by
    have ha : θ = fun i => if i ∈ E then q.bt i else q.a i := by
      funext i
      unfold θ
      split
      · rename_i hi
        obtain ⟨hi,hr⟩ := Finset.mem_sdiff.mp hi
        have he := (Finset.mem_filter.mp hi).2
        change q.a i = flipOutside q.bt q.R i at he
        change i ∉ q.R at hr
        simp [he, flipOutside, hr]
      · rfl
    have he : hamDist b h ≤ distOn E (fill E g b) q.h := by
      apply Finset.card_le_card_of_injOn (fun i : E => i.val) _ (Subtype.val_injective.injOn)
      intro i hi
      refine Finset.mem_filter.mpr ⟨i.property, ?_⟩
      intro eq
      apply (Finset.mem_filter.mp hi).2
      simp [h, eq, fill, i.property]
    unfold ψ
    rw [Matrix.mulVec_smul, ha, hssp _ (hb.trans (by exact_mod_cast he)), smul_zero]
  have eq := operatorSum (rule.F q.toPub) v.1.2.2 v.1.2.1 M hm ψ h d hv hdW k k'
  unfold value
  simp_rw [basis E g q.a]
  exact eq

open Classical in
private noncomputable def innerBlock (P : Params) (A : EveBobAttack N rule J)
    (q : ModPre N) (g : Fin N → Bit) (gE : q.toPub.keySet → Bit) (x : KeyView (ModView N rule J) (modLen rule)) : ℝ :=
  let t := rule.F q.toPub *ᵥ gE
  ∑ K : Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet Bit, ∑ j : J,
    let v : ModView N rule J := (⟨q,t,K⟩, j)
    if (⟨v, K *ᵥ gE⟩ : KeyView (ModView N rule J) (modLen rule)) = x then
      tapePrior P.pT q.R * ((2:ℝ) ^ (rule.m0 q.toPub * q.toPub.nE))⁻¹ *
        (expectation (bb84 g q.a) (A.M v.1 j)).re
    else 0

private noncomputable def block (P : Params) (A : EveBobAttack N rule J)
    (q : ModPre N) (g : Fin N → Bit) := innerBlock P A q g (fun i => g i.1)

private lemma blockHit (P : Params) (A : EveBobAttack N rule J)
    (q : ModPre N) (g : Fin N → Bit) (x : q.toPub.keySet → Bit)
    (t : Fin (rule.r q.toPub) → Bit) (K : Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet Bit)
    (j : J) (k : Bits (rule.m0 q.toPub)) :
    block P A q (fill q.toPub.keySet g x) ⟨(⟨q,t,K⟩,j),k⟩ =
      if rule.F q.toPub *ᵥ x = t ∧ K *ᵥ x = k then
        tapePrior P.pT q.R * ((2:ℝ) ^ (rule.m0 q.toPub * q.toPub.nE))⁻¹ *
          (expectation (bb84 (fill q.toPub.keySet g x) q.a) (A.M ⟨q,t,K⟩ j)).re
      else 0 := by
  classical
  have hr : (fun i : q.toPub.keySet => fill q.toPub.keySet g x i.1) = x := by
    funext i
    simp [fill, i.property]
  unfold block
  rw [hr]
  unfold innerBlock
  dsimp only
  rw [Fintype.sum_eq_single K]
  · rw [Fintype.sum_eq_single j]
    · by_cases ht : rule.F q.toPub *ᵥ x = t
      · subst t
        by_cases hk : K *ᵥ x = k
        · subst k
          rw [if_pos (by rfl), if_pos ⟨rfl,rfl⟩]
        · rw [if_neg (by intro e; exact hk (eq_of_heq (Sigma.mk.inj e).2)), if_neg (fun h => hk h.2)]
      · rw [if_neg (by
          intro e
          have ee := congrArg (fun y => y.1.1) e
          exact ht (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj ee).2))), if_neg (fun h => ht h.1)]
    · intro j' hj
      exact if_neg fun e => hj (congrArg (fun y => y.1.2) e)
  · intro K' hK
    apply Finset.sum_eq_zero
    intro j' _
    apply if_neg
    intro e
    have eq := congrArg (fun y => y.1.1) e
    exact hK (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj eq).2))

private lemma sumSplit (E : Finset (Fin N)) (f f' : (Fin N → Bit) → ℝ)
    (hs : ∀ g : Fin N → Bit, ∑ x : E → Bit, f (fill E g x) =
      ∑ x : E → Bit, f' (fill E g x)) : ∑ g, f g = ∑ g, f' g := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ E) (fun _ => Bit)
  rw [← Equiv.sum_comp e.symm f, ← Equiv.sum_comp e.symm f',
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (f := fun x y => f' (e.symm (x,y)))]
  apply Finset.sum_congr rfl
  intro y _
  have he (x : E → Bit) : e.symm (x,y) = fill E (e.symm (0,y)) x := by
    funext i
    by_cases hi : i ∈ E <;> simp [e, Equiv.piEquivPiSubtypeProd, fill, hi]
  refine Eq.trans ?_ ((hs (e.symm (0,y))).trans ?_)
  · exact Finset.sum_congr rfl fun x _ => congrArg f (he x)
  · exact Finset.sum_congr rfl fun x _ => congrArg f' (he x).symm

private lemma mixed (E : Finset (Fin N)) (a bt : Basis N) (h : Outcome N) (d : ℤ)
    (x : Word N) (hd : d ≤ (distOn E x h : ℤ)) :
    let b := fun i => if i ∈ E then bt i else a i
    piZero E bt h d *ᵥ bb84 x b = bb84 x b := by
  intro b
  suffices piZero E bt h d = piZero E b h d by
    rw [this, projectedState, if_pos hd]
  let r := fun g : Word N => fun i : E => g i.val
  have eq (c : Basis N) : piZero E c h d =
      ∑ u : E → Bit, ∑ g ∈ Finset.univ.filter (fun g => r g = u),
        if d ≤ (distOn E g h : ℤ) then pureState (bb84 g c) else 0 := by
    rw [piZero, Finset.sum_filter, ← Finset.sum_fiberwise Finset.univ r]
  rw [eq,eq]
  apply Finset.sum_congr rfl
  intro u _
  let D := (E.filter (fun i => ∀ hi : i ∈ E, h i ≠ some (u ⟨i,hi⟩))).card
  have fixed (g : Word N) (hg : g ∈ Finset.univ.filter (fun g => r g = u)) : distOn E g h = D := by
    unfold distOn D
    congr 1
    apply Finset.filter_congr
    intro i hi
    have hi' : g i = u ⟨i,hi⟩ := congrFun (Finset.mem_filter.mp hg).2 ⟨i,hi⟩
    simp [hi, hi']
  by_cases hh : d ≤ (D:ℤ)
  · refine Eq.trans ?_ ((fiberState E bt b (by intro i hi; simp [b,hi]) u).trans ?_)
    · exact Finset.sum_congr rfl fun g hg => if_pos (by rw [fixed g hg]; exact hh)
    · exact Finset.sum_congr rfl fun g hg => (if_pos (by rw [fixed g hg]; exact hh)).symm
  apply Finset.sum_congr rfl
  intro g hg
  simp [fixed g hg, hh]

open Classical
private def keyOf (v : ModView N rule J) (g : Word N) : Bits (modLen rule v) :=
  v.1.2.2 *ᵥ (fun i => g i.1)

private noncomputable def slice (P : Params) (v : ModView N rule J)
    (f : Word N → ℝ) (k : Bits (modLen rule v)) : ℝ :=
  ∑ g, if fits rule v g ∧ keyOf v g = k then factor P rule v.1.1 * f g else 0

omit [Fintype J] in
private lemma sliceSum (P : Params) (v : ModView N rule J) (f : Word N → ℝ) :
    ∑ k, slice P v f k = ∑ g, if fits rule v g then factor P rule v.1.1 * f g else 0 := by
  unfold slice
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : fits rule v g <;> simp [hg]

omit [Fintype J] in
private lemma uniform (P : Params) (v : ModView N rule J) (M : Op N) (hm : M.IsHermitian)
    (d : ℝ) (hz : ∀ x : Word N, d ≤ (distOn v.1.1.toPub.keySet x v.1.1.h : ℝ) →
      M *ᵥ bb84 x (fun i => if i ∈ v.1.1.toPub.keySet then v.1.1.bt i else v.1.1.a i) = 0)
    (hd : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2*d))
    (k l : Bits (modLen rule v)) :
    slice P v (fun g => (expectation (bb84 g v.1.1.a) M).re) k =
    slice P v (fun g => (expectation (bb84 g v.1.1.a) M).re) l := by
  let E := v.1.1.toPub.keySet
  unfold slice
  apply sumSplit E
  intro g
  have hf (x : E → Bit) : (fun i : E => fill E g x i.1) = x := by
    funext i; simp [fill,i.property]
  have ho (x : E → Bit) :
      (∀ i, i ∉ E → v.1.1.gEbar i = some (fill E g x i)) ↔
      (∀ i, i ∉ E → v.1.1.gEbar i = some (g i)) := by
    apply forall_congr'; intro i; apply forall_congr'; intro hi; simp [fill,hi]
  by_cases hg : ∀ i, i ∉ E → v.1.1.gEbar i = some (g i)
  · have h := congrArg Complex.re (equalSum M hm v d hz hd g hg k l)
    dsimp only at h
    rw [Complex.re_sum, Complex.re_sum] at h
    unfold consistentSK at h
    rw [Finset.sum_filter, Finset.sum_filter] at h
    have hh := congrArg (fun z => factor P rule v.1.1 * z) h
    simp only [Finset.mul_sum, mul_ite, mul_zero] at hh
    refine Eq.trans ?_ (hh.trans ?_) <;> apply Finset.sum_congr rfl <;> intro x _ <;>
      unfold fits keyOf <;> rw [hf x] <;> split <;> split <;> first | rfl | solve_by_elim | (exfalso; have hox := (ho x).mpr hg; tauto)
  · have no (x : E → Bit) : ¬ fits rule v (fill E g x) :=
      fun h => hg ((ho x).mp h.1)
    simp only [no, false_and, if_false]

private lemma young {I : Type} [Fintype I] (M : Matrix I I ℂ) (hm : M.PosSemidef)
    (x y : I → ℂ) (t : ℝ) (ht : 0 < t) :
    |(expectation x M).re - (expectation (x-y) M).re| ≤
      t * (expectation x M).re + (t⁻¹ + 1) * (expectation y M).re := by
  have aux (s : ℝ) := (hm.dotProduct_mulVec_nonneg ((s:ℂ) • x + y)).1
  have hp := aux t
  have hn := aux (-t)
  have hy := (hm.dotProduct_mulVec_nonneg y).1
  unfold expectation
  simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp hn
  simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
  simp only [Complex.zero_re] at hp hn hy
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ht <;>
    field_simp <;> nlinarith [mul_nonneg ht.le hy]

private lemma blockZero (P : Params) (A : EveBobAttack N rule J) (v : ModView N rule J)
    (q : ModPre N) (g : Word N) (k : Bits (modLen rule v)) (he : q ≠ v.1.1) :
    block P A q g ⟨v,k⟩ = 0 := by
  unfold block innerBlock
  refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun j _ => ?_
  exact if_neg fun eq => he (congrArg (fun y => y.1.1.1) eq)

private lemma lawSlice (P : Params) (A : EveBobAttack N rule J) (v : ModView N rule J)
    (hv : 0 < probView (modLaw P rule A) v) (k : Bits (modLen rule v)) :
    modLaw P rule A ⟨v,k⟩ =
      slice P v (fun g => (expectation (bb84 g v.1.1.a) (A.M v.1 v.2)).re) k := by
  have hs := supported P A v hv
  let q := v.1.1
  change (∑ bt, ∑ a, ∑ R, ∑ g, ∑ h, block P A (modPre bt a R g h) g ⟨v,k⟩) = _
  rw [Fintype.sum_eq_single q.bt]
  swap
  · intro b hb
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun R _ =>
      Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
    exact blockZero P A v _ g k fun e => hb (congrArg ModPre.bt e)
  rw [Fintype.sum_eq_single q.a]
  swap
  · intro a ha
    refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
    exact blockZero P A v _ g k fun e => ha (congrArg ModPre.a e)
  rw [Fintype.sum_eq_single q.R]
  swap
  · intro R hR
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
    exact blockZero P A v _ g k fun e => hR (congrArg ModPre.R e)
  unfold slice
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_eq_single q.h]
  swap
  · intro h hh
    exact blockZero P A v _ g k fun e => hh (congrArg ModPre.h e)
  by_cases hout : ∀ i, i ∉ q.toPub.keySet → q.gEbar i = some (g i)
  · have he : modPre q.bt q.a q.R g q.h = q := by
      have ho : (fun i => if i ∈ q.toPub.keySet then none else some (g i)) = q.gEbar := by
        funext i
        by_cases hi : i ∈ q.toPub.keySet
        · rw [if_pos hi]; exact (hs i hi).symm
        · rw [if_neg hi]; exact (hout i hi).symm
      exact congrArg (fun z => ModPre.mk q.bt q.a q.R q.h z) ho
    rw [he]
    let x : q.toPub.keySet → Bit := fun i => g i.1
    have hf : fill q.toPub.keySet g x = g := by
      funext i; by_cases hi : i ∈ q.toPub.keySet <;> simp [fill,hi,x]
    have h := blockHit P A q g x v.1.2.1 v.1.2.2 v.2 k
    rw [hf] at h
    rw [h]
    unfold fits keyOf
    unfold x q at *
    split <;> split <;> first | rfl | (exfalso; tauto)
  · rw [blockZero P A v _ g k, if_neg (fun h => hout h.1.1)]
    intro he
    apply hout
    intro i hi
    have h := congrFun (congrArg ModPre.gEbar he) i
    change (if i ∈ q.toPub.keySet then none else some (g i)) = q.gEbar i at h
    rw [if_neg hi] at h
    exact h.symm

omit [Fintype J] in
private lemma sliceBound (P : Params) (v : ModView N rule J) (hp : 0 ≤ P.pT) (hp' : P.pT ≤ 1)
    (f c b : Word N → ℝ) (t : ℝ)
    (h : ∀ g, |f g - c g| ≤ t * f g + (t⁻¹+1) * b g) (k : Bits (modLen rule v)) :
    |slice P v f k - slice P v c k| ≤ t * slice P v f k + (t⁻¹+1) * slice P v b k := by
  have hw : 0 ≤ factor P rule v.1.1 := by
    unfold factor tapePrior
    have : 0 ≤ 1 - P.pT := sub_nonneg.mpr hp'
    positivity
  unfold slice
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  split
  · rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (h g) hw).trans_eq (by ring)
  · simp

private lemma compressed (M Q : Op N) (hQ : Qᴴ = Q) (x : Word N → ℂ) :
    expectation x ((1-Q) * M * (1-Q)) = expectation (x - Q *ᵥ x) M := by
  have h : (1-Q)ᴴ = 1-Q := by simp [hQ]
  have he : (1-Q) *ᵥ x = x - Q *ᵥ x := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [← he, expectation, expectation, star_mulVec, h, ← dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma finish {I : Type} [Fintype I] (p b : I → ℝ) (S c γ : ℝ) (hγ : 0 < γ)
    (hS : ∑ i, p i = S) (hb : ∑ i, b i ≤ γ * S)
    (h : ∀ i, |p i - c| ≤ Real.sqrt γ * p i + ((Real.sqrt γ)⁻¹ + 1) * b i) :
    ∑ i, |p i - c| ≤ (2 * Real.sqrt γ + γ) * S := by
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS]
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
  have ht : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hh : (Real.sqrt γ)⁻¹ * γ = Real.sqrt γ := by
    rw [inv_mul_eq_div, div_eq_iff ht.ne', ← sq, Real.sq_sqrt hγ.le]
  rw [← mul_assoc, add_mul, hh]
  ring

theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (γ : ℝ) (hγ : 0 < γ) (v : ModView N rule J)
    (hv : 0 < probView (modLaw P rule A) v)
    (hs : SmallSphere P rule A γ (dPlus P P.ε v.1.1.toPub) v)
    (hd : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2 * (dPlus P P.ε v.1.1.toPub : ℝ))) :
    ∃ c : ℝ, (∑ k : Bits (modLen rule v), |modLaw P rule A ⟨v,k⟩ - c|) ≤
      (2 * Real.sqrt γ + γ) * probView (modLaw P rule A) v := by
  let q := v.1.1
  let d := dPlus P P.ε q.toPub
  let Q := piZero q.toPub.keySet q.bt q.h d
  let M := A.M v.1 v.2
  let C := (1-Q) * M * (1-Q)
  let ψ := fun g : Word N => bb84 g q.a
  let f := fun g => (expectation (ψ g) M).re
  let b := fun g => (expectation (Q *ᵥ ψ g) M).re
  let c := fun g => (expectation (ψ g) C).re
  have hQ : Qᴴ = Q := herm _ _ _ _
  have hM : M.PosSemidef := A.M_psd _ _
  have hC : C.IsHermitian := by
    have hh : Mᴴ = M := hM.isHermitian
    unfold Matrix.IsHermitian C
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hQ, hh, Matrix.mul_assoc]
  have hz (x : Word N) (hx : (d:ℝ) ≤ (distOn q.toPub.keySet x q.h : ℝ)) :
      C *ᵥ bb84 x (fun i => if i ∈ q.toPub.keySet then q.bt i else q.a i) = 0 := by
    have hx' : d ≤ (distOn q.toPub.keySet x q.h : ℤ) := by exact_mod_cast hx
    unfold C Q
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      mixed _ _ _ _ _ x hx', sub_self, Matrix.mulVec_zero]
  have hc (k : Bits (modLen rule v)) : slice P v c k = slice P v c 0 :=
    uniform P v C hC d hz hd k 0
  have hb : ∑ k, slice P v b k ≤ γ * probView (modLaw P rule A) v := by
    rw [sliceSum]
    have he := expand P A v Q hQ q.a rfl
    exact he.symm.trans_le hs
  refine ⟨slice P v c 0, finish _ (slice P v b) _ _ γ hγ rfl hb ?_⟩
  intro k
  rw [lawSlice P A v hv k, ← hc k]
  apply sliceBound P v hpT.le hpT1 f c b
  intro g
  unfold c C
  rw [compressed M Q hQ]
  exact young M hM (ψ g) (Q *ᵥ ψ g) _ (Real.sqrt_pos.mpr hγ)

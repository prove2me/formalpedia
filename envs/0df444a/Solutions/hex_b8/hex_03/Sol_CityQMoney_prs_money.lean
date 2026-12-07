-- Prove2me | solution 1 for CityQMoney.prs_money
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:15.934196+00:00
-- url     : https://prove2.me/submissions/5a7e6243-d9a0-4b30-a151-79b897806e02

import Mathlib
import Definitions.hex_1b.hex_02.Def_CityQMoney

open scoped BigOperators Matrix ComplexOrder

namespace CityPRS

lemma permOp_mul' (t d : ℕ) (σ τ : Equiv.Perm (Fin t)) :
    permOp t d σ * permOp t d τ = permOp t d (τ * σ) := by
  ext x z
  simp only [permOp, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (z ∘ τ)]
  · rw [if_pos rfl]; rfl
  · intro b _ hb; simp [hb]
  · simp

lemma permOp_conjTranspose' (t d : ℕ) (σ : Equiv.Perm (Fin t)) :
    (permOp t d σ)ᴴ = permOp t d σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp]
  have : (y = x ∘ σ) ↔ (x = y ∘ ⇑σ⁻¹) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : y = x ∘ σ
  · rw [if_pos h, if_pos (this.mp h)]; simp
  · rw [if_neg h, if_neg ((not_congr this).mp h)]; simp

lemma symProj_conjTranspose' (t d : ℕ) : (symProj t d)ᴴ = symProj t d := by
  unfold symProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [permOp_conjTranspose']
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)

lemma symProj_mul_self' (t d : ℕ) : symProj t d * symProj t d = symProj t d := by
  unfold symProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  simp only [Finset.mul_sum, permOp_mul']
  have h : ∀ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), permOp t d (τ * σ)
      = ∑ ρ : Equiv.Perm (Fin t), permOp t d ρ := fun σ =>
    Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  field_simp

/-- multiset of values -/
def msetOf {t d : ℕ} (x : Fin t → Fin d) : Sym (Fin d) t :=
  ⟨Finset.univ.val.map x, by simp⟩

lemma msetOf_comp {t d : ℕ} (x : Fin t → Fin d) (e : Equiv.Perm (Fin t)) :
    msetOf (x ∘ e) = msetOf x := by
  apply Subtype.ext
  simp only [msetOf]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma msetOf_eq_iff {t d : ℕ} (x y : Fin t → Fin d) :
    msetOf x = msetOf y → ∃ e : Equiv.Perm (Fin t), x = y ∘ e := by
  intro h
  have hc : ∀ c, Fintype.card {a // x a = c} = Fintype.card {a // y a = c} := by
    intro c
    have := congrArg (fun s : Sym (Fin d) t => Multiset.count c s.val) h
    simp only [msetOf, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val]
    convert this using 3 <;> simp [eq_comm]
  refine ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), ?_⟩
  funext a
  exact (Equiv.ofFiberEquiv_map _ a).symm

lemma msetOf_surj {t d : ℕ} : Function.Surjective (msetOf (t := t) (d := d)) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with
  | h l =>
    have hl : l.length = t := by simpa using hs
    refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_⟩
    apply Subtype.ext
    simp only [msetOf, Fin.univ_val_map]
    have : (List.ofFn fun i => l.get (Fin.cast hl.symm i)) = l := by
      subst hl; simp
    rw [this]; rfl

lemma card_orbits (t d : ℕ) :
    letI := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin t)) (Fin t → Fin d)) =
      (d + t - 1).choose t := by
  let _ := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
  have : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin t)) (Fin t → Fin d)) =
      Nat.card (Sym (Fin d) t) := by
    apply Nat.card_congr
    refine Equiv.ofBijective (Quotient.lift msetOf ?_) ⟨?_, ?_⟩
    · rintro a b ⟨g, rfl⟩
      exact msetOf_comp b _
    · intro p q
      induction p using Quotient.inductionOn with | h x => ?_
      induction q using Quotient.inductionOn with | h y => ?_
      intro hxy
      obtain ⟨e, he⟩ := msetOf_eq_iff x y hxy
      apply Quotient.sound
      refine ⟨e⁻¹, ?_⟩
      rw [he]; rfl
    · intro s
      obtain ⟨x, rfl⟩ := msetOf_surj s
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [this, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]


lemma sum_fix (t d : ℕ) : ∑ σ : Equiv.Perm (Fin t),
    (Finset.univ.filter (fun x : Fin t → Fin d => x = x ∘ σ)).card =
      (d + t - 1).choose t * t.factorial := by
  classical
  let _ := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin t)) (Fin t → Fin d)
  rw [← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient _ _), card_orbits,
    Fintype.card_perm, Fintype.card_fin] at hB
  rw [← hB]
  apply Fintype.sum_congr; intro σ
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight ?_
  intro x
  rw [MulAction.mem_fixedBy]
  change x = x ∘ σ ↔ x ∘ ⇑σ⁻¹ = x
  constructor
  · intro h; funext i
    have := congrFun h (σ⁻¹ i); simp at this; simpa using this
  · intro h; funext i
    have := congrFun h (σ i); simpa using this

lemma trace_permOp (t d : ℕ) (σ : Equiv.Perm (Fin t)) :
    (permOp t d σ).trace = ((Finset.univ.filter (fun x : Fin t → Fin d => x = x ∘ σ)).card : ℂ) := by
  simp [Matrix.trace, permOp]

lemma trace_symProj (t d : ℕ) : (symProj t d).trace = ((d + t - 1).choose t : ℂ) := by
  unfold symProj
  rw [Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_permOp]
  rw [← Nat.cast_sum, sum_fix, smul_eq_mul, Nat.cast_mul]
  have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  field_simp

lemma symProj_posSemidef (t d : ℕ) : (symProj t d).PosSemidef := by
  have h : symProj t d = (symProj t d)ᴴ * symProj t d := by
    rw [symProj_conjTranspose', symProj_mul_self']
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma choose_ne_zero' (t d : ℕ) (hd : 0 < d) : (((d + t - 1).choose t : ℕ) : ℂ) ≠ 0 := by
  have : 0 < (d + t - 1).choose t := Nat.choose_pos (by omega)
  exact_mod_cast this.ne'

lemma haar_psd (t d : ℕ) : (haar t d).PosSemidef := by
  unfold haar
  apply (symProj_posSemidef t d).smul
  apply inv_nonneg.mpr
  exact_mod_cast Nat.zero_le _

lemma haar_trace (t d : ℕ) (hd : 0 < d) : (haar t d).trace = 1 := by
  unfold haar
  rw [Matrix.trace_smul, trace_symProj, smul_eq_mul]
  exact inv_mul_cancel₀ (choose_ne_zero' t d hd)


end CityPRS

namespace CityQMoney
open CityPRS

section CloneLib

attribute [default_instance 150] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

lemma ip_adj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    ip (A *ᵥ u) v = ip u (Aᴴ *ᵥ v) := by
  show star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

lemma ip_self_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ip v v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [ip, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def]

lemma ip_cs' {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (ip u v) ≤ (∑ i, Complex.normSq (u i)) * ∑ i, Complex.normSq (v i) := by
  rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖ip u v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    unfold ip
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro i _
    rw [norm_mul, norm_star]
  have h2 : (∑ i, ‖u i‖ * ‖v i‖) ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Cauchy–Schwarz against a unit vector in the range of a projector. -/
lemma proj_cs {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (hH : Pᴴ = P) (hI : P * P = P)
    (v : ι → ℂ) (hv : P *ᵥ v = v) (hn : ip v v = 1) (u : ι → ℂ) :
    Complex.normSq (ip u v) ≤ (ip u (P *ᵥ u)).re := by
  have h1 : ip u v = ip (P *ᵥ u) v := by rw [ip_adj, hH, hv]
  have h2 : ip (P *ᵥ u) (P *ᵥ u) = ip u (P *ᵥ u) := by
    rw [ip_adj, hH, Matrix.mulVec_mulVec, hI]
  rw [h1]
  refine (ip_cs' _ _).trans (le_of_eq ?_)
  have e1 := ip_self_eq (P *ᵥ u)
  have e2 := ip_self_eq v
  rw [h2] at e1
  rw [hn] at e2
  have e2' : (∑ i, Complex.normSq (v i)) = 1 := by exact_mod_cast e2.symm
  rw [e2', mul_one, e1, Complex.ofReal_re]

lemma permOp_mulVec_tens (t d : ℕ) (σ : Equiv.Perm (Fin t)) (φ : Fin d → ℂ) :
    permOp t d σ *ᵥ tens φ = tens φ := by
  ext x
  simp only [Matrix.mulVec, dotProduct, permOp, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (x ∘ ⇑σ⁻¹)]
  · rw [if_pos (by funext i; simp)]
    simp only [tens, Function.comp_apply]
    exact Equiv.prod_comp σ⁻¹ (fun i => φ (x i))
  · intro y _ hy
    rw [if_neg]
    rintro rfl
    apply hy; funext i; simp
  · simp

lemma symProj_mulVec_tens (t d : ℕ) (φ : Fin d → ℂ) : symProj t d *ᵥ tens φ = tens φ := by
  unfold symProj
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [permOp_mulVec_tens, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  rw [inv_mul_cancel₀ this, one_smul]

lemma ip_tens_self' {d T : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    ip (tens (t := T) φ) (tens φ) = 1 := by
  have : ip (tens (t := T) φ) (tens φ) = ∏ _i : Fin T, ip φ φ := by
    simp only [ip, tens, Fintype.prod_sum, star_prod, ← Finset.prod_mul_distrib]
  rw [this, hφ, Finset.prod_const_one]

/-- The `z`-slice of the Stinespring isometry. -/
def Vz {In Out : Type} (Φ : Channel In Out) (z : Φ.Z) : Matrix Out In ℂ :=
  fun o a => Φ.V (o, z) a

lemma sum_Vz {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] (Φ : Channel In Out)
    (hΦ : Φ.IsValid) : ∑ z, (Vz Φ z)ᴴ * Vz Φ z = 1 := by
  ext a a'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Vz,
    Matrix.one_apply]
  rw [← hΦ a a', Fintype.sum_prod_type, Finset.sum_comm]

lemma succ_eq {In Out : Type} [Fintype In] [Fintype Out] (Φ : Channel In Out)
    (ψ : In → ℂ) (τ : Out → ℂ) :
    succ Φ ψ τ = ∑ z, Complex.normSq (ip ((Vz Φ z)ᴴ *ᵥ τ) ψ) := by
  unfold succ
  apply Finset.sum_congr rfl; intro z _
  congr 1
  simp only [ip, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Vz, star_sum, star_mul',
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro o _
  ring

lemma tr_rank1 {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) (τ : m → ℂ)
    (P : Matrix n n ℂ) :
    (Bᴴ * Matrix.vecMulVec τ (star τ) * B * P).trace = ip (Bᴴ *ᵥ τ) (P *ᵥ (Bᴴ *ᵥ τ)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    Matrix.vecMul_vecMul, dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  show _ = star (Bᴴ *ᵥ τ) ⬝ᵥ _
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]

lemma moment_eq {d : ℕ} (S : Ensemble d) (n : ℕ) :
    S.moment n = ∑ i, (S.p i : ℂ) • Matrix.vecMulVec (tens (S.ψ i)) (star (tens (S.ψ i))) := by
  ext x y
  simp [Ensemble.moment, Matrix.sum_apply, Matrix.vecMulVec_apply]

lemma tr_psd_mul_proj {n : Type*} [Fintype n] {N P : Matrix n n ℂ} (hN : N.PosSemidef)
    (hH : Pᴴ = P) (hI : P * P = P) : 0 ≤ (N * P).trace := by
  have hS : P = Pᴴ * P := by rw [hH, hI]
  rw [hS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (hN.mul_mul_conjTranspose_same P).trace_nonneg

lemma one_sub_proj_psd {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hH : Pᴴ = P) (hI : P * P = P) : (1 - P).PosSemidef := by
  have : 1 - P = (1 - P)ᴴ * (1 - P) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hI]; abel
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma tr_compress_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (B : Matrix m n ℂ) {Q : Matrix m m ℂ} (hQ : (1 - Q).PosSemidef) {P : Matrix n n ℂ}
    (hH : Pᴴ = P) (hI : P * P = P) :
    (Bᴴ * Q * B * P).trace.re ≤ (Bᴴ * B * P).trace.re := by
  have h := tr_psd_mul_proj (hQ.conjTranspose_mul_mul_same B) hH hI
  have h' : (Bᴴ * (1 - Q) * B * P).trace = (Bᴴ * B * P).trace - (Bᴴ * Q * B * P).trace := by
    rw [← Matrix.trace_sub]; congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [h'] at h
  have := (Complex.le_def.mp h).1
  simp only [Complex.zero_re, Complex.sub_re] at this
  linarith

lemma choose_ratio (d t : ℕ) :
    (((d + (t + 1) - 1).choose (t + 1) : ℝ))⁻¹ * ((d + t - 1).choose t : ℝ) ≤
      ((t : ℝ) + 1) / ((d : ℝ) + t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : (0 + (t + 1) - 1).choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]; simp only [Nat.cast_zero, inv_zero, zero_mul]; positivity
  · have h := Nat.add_one_mul_choose_eq (d + t - 1) t
    have e1 : d + t - 1 + 1 = d + t := by omega
    have e2 : d + (t + 1) - 1 = d + t := by omega
    rw [e1] at h
    rw [e2]
    have hpos : 0 < (d + t).choose (t + 1) := Nat.choose_pos (by omega)
    have hR : ((d : ℝ) + t) * ((d + t - 1).choose t : ℝ) =
        ((d + t).choose (t + 1) : ℝ) * ((t : ℝ) + 1) := by exact_mod_cast h
    have hdt : (0 : ℝ) < (d : ℝ) + t := by positivity
    have hC : (0 : ℝ) < ((d + t).choose (t + 1) : ℝ) := by exact_mod_cast hpos
    apply le_of_eq
    field_simp
    linarith

theorem design_cloning' {d t : ℕ} (S : Ensemble d) (hS : S.IsValid) (hdes : S.IsDesign (t + 1))
    (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (hΦ : Φ.IsValid) :
    cloneFid S Φ ≤ ((t : ℝ) + 1) / ((d : ℝ) + t) := by
  classical
  have hH := symProj_conjTranspose' t d
  have hI := symProj_mul_self' t d
  have hH1 := symProj_conjTranspose' (t + 1) d
  have hI1 := symProj_mul_self' (t + 1) d
  -- step 1: pointwise Cauchy–Schwarz
  have h1 : ∀ i, succ Φ (tens (S.ψ i)) (tens (S.ψ i)) ≤
      ∑ z, ((Vz Φ z)ᴴ * Matrix.vecMulVec (tens (S.ψ i)) (star (tens (S.ψ i))) * Vz Φ z *
        symProj t d).trace.re := by
    intro i
    rw [succ_eq]
    apply Finset.sum_le_sum; intro z _
    rw [tr_rank1]
    exact proj_cs _ hH hI _ (symProj_mulVec_tens t d _) (ip_tens_self' _ (hS.2.2 i)) _
  -- step 2: average
  have h2 : cloneFid S Φ ≤
      (∑ z, ((Vz Φ z)ᴴ * S.moment (t + 1) * Vz Φ z * symProj t d).trace).re := by
    unfold cloneFid
    refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hS.1 i))).trans
      (le_of_eq ?_)
    rw [moment_eq]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  refine h2.trans ?_
  rw [hdes]
  unfold haar
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
  have hc : (((d + (t + 1) - 1).choose (t + 1) : ℂ))⁻¹ =
      (((((d + (t + 1) - 1).choose (t + 1) : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]
  refine le_trans ?_ (choose_ratio d t)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Complex.re_sum]
  refine (Finset.sum_le_sum (fun z _ =>
    tr_compress_le (Vz Φ z) (one_sub_proj_psd hH1 hI1) hH hI)).trans (le_of_eq ?_)
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, sum_Vz Φ hΦ, one_mul,
    trace_symProj]
  simp

end CloneLib

section MoneyLib

attribute [default_instance 150] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- `2t + 1` copies split as the first `t` and the last `t + 1`. -/
def splitC (d t : ℕ) : (Fin (2 * t + 1) → Fin d) ≃ (Fin t → Fin d) × (Fin (t + 1) → Fin d) where
  toFun x := (firstCopies x, lastCopies x)
  invFun p := fun i => if h : i.1 < t then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - t, by omega⟩
  left_inv x := by
    funext i
    simp only [firstCopies, lastCopies]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; simp only; omega
  right_inv p := by
    ext j
    · simp [firstCopies]
    · simp [lastCopies]

lemma first_symm {d t : ℕ} (a : Fin t → Fin d) (b : Fin (t + 1) → Fin d) :
    firstCopies ((splitC d t).symm (a, b)) = a :=
  congrArg Prod.fst ((splitC d t).apply_symm_apply (a, b))

lemma last_symm {d t : ℕ} (a : Fin t → Fin d) (b : Fin (t + 1) → Fin d) :
    lastCopies ((splitC d t).symm (a, b)) = b :=
  congrArg Prod.snd ((splitC d t).apply_symm_apply (a, b))

lemma copies_ext {d t : ℕ} (x y : Fin (2 * t + 1) → Fin d) :
    x = y ↔ firstCopies x = firstCopies y ∧ lastCopies x = lastCopies y :=
  (splitC d t).apply_eq_iff_eq.symm.trans Prod.ext_iff

lemma sum_split {d t : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (2 * t + 1) → Fin d) → M) :
    ∑ x, f x = ∑ a, ∑ b, f ((splitC d t).symm (a, b)) := by
  rw [← Fintype.sum_prod_type (f := fun p => f ((splitC d t).symm p))]
  exact Fintype.sum_equiv (splitC d t) _ _ (fun x => by simp)

lemma tens_split {d t : ℕ} (φ : Fin d → ℂ) (x : Fin (2 * t + 1) → Fin d) :
    tens φ x = tens φ (firstCopies x) * tens φ (lastCopies x) := by
  have h : t + (t + 1) = 2 * t + 1 := by omega
  simp only [tens]
  rw [← Equiv.prod_comp (finCongr h) (fun i => φ (x i)), Fin.prod_univ_add]
  rfl

/-- `V_z ⊗ 1_B` followed by nothing. -/
def Pm {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (z : Φ.Z) :
    Matrix ((Fin (t + 1) → Fin d) × (Fin (t + 1) → Fin d)) (Fin (2 * t + 1) → Fin d) ℂ :=
  fun p x => if lastCopies x = p.2 then Φ.V (p.1, z) (firstCopies x) else 0

/-- `V_z ⊗ 1_B` followed by the swap. -/
def Qm {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (z : Φ.Z) :
    Matrix ((Fin (t + 1) → Fin d) × (Fin (t + 1) → Fin d)) (Fin (2 * t + 1) → Fin d) ℂ :=
  fun p x => Pm Φ z p.swap x

lemma swap_mul {B X : Type*} [Fintype B] (A C : Matrix (B × B) X ℂ) :
    (Matrix.of fun (p : B × B) x => A p.swap x)ᴴ * (Matrix.of fun (p : B × B) x => C p.swap x) = Aᴴ * C := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.prodComm B B) _ _ (fun _ => rfl)

lemma swap_mul' {B X : Type*} [Fintype B] (A C : Matrix (B × B) X ℂ) :
    (Matrix.of fun (p : B × B) x => A p.swap x)ᴴ * C = Aᴴ * (Matrix.of fun (p : B × B) x => C p.swap x) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.prodComm B B) _ _ (fun _ => rfl)

/-- `G_Φ`. -/
def Gm {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) :
    Matrix (Fin (2 * t + 1) → Fin d) (Fin (2 * t + 1) → Fin d) ℂ :=
  fun x y => ∑ z : Φ.Z, star (Φ.V (lastCopies y, z) (firstCopies x)) *
      Φ.V (lastCopies x, z) (firstCopies y)

lemma cloneTest_eq {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) :
    cloneTest Φ = (1 / 2 : ℂ) • (1 + Gm Φ) := by
  ext x y
  simp [cloneTest, Gm, Matrix.one_apply]

lemma sum_PP {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (hΦ : Φ.IsValid) :
    ∑ z, (Pm Φ z)ᴴ * Pm Φ z = 1 := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Pm,
    Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply, copies_ext]
  by_cases hl : lastCopies x = lastCopies y
  · simp only [hl, if_true, and_true]
    rw [← hΦ, Fintype.sum_prod_type, Finset.sum_comm]
  · have hl' : ¬ lastCopies y = lastCopies x := fun h => hl h.symm
    simp [hl]

lemma sum_QQ {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (hΦ : Φ.IsValid) :
    ∑ z, (Qm Φ z)ᴴ * Qm Φ z = 1 := by
  rw [← sum_PP Φ hΦ]
  apply Finset.sum_congr rfl; intro z _
  exact swap_mul (Pm Φ z) (Pm Φ z)

lemma sum_PQ {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) :
    ∑ z, (Pm Φ z)ᴴ * Qm Φ z = Gm Φ := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Pm, Qm, Gm,
    Fintype.sum_prod_type, Prod.swap_prod_mk]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.sum_eq_single (lastCopies y)]
  · rw [Finset.sum_eq_single (lastCopies x)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro c _
    simp [Ne.symm hb]
  · simp

lemma sum_QP {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) :
    ∑ z, (Qm Φ z)ᴴ * Pm Φ z = Gm Φ := by
  rw [← sum_PQ]
  apply Finset.sum_congr rfl; intro z _
  exact swap_mul' (Pm Φ z) (Pm Φ z)

lemma cloneTest_effect {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d))
    (hΦ : Φ.IsValid) : IsEffect (cloneTest Φ) := by
  have hp : cloneTest Φ = ((4 : ℕ) : ℂ)⁻¹ • ∑ z, (Pm Φ z + Qm Φ z)ᴴ * (Pm Φ z + Qm Φ z) := by
    have : ∑ z, (Pm Φ z + Qm Φ z)ᴴ * (Pm Φ z + Qm Φ z) = 1 + Gm Φ + (Gm Φ + 1) := by
      simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
        Finset.sum_add_distrib, sum_PP Φ hΦ, sum_QQ Φ hΦ, sum_PQ, sum_QP]
    rw [this, cloneTest_eq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast; ring
  have hm : 1 - cloneTest Φ =
      ((4 : ℕ) : ℂ)⁻¹ • ∑ z, (Pm Φ z - Qm Φ z)ᴴ * (Pm Φ z - Qm Φ z) := by
    have : ∑ z, (Pm Φ z - Qm Φ z)ᴴ * (Pm Φ z - Qm Φ z) = 1 - Gm Φ - (Gm Φ - 1) := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
        Finset.sum_sub_distrib, sum_PP Φ hΦ, sum_QQ Φ hΦ, sum_PQ, sum_QP]
    rw [this, cloneTest_eq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have h4 : (0 : ℂ) ≤ ((4 : ℕ) : ℂ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast Nat.zero_le _)
  refine ⟨?_, ?_⟩
  · rw [hp]
    exact (Matrix.posSemidef_sum _ (fun z _ => Matrix.posSemidef_conjTranspose_mul_self _)).smul h4
  · rw [hm]
    exact (Matrix.posSemidef_sum _ (fun z _ => Matrix.posSemidef_conjTranspose_mul_self _)).smul h4

lemma Pm_tens {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (z : Φ.Z)
    (φ : Fin d → ℂ) :
    Pm Φ z *ᵥ tens φ = fun p => (Vz Φ z *ᵥ tens φ) p.1 * tens φ p.2 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Pm, Vz, sum_split, first_symm, last_symm, tens_split,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, mul_assoc]

lemma Qm_tens {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (z : Φ.Z)
    (φ : Fin d → ℂ) :
    Qm Φ z *ᵥ tens φ = fun p => (Vz Φ z *ᵥ tens φ) p.2 * tens φ p.1 := by
  have : Qm Φ z *ᵥ tens φ = fun p => (Pm Φ z *ᵥ tens φ) p.swap := rfl
  rw [this, Pm_tens]
  rfl

lemma ip_swap {B : Type*} [Fintype B] (w τ : B → ℂ) :
    ip (fun p : B × B => w p.1 * τ p.2) (fun p : B × B => w p.2 * τ p.1) =
      (Complex.normSq (ip τ w) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [ip, Fintype.sum_prod_type, map_sum, map_mul, Complex.star_def, Complex.conj_conj,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma succ_eq' {In Out : Type} [Fintype In] [Fintype Out] (Φ : Channel In Out)
    (ψ : In → ℂ) (τ : Out → ℂ) :
    succ Φ ψ τ = ∑ z, Complex.normSq (ip τ (Vz Φ z *ᵥ ψ)) := rfl

lemma ip_add_r {ι : Type*} [Fintype ι] (u v w : ι → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_smul_r {ι : Type*} [Fintype ι] (u v : ι → ℂ) (c : ℂ) : ip u (c • v) = c * ip u v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma ip_cloneTest {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d))
    (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    ip (tens φ) (cloneTest Φ *ᵥ tens φ) =
      ((1 / 2 * (1 + succ Φ (tens φ) (tens φ)) : ℝ) : ℂ) := by
  have hG : ip (tens φ) (Gm Φ *ᵥ tens φ) = (succ Φ (tens φ) (tens φ) : ℂ) := by
    rw [← sum_PQ, Matrix.sum_mulVec, succ_eq', Complex.ofReal_sum]
    have : ip (tens φ) (∑ z, ((Pm Φ z)ᴴ * Qm Φ z) *ᵥ tens φ) =
        ∑ z, ip (tens φ) (((Pm Φ z)ᴴ * Qm Φ z) *ᵥ tens φ) := by
      simp only [ip, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this]
    apply Finset.sum_congr rfl; intro z _
    rw [← Matrix.mulVec_mulVec, ← ip_adj, Pm_tens, Qm_tens, ip_swap]
  rw [cloneTest_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ip_smul_r,
    ip_add_r, hG, ip_tens_self' _ hφ]
  push_cast; ring

lemma tr_mul_moment {d n : ℕ} (S : Ensemble d) (E : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (E * S.moment n).trace = ∑ i, (S.p i : ℂ) * ip (tens (S.ψ i)) (E *ᵥ tens (S.ψ i)) := by
  rw [moment_eq]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  apply Finset.sum_congr rfl; intro i _
  rw [dotProduct_comm]; rfl

theorem prs_money' {K : Type} [Fintype K] {d t : ℕ} (hd : 0 < d) (G : StateGen K d)
    (hG : G.IsValid) (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (hΦ : Φ.IsValid) :
    IsEffect (cloneTest Φ) ∧
      ∀ S : Ensemble d, S.IsValid → S.IsDesign (t + 1) → S.IsDesign (2 * t + 1) →
        moneyAdv G Φ ≤ 2 * prsAdv G (2 * t + 1) (cloneTest Φ) + ((t : ℝ) + 1) / ((d : ℝ) + t) := by
  refine ⟨cloneTest_effect Φ hΦ, ?_⟩
  intro S hS h1 h2
  have hcl := design_cloning' S hS h1 Φ hΦ
  have hI : (cloneTest Φ * haar (2 * t + 1) d).trace =
      ((1 / 2 * (1 + cloneFid S Φ) : ℝ) : ℂ) := by
    rw [← h2, tr_mul_moment]
    simp only [ip_cloneTest Φ _ (hS.2.2 _)]
    unfold cloneFid
    have : ∀ i, (S.p i : ℂ) * ((1 / 2 * (1 + succ Φ (tens (S.ψ i)) (tens (S.ψ i))) : ℝ) : ℂ) =
        ((1 / 2 * (S.p i + S.p i * succ Φ (tens (S.ψ i)) (tens (S.ψ i))) : ℝ) : ℂ) := by
      intro i; push_cast; ring
    simp only [this]
    rw [← Complex.ofReal_sum]; congr 1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hS.2.1]
  have hpos : 0 ≤ prsAdv G (2 * t + 1) (cloneTest Φ) := norm_nonneg _
  have hr : (0 : ℝ) ≤ ((t : ℝ) + 1) / ((d : ℝ) + t) := by positivity
  rcases isEmpty_or_nonempty K with hK | hK
  · have : moneyAdv G Φ = 0 := by simp [moneyAdv, avgR]
    rw [this]; positivity
  · have hR : avg (fun k => ip (tens (G.φ k)) (cloneTest Φ *ᵥ tens (G.φ k))) =
        ((1 / 2 * (1 + moneyAdv G Φ) : ℝ) : ℂ) := by
      have hc : (Fintype.card K : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      simp only [avg, moneyAdv, avgR, ip_cloneTest Φ _ (hG _)]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
        ← Complex.ofReal_mul]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      field_simp
    have hP : prsAdv G (2 * t + 1) (cloneTest Φ) =
        |1 / 2 * (1 + moneyAdv G Φ) - 1 / 2 * (1 + cloneFid S Φ)| := by
      unfold prsAdv
      rw [hR, hI, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := le_abs_self (1 / 2 * (1 + moneyAdv G Φ) - 1 / 2 * (1 + cloneFid S Φ))
    rw [← hP] at this
    linarith

end MoneyLib

end CityQMoney

open CityQMoney CityPRS in
theorem solution {K : Type} [Fintype K] {d t : ℕ} (hd : 0 < d) (G : StateGen K d)
    (hG : G.IsValid) (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (hΦ : Φ.IsValid) :
    IsEffect (cloneTest Φ) ∧
      ∀ S : Ensemble d, S.IsValid → S.IsDesign (t + 1) → S.IsDesign (2 * t + 1) →
        moneyAdv G Φ ≤ 2 * prsAdv G (2 * t + 1) (cloneTest Φ) + ((t : ℝ) + 1) / ((d : ℝ) + t) :=
  prs_money' hd G hG Φ hΦ

#print axioms solution

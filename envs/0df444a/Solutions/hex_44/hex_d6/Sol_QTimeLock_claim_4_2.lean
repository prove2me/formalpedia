-- Prove2me | solution 1 for QTimeLock.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:51.82248+00:00
-- url     : https://prove2.me/submissions/5cf8981c-ada0-4fe7-9318-825e67a06b17

import Mathlib
import Definitions.hex_b7.hex_72.Def_QTimeLock_Construction
import Theorems.hex_73.hex_2d.Thm_QTimeLock_footnote_5

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QTimeLock

namespace C42

/-! ### Norms of vectors -/

section vnorm

variable {ι : Type} [Fintype ι]

lemma vnorm_eq (v : ι → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vnorm_nonneg (v : ι → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_add_le (v w : ι → ℂ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  simp only [vnorm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vnorm_sum_le {α : Type} (s : Finset α) (f : α → ι → ℂ) :
    vnorm (∑ t ∈ s, f t) ≤ ∑ t ∈ s, vnorm (f t) := by
  simp only [vnorm_eq, WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma vnorm_smul (c : ℂ) (v : ι → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  simp only [vnorm_eq, WithLp.toLp_smul, norm_smul]

lemma vnorm_sq (v : ι → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma vnorm_sq_eq_re (v : ι → ℂ) : vnorm v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vnorm_sq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

variable [DecidableEq ι]

lemma vnorm_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    vnorm (U *ᵥ v) = vnorm v := by
  have hU' : Uᴴ * U = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'] at hU
    exact hU
  have h2 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU', Matrix.vecMul_one]
  have h3 : vnorm (U *ᵥ v) ^ 2 = vnorm v ^ 2 := by rw [vnorm_sq_eq_re, vnorm_sq_eq_re, h2]
  exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp h3

end vnorm

/-! ### Telescoping -/

lemma telescope {κ : Type} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ) (v : κ → ℂ) (g : ℕ) :
    (A ^ g - B ^ g) *ᵥ v = ∑ t ∈ Finset.range g, A ^ (g - 1 - t) *ᵥ ((A - B) *ᵥ (B ^ t *ᵥ v)) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ t ∈ Finset.range g, A ^ (g + 1 - 1 - t) *ᵥ ((A - B) *ᵥ (B ^ t *ᵥ v)) =
        A *ᵥ ∑ t ∈ Finset.range g, A ^ (g - 1 - t) *ᵥ ((A - B) *ᵥ (B ^ t *ᵥ v)) := by
      rw [Matrix.mulVec_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have htg : t < g := Finset.mem_range.mp ht
      have e : g + 1 - 1 - t = (g - 1 - t) + 1 := by omega
      rw [e, pow_succ', ← Matrix.mulVec_mulVec]
    rw [h1, ← ih, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mul,
      ← pow_succ']
    abel

/-! ### Unitarity -/

lemma hadamard_unitary : hadamard ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, h2]; norm_num
  have hsum : ∀ f : ZMod 2 → ℂ, ∑ c, f c = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  ext a b
  rw [Matrix.mul_apply, hsum]
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
  · rw [Matrix.one_apply_eq]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    rw [hinv]; norm_num
  · rw [Matrix.one_apply_ne (by decide)]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    ring
  · rw [Matrix.one_apply_ne (by decide)]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    ring
  · rw [Matrix.one_apply_eq]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    have e : (-1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (-1 / ((Real.sqrt 2 : ℝ) : ℂ)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by ring
    rw [e, hinv]; norm_num

lemma piKron_mul {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (M N : κ → Matrix ι ι ℂ) : piKron M * piKron N = piKron (fun i => M i * N i) := by
  ext x z
  simp only [piKron, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.prod_mul_distrib]

lemma piKron_star {κ ι : Type} [Fintype κ] (M : κ → Matrix ι ι ℂ) :
    star (piKron M) = piKron (fun i => star (M i)) := by
  ext x y
  simp only [piKron, Matrix.star_apply, Matrix.of_apply, RCLike.star_def, map_prod]

lemma piKron_one {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] :
    piKron (fun _ : κ => (1 : Matrix ι ι ℂ)) = 1 := by
  ext x y
  simp only [piKron, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h k => congrFun h k⟩

lemma piKron_unitary {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (M : κ → Matrix ι ι ℂ) (hM : ∀ i, M i ∈ Matrix.unitaryGroup ι ℂ) :
    piKron M ∈ Matrix.unitaryGroup (κ → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', piKron_star, piKron_mul]
  have : (fun i => star (M i) * M i) = fun _ => (1 : Matrix ι ι ℂ) := by
    funext i
    exact (Matrix.mem_unitaryGroup_iff').mp (hM i)
  rw [this, piKron_one]

lemma hadU_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) :
    hadU c ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  unfold hadU
  apply piKron_unitary
  intro i
  split_ifs
  · exact hadamard_unitary
  · exact Submonoid.one_mem _

/-! ### The search operators -/

section ops

lemma init_unit (k : ℕ) (θ : ℝ) (hN : (2 : ℝ) ^ k * Real.sin θ ^ 2 ≤ 1) :
    star (initVec k θ) ⬝ᵥ initVec k θ = 1 := by
  have hc : (Fintype.card (Fin k → ZMod 2) : ℝ) = 2 ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  unfold initVec
  simp only [dotProduct, Fintype.sum_option, initState, Pi.star_apply, RCLike.star_def,
    Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by rw [hc]; linarith)]
  have hcC : ((Fintype.card (Fin k → ZMod 2) : ℕ) : ℂ) = 2 ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  push_cast
  simp only [hcC]
  ring

lemma outer_sq {κ : Type} [Fintype κ] (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    outer v v * outer v v = outer v v := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have h : ∑ l, v i * star (v l) * (v l * star (v j)) = v i * (star v ⬝ᵥ v) * star (v j) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h, hv, mul_one]

lemma outer_star {κ : Type} (v : κ → ℂ) : star (outer v v) = outer v v := by
  ext i j
  simp only [outer, Matrix.star_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
  ring

lemma refl_unitary {κ : Type} [Fintype κ] [DecidableEq κ] (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    reflAbout v ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold reflAbout
  have hO := outer_sq v hv
  have hS : star ((2 : ℂ) • outer v v - 1) = (2 : ℂ) • outer v v - 1 := by
    rw [star_sub, star_smul, outer_star, star_one]
    simp
  rw [hS]
  calc ((2 : ℂ) • outer v v - 1) * ((2 : ℂ) • outer v v - 1)
      = (4 : ℂ) • (outer v v * outer v v) - (4 : ℂ) • outer v v + 1 := by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
          Matrix.mul_one]
        module
    _ = 1 := by rw [hO]; module

lemma tagRefl_unitary {lam k : ℕ} (H : OracleFn (constrSpec lam k)) (i : Fin lam)
    (z : Fin lam → ZMod 2) (b : Fin k → ZMod 2) :
    (1 - (2 : ℂ) • tagProj H i z b) ∈ Matrix.unitaryGroup (Qb (Fin (lam * k))) ℂ := by
  have he : (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ) - (2 : ℂ) • tagProj H i z b =
      Matrix.diagonal fun y => if Hcall H i b y = z then (-1 : ℂ) else 1 := by
    ext p q
    simp only [tagProj, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [he, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The blocks of `R_{i,z}`. -/
noncomputable def blk {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    SL k → Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ
  | none => 1
  | some b => hadU (enc b) * (1 - (2 : ℂ) • tagProj H i z b) * (hadU (enc b))ᴴ

lemma blk_unitary {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) (α : SL k) :
    blk enc H i z α ∈ Matrix.unitaryGroup (Qb (Fin (lam * k))) ℂ := by
  cases α with
  | none => exact Submonoid.one_mem _
  | some b =>
    show hadU (enc b) * (1 - (2 : ℂ) • tagProj H i z b) * (hadU (enc b))ᴴ ∈ _
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (hadU_unitary _) (tagRefl_unitary H i z b)) ?_
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (hadU_unitary _)

lemma Ractual_eq {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    Ractual enc H i z = Matrix.of fun αy αx =>
      if αy.1 = αx.1 then blk enc H i z αx.1 αy.2 αx.2 else 0 := by
  ext ⟨α, y⟩ ⟨α', y'⟩
  cases α' <;> rfl

lemma Ractual_unitary {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    Ractual enc H i z ∈ Matrix.unitaryGroup (SL k × Qb (Fin (lam * k))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Ractual_eq]
  ext ⟨α, y⟩ ⟨α', y'⟩
  have hb := (Matrix.mem_unitaryGroup_iff').mp (blk_unitary enc H i z α)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type]
  have hinner : ∀ β : SL k, ∑ w, star (if β = α then blk enc H i z α w y else 0) *
      (if β = α' then blk enc H i z α' w y' else 0) =
      if β = α ∧ β = α' then (star (blk enc H i z α) * blk enc H i z α) y y' else 0 := by
    intro β
    by_cases h1 : β = α
    · by_cases h2 : β = α'
      · subst h1; subst h2
        rw [if_pos ⟨rfl, rfl⟩, Matrix.mul_apply]
        simp [Matrix.star_apply]
      · rw [if_neg (fun h => h2 h.2)]
        simp [h2]
    · rw [if_neg (fun h => h1 h.1)]
      simp [h1]
  simp only [hinner, hb]
  by_cases hαα : α = α'
  · subst hαα
    simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply,
      Prod.mk.injEq, true_and]
  · have h0 : ∀ β : SL k, ¬ (β = α ∧ β = α') := fun β h => hαα (h.1.symm.trans h.2)
    simp only [h0, if_false, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq, hαα,
      false_and]

end ops

/-! ### Grover rotation (Eq. (3)) on the search register -/

section grover

lemma outer_mulVec {κ : Type} [Fintype κ] (u v w : κ → ℂ) :
    outer u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [outer, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma refl_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ℂ) :
    reflAbout v *ᵥ w = (2 * (star v ⬝ᵥ w)) • v - w := by
  unfold reflAbout
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma mark_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    markRefl s *ᵥ w = w - (2 * (star (ket s) ⬝ᵥ w)) • ket s := by
  unfold markRefl
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma ket_dot {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star (ket s) ⬝ᵥ w = w s := by
  simp [ket, dotProduct]

lemma dot_ket {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star w ⬝ᵥ ket s = star (w s) := by
  simp [ket, dotProduct]

lemma grover (k : ℕ) (s : Fin k → ZMod 2) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hN : (2 : ℝ) ^ k * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    (RInit k θ * Rmark k s) ^ q *ᵥ initVec k θ =
      (Real.sin ((2 * q + 1) * θ) : ℂ) • ket (some s) +
        (Real.cos ((2 * q + 1) * θ) : ℂ) • badVec (Fin k → ZMod 2) θ s := by
  have hc : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩).ne'
  have hcC : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc
  unfold RInit Rmark
  set I := initVec k θ with hI
  have hI' : initState (Fin k → ZMod 2) θ = I := rfl
  set S : SL k → ℂ := ket (some s) with hS
  have hII : star I ⬝ᵥ I = 1 := init_unit k θ hN
  have hSI : star S ⬝ᵥ I = (Real.sin θ : ℂ) := by rw [hS, ket_dot]; rfl
  have hIS : star I ⬝ᵥ S = (Real.sin θ : ℂ) := by
    rw [hS, dot_ket]; show (starRingEnd ℂ) ((Real.sin θ : ℂ)) = _; exact Complex.conj_ofReal _
  have hSS : star S ⬝ᵥ S = 1 := by rw [hS, ket_dot]; simp [ket]
  have GI : (reflAbout I * markRefl (some s)) *ᵥ I =
      (1 - 4 * (Real.sin θ : ℂ) ^ 2) • I + (2 * (Real.sin θ : ℂ)) • S := by
    rw [← Matrix.mulVec_mulVec, mark_mulVec, ← hS, hSI, refl_mulVec, dotProduct_sub,
      dotProduct_smul, hII, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have GS : (reflAbout I * markRefl (some s)) *ᵥ S =
      (-2 * (Real.sin θ : ℂ)) • I + S := by
    rw [← Matrix.mulVec_mulVec, mark_mulVec, ← hS, hSS, refl_mulVec, dotProduct_sub,
      dotProduct_smul, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  induction q with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    unfold badVec
    rw [hI']
    ext z
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, ← hS]
    field_simp
    ring
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    unfold badVec
    rw [hI', ← hS, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, GI, GS]
    set α : ℝ := (2 * (q : ℝ) + 1) * θ with hα
    have hα' : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = α + 2 * θ := by rw [hα]; push_cast; ring
    rw [hα']
    have hcos' : Real.cos (α + 2 * θ) =
        Real.cos α * (1 - 2 * Real.sin θ ^ 2) - 2 * Real.sin θ * Real.cos θ * Real.sin α := by
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.cos α) * Real.sin_sq_add_cos_sq θ
    have hsin' : Real.sin (α + 2 * θ) =
        Real.sin α * (1 - 2 * Real.sin θ ^ 2) + 2 * Real.sin θ * Real.cos θ * Real.cos α := by
      rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.sin α) * Real.sin_sq_add_cos_sq θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk : Real.cos θ * (Real.cos θ)⁻¹ = 1 := mul_inv_cancel₀ hc
    have E1 : -2 * Real.sin θ * Real.sin α +
        Real.cos α * (Real.cos θ)⁻¹ * (1 - 2 * Real.sin θ ^ 2) =
        Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ := by
      linear_combination (-(Real.cos θ)⁻¹) * hcos' + (2 * Real.sin θ * Real.sin α) * hk
    have E2 : Real.sin α + Real.cos α * (Real.cos θ)⁻¹ * Real.sin θ =
        Real.sin (α + 2 * θ) - Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ * Real.sin θ := by
      linear_combination (-1 : ℝ) * hsin' + ((Real.cos θ)⁻¹ * Real.sin θ) * hcos' +
        (2 * Real.sin θ * Real.cos θ * Real.cos α - 2 * Real.sin θ ^ 2 * Real.sin α) * hk +
        (-2 * (Real.cos θ)⁻¹ * Real.sin θ * Real.cos α) * hsc
    have E1c : -2 * (Real.sin θ : ℂ) * (Real.sin α : ℂ) +
        (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (1 - 2 * (Real.sin θ : ℂ) ^ 2) =
        (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ := by exact_mod_cast E1
    have E2c : (Real.sin α : ℂ) + (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) =
        (Real.sin (α + 2 * θ) : ℂ) -
          (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) := by
      exact_mod_cast E2
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (I z) * E1c + (S z) * E2c

/-- The amplitude of the Grover state on a non-marked element. -/
lemma grover_off (k : ℕ) (s b : Fin k → ZMod 2) (hb : b ≠ s) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 2) (hN : (2 : ℝ) ^ k * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    ((RInit k θ * Rmark k s) ^ q *ᵥ initVec k θ) (some b) =
      ((Real.cos ((2 * q + 1) * θ) * (Real.sin θ / Real.cos θ) : ℝ) : ℂ) := by
  rw [grover k s θ hθ0 hθ1 hN q]
  have hne : (some b : SL k) ≠ some s := fun h => hb (Option.some_injective _ h)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, badVec, ket, if_neg hne, mul_zero,
    zero_add, Pi.sub_apply, initState]
  push_cast
  ring

end grover

/-! ### Product vectors and the two iterations -/

section actions

/-- `u ⊗ ψ`. -/
def pv {k m : ℕ} (u : SL k → ℂ) (ψ : Qb (Fin m) → ℂ) : SL k × Qb (Fin m) → ℂ :=
  fun p => u p.1 * ψ p.2

lemma kron_one_pv {k m : ℕ} (A : Matrix (SL k) (SL k) ℂ) (u : SL k → ℂ) (ψ : Qb (Fin m) → ℂ) :
    (A ⊗ₖ (1 : Matrix (Qb (Fin m)) (Qb (Fin m)) ℂ)) *ᵥ pv u ψ = pv (A *ᵥ u) ψ := by
  ext ⟨α, y⟩
  simp only [pv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro β _
  rw [Finset.sum_eq_single y]
  · simp only [if_true]; ring
  · intro w _ hw
    rw [if_neg (Ne.symm hw)]; ring
  · intro h; exact absurd (Finset.mem_univ y) h

lemma Gideal_pow_pv {k m : ℕ} (θ : ℝ) (s : Fin k → ZMod 2) (u : SL k → ℂ)
    (ψ : Qb (Fin m) → ℂ) (t : ℕ) :
    Gideal k m θ s ^ t *ᵥ pv u ψ = pv ((RInit k θ * Rmark k s) ^ t *ᵥ u) ψ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Gideal, kron_one_pv, Matrix.mulVec_mulVec,
      ← pow_succ']

lemma Ractual_pv {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) (u : SL k → ℂ)
    (ψ : Qb (Fin (lam * k)) → ℂ) :
    Ractual enc H i z *ᵥ pv u ψ = fun p => u p.1 * (blk enc H i z p.1 *ᵥ ψ) p.2 := by
  rw [Ractual_eq]
  ext ⟨α, y⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, pv]
  rw [Finset.sum_eq_single α]
  · simp only [if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  · intro β _ hβ
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg (Ne.symm hβ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ α) h

lemma Rmark_apply {k : ℕ} (s : Fin k → ZMod 2) (u : SL k → ℂ) (α : SL k) :
    (Rmark k s *ᵥ u) α = if α = some s then -u α else u α := by
  unfold Rmark
  rw [mark_mulVec, ket_dot]
  simp only [Pi.sub_apply, Pi.smul_apply, ket, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

lemma diff_eq {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (θ : ℝ) (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2)
    (s : Fin k → ZMod 2) (v : SL k × Qb (Fin (lam * k)) → ℂ) :
    (Gactual enc θ H i z - Gideal k (lam * k) θ s) *ᵥ v =
      (RInit k θ ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *ᵥ
        (Ractual enc H i z *ᵥ v -
          (Rmark k s ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *ᵥ v) := by
  have hG : Gideal k (lam * k) θ s =
      (RInit k θ ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *
        (Rmark k s ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) := by
    rw [Gideal, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hG, Gactual, ← Matrix.mul_sub, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]

end actions

/-! ### The defect of the actual reflection -/

section defect

variable {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
  (H : OracleFn (constrSpec lam k)) (i : Fin lam)

lemma hadU_left (c : Fin (lam * k) → ZMod 2) : (hadU c)ᴴ * hadU c = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp (hadU_unitary c)
  rwa [Matrix.star_eq_conjTranspose] at h

lemma hadU_right (c : Fin (lam * k) → ZMod 2) : hadU c * (hadU c)ᴴ = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff).mp (hadU_unitary c)
  rwa [Matrix.star_eq_conjTranspose] at h

lemma tag_ket (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) :
    tagProj H i (Hcall H i a x) a *ᵥ ket x = ket x := by
  ext y
  simp only [tagProj, Matrix.mulVec_diagonal, ket]
  split_ifs with h1 h2 <;> simp_all

lemma blk_marked (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) :
    blk enc H i (Hcall H i a x) (some a) *ᵥ token enc a x = -token enc a x := by
  show (hadU (enc a) * (1 - (2 : ℂ) • tagProj H i (Hcall H i a x) a) * (hadU (enc a))ᴴ) *ᵥ
      (hadU (enc a) *ᵥ ket x) = -(hadU (enc a) *ᵥ ket x)
  have h1 : (hadU (enc a))ᴴ *ᵥ (hadU (enc a) *ᵥ ket x) = ket x := by
    rw [Matrix.mulVec_mulVec, hadU_left, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, tag_ket, ← Matrix.mulVec_neg]
  congr 1
  ext y
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma blk_other (z : Fin lam → ZMod 2) (b : Fin k → ZMod 2) (ψ : Qb (Fin (lam * k)) → ℂ) :
    blk enc H i z (some b) *ᵥ ψ =
      ψ - (2 : ℂ) • (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) := by
  show (hadU (enc b) * (1 - (2 : ℂ) • tagProj H i z b) * (hadU (enc b))ᴴ) *ᵥ ψ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hadU_right,
    Matrix.one_mulVec]

/-- The defect vector `(R_{i,z} − R_{aᵢ} ⊗ I)(u ⊗ ψ)`. -/
noncomputable def defect (z : Fin lam → ZMod 2) (a : Fin k → ZMod 2) (u : SL k → ℂ)
    (ψ : Qb (Fin (lam * k)) → ℂ) : SL k × Qb (Fin (lam * k)) → ℂ := fun p =>
  match p.1 with
  | none => 0
  | some b => if b = a then 0 else
      u (some b) * (-2 * (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) p.2)

lemma defect_eq (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) (u : SL k → ℂ) :
    Ractual enc H i (Hcall H i a x) *ᵥ pv u (token enc a x) -
        (Rmark k a ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *ᵥ
          pv u (token enc a x) = defect enc H i (Hcall H i a x) a u (token enc a x) := by
  rw [Ractual_pv, kron_one_pv]
  ext ⟨α, y⟩
  cases α with
  | none =>
    have hne : (none : SL k) ≠ some a := by simp
    simp only [Pi.sub_apply, pv, Rmark_apply, if_neg hne, defect]
    show u none * ((1 : Matrix _ _ ℂ) *ᵥ token enc a x) y - u none * token enc a x y = 0
    rw [Matrix.one_mulVec]; ring
  | some b =>
    by_cases hb : b = a
    · subst hb
      simp only [Pi.sub_apply, pv, Rmark_apply, defect, blk_marked, Pi.neg_apply, if_true,
        ite_true]
      ring
    · have hne : (some b : SL k) ≠ some a := fun h => hb (Option.some_injective _ h)
      simp only [Pi.sub_apply, pv, Rmark_apply, if_neg hne, defect, if_neg hb, blk_other,
        Pi.smul_apply, smul_eq_mul]
      ring

lemma defect_norm (z : Fin lam → ZMod 2) (a : Fin k → ZMod 2) (u : SL k → ℂ) (c : ℂ)
    (hc : ∀ b, b ≠ a → u (some b) = c) (ψ : Qb (Fin (lam * k)) → ℂ) :
    vnorm (defect enc H i z a u ψ) = 2 * ‖c‖ * Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a),
      vnorm (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ)) ^ 2) := by
  have hsq : vnorm (defect enc H i z a u ψ) ^ 2 = (2 * ‖c‖) ^ 2 *
      ∑ b ∈ Finset.univ.filter (fun b => b ≠ a),
        vnorm (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ)) ^ 2 := by
    rw [vnorm_sq, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [defect, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = a
    · simp [hb]
    · simp only [hb, if_false, not_false_eq_true, if_true]
      rw [hc b hb]
      have hw : ∑ y, ‖c * (-2 * (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) y)‖ ^ 2
          = (2 * ‖c‖) ^ 2 * vnorm (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) ^ 2 := by
        rw [vnorm_sq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [norm_mul, norm_mul, norm_neg]
        simp only [Complex.norm_ofNat]
        ring
      rw [hw, vnorm_unitary _ (hadU_unitary _)]
  have h0 : 0 ≤ vnorm (defect enc H i z a u ψ) := vnorm_nonneg _
  rw [← Real.sqrt_sq h0, hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end defect

/-! ### The sum of the Grover amplitudes -/

lemma trig_sum (g : ℕ) :
    ∑ t ∈ Finset.range g, 2 * |Real.cos ((2 * (t : ℝ) + 1) * (Real.pi / (4 * g + 2))) *
      (Real.sin (Real.pi / (4 * g + 2)) / Real.cos (Real.pi / (4 * g + 2)))| ≤ 1 := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp
  set θ := Real.pi / (4 * (g : ℝ) + 2) with hθ
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < Real.pi / 2 := by
    rw [hθ, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hterm : ∀ t ∈ Finset.range g, 2 * |Real.cos ((2 * (t : ℝ) + 1) * θ) *
      (Real.sin θ / Real.cos θ)| =
      (Real.sin ((2 * ((t + 1 : ℕ) : ℝ)) * θ) - Real.sin ((2 * (t : ℝ)) * θ)) / Real.cos θ := by
    intro t ht
    have htg : (t : ℝ) + 1 ≤ g := by
      have := Finset.mem_range.mp ht; exact_mod_cast this
    have hpos : 0 < Real.cos ((2 * (t : ℝ) + 1) * θ) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 0 ≤ (2 * (t : ℝ) + 1) * θ := by positivity
        linarith
      · have h1 : (2 * (t : ℝ) + 1) * θ ≤ (2 * (g : ℝ) - 1) * θ := by
          apply mul_le_mul_of_nonneg_right _ hθ0.le; linarith
        have h2 : (2 * (g : ℝ) - 1) * θ < Real.pi / 2 := by
          rw [hθ, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
    rw [abs_of_pos (mul_pos hpos (div_pos hsin hcos))]
    have hss : Real.sin ((2 * ((t + 1 : ℕ) : ℝ)) * θ) - Real.sin ((2 * (t : ℝ)) * θ) =
        2 * Real.sin θ * Real.cos ((2 * (t : ℝ) + 1) * θ) := by
      rw [Real.sin_sub_sin]
      push_cast
      ring_nf
    rw [hss]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    Finset.sum_range_sub (fun t : ℕ => Real.sin ((2 * (t : ℝ)) * θ))]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
  have h2g : 2 * (g : ℝ) * θ = Real.pi / 2 - θ := by
    rw [hθ]; field_simp; ring
  rw [h2g, Real.sin_pi_div_two_sub, div_self hcos.ne']

end C42

open C42 in
theorem solution (lam T : ℕ)
    (enc : (Fin (kOf T) → ZMod 2) →ₗ[ZMod 2] (Fin (lam * kOf T) → ZMod 2))
    (henc : IsCodeEncoder enc lam) (H : OracleFn (constrSpec lam (kOf T)))
    (a : Fin lam → Fin (kOf T) → ZMod 2) (x : Fin lam → Fin (lam * kOf T) → ZMod 2) (i : Fin lam) :
    vnorm ((Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T -
          Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i) ^ gOf T) *ᵥ
        PhiVec (thetaOf T) (token enc (a i) (x i))) ≤
      Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
        vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
          ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := by
  have hN : (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := footnote_5 T
  have hpi := Real.pi_pos
  have hθ0 : 0 < thetaOf T := by unfold thetaOf; positivity
  have hRk : (RInit (kOf T) (thetaOf T) ⊗ₖ
      (1 : Matrix (Qb (Fin (lam * kOf T))) (Qb (Fin (lam * kOf T))) ℂ)) ∈
        Matrix.unitaryGroup (SL (kOf T) × Qb (Fin (lam * kOf T))) ℂ :=
    Matrix.kronecker_mem_unitary (refl_unitary _ (init_unit (kOf T) (thetaOf T) hN))
      (Submonoid.one_mem _)
  have hGu : Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ∈
      Matrix.unitaryGroup (SL (kOf T) × Qb (Fin (lam * kOf T))) ℂ := by
    unfold Gactual
    exact Submonoid.mul_mem _ hRk (Ractual_unitary enc H i _)
  rw [telescope]
  have hterm : ∀ t ∈ Finset.range (gOf T),
      vnorm (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ (gOf T - 1 - t) *ᵥ
        ((Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) -
            Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i)) *ᵥ
          (Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i) ^ t *ᵥ
            PhiVec (thetaOf T) (token enc (a i) (x i))))) =
      2 * |Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
        (Real.sin (thetaOf T) / Real.cos (thetaOf T))| *
        Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
          vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
            ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := by
    intro t ht
    have htg : t < gOf T := Finset.mem_range.mp ht
    have hgR : (1 : ℝ) ≤ gOf T := by exact_mod_cast (show 1 ≤ gOf T by omega)
    have hθ1 : thetaOf T < Real.pi / 2 := by
      unfold thetaOf
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [vnorm_unitary _ (pow_mem hGu _)]
    rw [show PhiVec (thetaOf T) (token enc (a i) (x i)) =
        pv (initVec (kOf T) (thetaOf T)) (token enc (a i) (x i)) from rfl,
      Gideal_pow_pv, diff_eq, vnorm_unitary _ hRk, defect_eq]
    rw [defect_norm enc H i _ (a i) _
      ((Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
        (Real.sin (thetaOf T) / Real.cos (thetaOf T)) : ℝ) : ℂ)
      (fun b hb => grover_off (kOf T) (a i) b hb (thetaOf T) hθ0 hθ1 hN t)]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have htrig := trig_sum (gOf T)
  calc _ ≤ ∑ t ∈ Finset.range (gOf T),
        vnorm (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ (gOf T - 1 - t) *ᵥ
          ((Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) -
              Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i)) *ᵥ
            (Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i) ^ t *ᵥ
              PhiVec (thetaOf T) (token enc (a i) (x i))))) := vnorm_sum_le _ _
    _ = ∑ t ∈ Finset.range (gOf T), 2 * |Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
          (Real.sin (thetaOf T) / Real.cos (thetaOf T))| *
          Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
            vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
              ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := Finset.sum_congr rfl hterm
    _ = (∑ t ∈ Finset.range (gOf T), 2 * |Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
          (Real.sin (thetaOf T) / Real.cos (thetaOf T))|) *
          Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
            vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
              ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := by rw [Finset.sum_mul]
    _ ≤ 1 * Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
            vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
              ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) :=
        mul_le_mul_of_nonneg_right htrig (Real.sqrt_nonneg _)
    _ = _ := one_mul _

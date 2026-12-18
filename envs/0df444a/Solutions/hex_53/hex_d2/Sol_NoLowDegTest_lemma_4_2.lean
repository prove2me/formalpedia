-- Prove2me | solution 1 for NoLowDegTest.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:16:25.511172+00:00
-- url     : https://prove2.me/submissions/2fb1c426-ff09-4bf5-97e3-00bbb19f2575

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_98.hex_b0.Def_NoLowDegTest_Learning

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix ComplexOrder

open NoLowDegTest

namespace L42

/-- The spectral form `U diag(f(λ)) U†` of a Hermitian matrix. -/
noncomputable def F {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : Matrix κ κ ℂ :=
  (hA.eigenvectorUnitary : Matrix κ κ ℂ) * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix κ κ ℂ)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (hA : A.IsHermitian)

lemma cfc_eq_F (f : ℝ → ℝ) : cfc f A = F hA f := by
  rw [hA.cfc_eq f]
  unfold Matrix.IsHermitian.cfc F
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma UU : star (hA.eigenvectorUnitary : Matrix κ κ ℂ) * (hA.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2

lemma UU' : (hA.eigenvectorUnitary : Matrix κ κ ℂ) * star (hA.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
  Unitary.mul_star_self_of_mem (hA.eigenvectorUnitary).2

lemma F_mul (f g : ℝ → ℝ) : F hA f * F hA g = F hA (fun x => f x * g x) := by
  unfold F
  set U := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  have h := UU hA
  calc U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star U *
        (U * diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) * star U)
      = U * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        ring

lemma F_id : F hA (fun x => x) = A := by
  have := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  unfold F
  conv_rhs => rw [this]
  rfl

lemma F_const (c : ℝ) : F hA (fun _ => c) = (c : ℂ) • 1 := by
  unfold F
  have : Matrix.diagonal (fun _ : κ => ((c : ℝ) : ℂ)) = (c : ℂ) • 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, h]
  rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, UU' hA]

lemma F_congr (f g : ℝ → ℝ) (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    F hA f = F hA g := by
  unfold F
  congr 3
  funext i
  rw [h i]

lemma F_herm (f : ℝ → ℝ) : (F hA f)ᴴ = F hA f := by
  unfold F
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have : (star fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) = fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp
  rw [this]

lemma F_trace (f : ℝ → ℝ) : (F hA f).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold F
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, UU hA, Matrix.one_mul, Matrix.trace_diagonal]

lemma F_form (f : ℝ → ℝ) (x : κ → ℂ) :
    star x ⬝ᵥ (F hA f *ᵥ x) = ∑ i, ((f (hA.eigenvalues i) * ‖(star (hA.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  unfold F
  set U := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hv : star x ᵥ* U = star (star U *ᵥ x) := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hv]
  set y := star U *ᵥ x
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Pi.star_apply]
  push_cast
  rw [Complex.star_def, mul_left_comm, Complex.conj_mul']

lemma F_psd (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (F hA f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · exact F_herm hA f
  · rw [F_form]
    rw [← Complex.ofReal_sum]
    exact Complex.zero_le_real.mpr (Finset.sum_nonneg (fun i _ => mul_nonneg (hf i) (sq_nonneg _)))

lemma proj_mulVec_left {κ' : Type*} [Fintype κ'] (W : Matrix κ' κ' ℂ) (v : κ' → ℂ) :
    proj (W *ᵥ v) = W * proj v * Wᴴ := by
  ext i j
  unfold proj
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma trace_mul_proj {κ' : Type*} [Fintype κ'] (M : Matrix κ' κ' ℂ) (w : κ' → ℂ) :
    Matrix.trace (M * proj w) = star w ⬝ᵥ (M *ᵥ w) := by
  unfold Matrix.trace proj
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma proj_psd {κ' : Type*} [Fintype κ'] (v : κ' → ℂ) : (proj v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma proj_herm' {κ' : Type*} [Fintype κ'] (v : κ' → ℂ) : (proj v)ᴴ = proj v :=
  (proj_psd v).1

lemma form_proj {κ' : Type*} [Fintype κ'] (v x : κ' → ℂ) :
    star x ⬝ᵥ (proj v *ᵥ x) = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
  simp only [proj, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma psd_eq_BB {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X : Matrix κ' κ' ℂ)
    (hX : X.PosSemidef) : ∃ B : Matrix κ' κ' ℂ, X = Bᴴ * B := by
  refine ⟨F hX.1 Real.sqrt, ?_⟩
  rw [F_herm, F_mul]
  conv_lhs => rw [← F_id hX.1]
  apply F_congr
  intro i
  rw [Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]

lemma trace_psd_mul_nonneg {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (M X : Matrix κ' κ' ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (M * X).trace.re := by
  obtain ⟨B, rfl⟩ := psd_eq_BB X hX
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma cs_sum {κ' : Type*} [Fintype κ'] (a b : κ' → ℂ) :
    ‖star a ⬝ᵥ b‖ ^ 2 ≤ (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re := by
  have ha : (star a ⬝ᵥ a).re = ∑ i, ‖a i‖ ^ 2 := by
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hb : (star b ⬝ᵥ b).re = ∑ i, ‖b i‖ ^ 2 := by
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [ha, hb]
  have h1 : ‖star a ⬝ᵥ b‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  calc ‖star a ⬝ᵥ b‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

section GU

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (U : Multiplicative G →* Matrix.unitaryGroup κ ℂ) (ϕ : κ → ℂ)

/-- `W_g = U(g)` as a matrix. -/
noncomputable def Wm (g : G) : Matrix κ κ ℂ := (U (Multiplicative.ofAdd g) : Matrix κ κ ℂ)

noncomputable def phig (g : G) : κ → ℂ := Wm U g *ᵥ ϕ

noncomputable def rhoA : Matrix κ κ ℂ := ((Fintype.card G : ℂ)⁻¹) • ∑ g, proj (phig U ϕ g)

lemma Wm_unit (g : G) : (Wm U g)ᴴ * Wm U g = 1 := by
  unfold Wm
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mul_self_of_mem (U (Multiplicative.ofAdd g)).2

lemma Wm_add (g h : G) : Wm U g * Wm U h = Wm U (g + h) := by
  unfold Wm
  rw [ofAdd_add, map_mul]
  rfl

lemma rhoA_psd : (rhoA U ϕ).PosSemidef := by
  unfold rhoA
  apply Matrix.PosSemidef.smul
  · exact Matrix.posSemidef_sum _ (fun g _ => proj_psd _)
  · have : ((Fintype.card G : ℂ))⁻¹ = (((Fintype.card G : ℝ))⁻¹ : ℝ) := by push_cast; rfl
    rw [this]
    exact Complex.zero_le_real.mpr (by positivity)

lemma rhoA_conj (g : G) : Wm U g * rhoA U ϕ * (Wm U g)ᴴ = rhoA U ϕ := by
  unfold rhoA
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have e : ∀ h : G, Wm U g * proj (phig U ϕ h) * (Wm U g)ᴴ = proj (phig U ϕ (g + h)) := by
    intro h
    rw [← proj_mulVec_left]
    unfold phig
    rw [Matrix.mulVec_mulVec, Wm_add]
  simp only [e]
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun h => rfl)

lemma rhoA_comm (g : G) : Commute (rhoA U ϕ) (Wm U g) := by
  have h1 := rhoA_conj U ϕ g
  have hu : (Wm U g)ᴴ * Wm U g = 1 := Wm_unit U g
  show rhoA U ϕ * Wm U g = Wm U g * rhoA U ϕ
  calc rhoA U ϕ * Wm U g = Wm U g * rhoA U ϕ * (Wm U g)ᴴ * Wm U g := by rw [h1]
    _ = Wm U g * rhoA U ϕ * ((Wm U g)ᴴ * Wm U g) := by simp only [Matrix.mul_assoc]
    _ = Wm U g * rhoA U ϕ := by rw [hu, Matrix.mul_one]

/-- `r(x) = x^{-1/2}` on `x > 0`, `0` otherwise. -/
noncomputable def rf (x : ℝ) : ℝ := if 0 < x then (Real.sqrt x)⁻¹ else 0

/-- The support indicator. -/
noncomputable def indf (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma ev_nonneg (i : κ) : 0 ≤ (rhoA_psd U ϕ).1.eigenvalues i :=
  (rhoA_psd U ϕ).eigenvalues_nonneg i

lemma R_rho_R : F (rhoA_psd U ϕ).1 rf * rhoA U ϕ * F (rhoA_psd U ϕ).1 rf =
    F (rhoA_psd U ϕ).1 indf := by
  calc F (rhoA_psd U ϕ).1 rf * rhoA U ϕ * F (rhoA_psd U ϕ).1 rf =
      F (rhoA_psd U ϕ).1 rf * F (rhoA_psd U ϕ).1 (fun x => x) * F (rhoA_psd U ϕ).1 rf := by
        rw [F_id]
    _ = _ := ?_
  rw [F_mul, F_mul]
  apply F_congr
  intro i
  have h0 := ev_nonneg U ϕ i
  unfold rf indf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    rw [Real.sq_sqrt h0]
  · simp

lemma S_R : F (rhoA_psd U ϕ).1 Real.sqrt * F (rhoA_psd U ϕ).1 rf = F (rhoA_psd U ϕ).1 indf := by
  rw [F_mul]
  apply F_congr
  intro i
  unfold rf indf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
  · simp

lemma R_S_R : F (rhoA_psd U ϕ).1 rf * F (rhoA_psd U ϕ).1 Real.sqrt * F (rhoA_psd U ϕ).1 rf =
    F (rhoA_psd U ϕ).1 rf := by
  rw [F_mul, F_mul]
  apply F_congr
  intro i
  unfold rf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
  · simp

lemma tr_R_rho : (F (rhoA_psd U ϕ).1 rf * rhoA U ϕ).trace = (F (rhoA_psd U ϕ).1 Real.sqrt).trace := by
  calc (F (rhoA_psd U ϕ).1 rf * rhoA U ϕ).trace =
      (F (rhoA_psd U ϕ).1 rf * F (rhoA_psd U ϕ).1 (fun x => x)).trace := by rw [F_id]
    _ = _ := ?_
  rw [F_mul]
  congr 1
  apply F_congr
  intro i
  have h0 := ev_nonneg U ϕ i
  unfold rf
  split_ifs with h
  · have hs : Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    rw [Real.sq_sqrt h0]
  · have : (rhoA_psd U ϕ).1.eigenvalues i = 0 := le_antisymm (not_lt.mp h) h0
    rw [this]
    simp

lemma rho_one_sub_P : rhoA U ϕ * (1 - F (rhoA_psd U ϕ).1 indf) = 0 := by
  have h1 : (1 : Matrix κ κ ℂ) = F (rhoA_psd U ϕ).1 (fun _ => 1) := by
    rw [F_const]; simp
  rw [h1]
  calc rhoA U ϕ * (F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf) =
      F (rhoA_psd U ϕ).1 (fun x => x) * (F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf) := by
        rw [F_id]
    _ = 0 := ?_
  have h2 : F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf =
      F (rhoA_psd U ϕ).1 (fun x => 1 - indf x) := by
    unfold F
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3
    funext i
    push_cast
    rfl
  rw [h2, F_mul]
  have h3 : F (rhoA_psd U ϕ).1 (fun x => x * (1 - indf x)) = F (rhoA_psd U ϕ).1 (fun _ => 0) := by
    apply F_congr
    intro i
    have h0 := ev_nonneg U ϕ i
    unfold indf
    split_ifs with h
    · ring
    · have : (rhoA_psd U ϕ).1.eigenvalues i = 0 := le_antisymm (not_lt.mp h) h0
      rw [this]; ring
  rw [h3, F_const]
  simp

lemma comm_R (g : G) : F (rhoA_psd U ϕ).1 rf * Wm U g = Wm U g * F (rhoA_psd U ϕ).1 rf := by
  have h := Commute.cfc_real (rhoA_comm U ϕ g) rf
  rw [cfc_eq_F (rhoA_psd U ϕ).1] at h
  exact h

lemma star_mulVec_dot (M : Matrix κ κ ℂ) (v w : κ → ℂ) :
    star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

lemma phig_R (g : G) : star (phig U ϕ g) ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ phig U ϕ g) =
    star ϕ ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ ϕ) := by
  unfold phig
  rw [star_mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Wm U g)ᴴ,
    comm_R, ← Matrix.mul_assoc, Wm_unit, Matrix.one_mul]

lemma card_ne : (Fintype.card G : ℂ) ≠ 0 := by
  have : 0 < Fintype.card G := Fintype.card_pos
  exact_mod_cast this.ne'

lemma tau_eq : star ϕ ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ ϕ) = (F (rhoA_psd U ϕ).1 Real.sqrt).trace := by
  rw [← tr_R_rho]
  have hp : ∀ g, star (phig U ϕ g) ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ phig U ϕ g) =
      star ϕ ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ ϕ) := phig_R U ϕ
  set R := F (rhoA_psd U ϕ).1 rf with hR
  have hρ : rhoA U ϕ = ((Fintype.card G : ℂ)⁻¹) • ∑ g, proj (phig U ϕ g) := rfl
  rw [hρ, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  simp only [trace_mul_proj, hp]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ card_ne,
    one_mul]

lemma P_herm : (F (rhoA_psd U ϕ).1 indf)ᴴ = F (rhoA_psd U ϕ).1 indf := F_herm _ _

lemma P_idem : F (rhoA_psd U ϕ).1 indf * F (rhoA_psd U ϕ).1 indf = F (rhoA_psd U ϕ).1 indf := by
  rw [F_mul]
  apply F_congr
  intro i
  unfold indf
  split_ifs <;> ring

lemma supp (g : G) : F (rhoA_psd U ϕ).1 indf *ᵥ phig U ϕ g = phig U ϕ g := by
  set P := F (rhoA_psd U ϕ).1 indf
  set v := (1 - P) *ᵥ phig U ϕ g with hv
  have h1 : rhoA U ϕ *ᵥ v = 0 := by
    rw [hv, Matrix.mulVec_mulVec, rho_one_sub_P, Matrix.zero_mulVec]
  have h2 : star v ⬝ᵥ (rhoA U ϕ *ᵥ v) = ((Fintype.card G : ℂ))⁻¹ *
      ∑ h, (((‖star (phig U ϕ h) ⬝ᵥ v‖ ^ 2 : ℝ)) : ℂ) := by
    rw [show rhoA U ϕ = ((Fintype.card G : ℂ)⁻¹) • ∑ g, proj (phig U ϕ g) from rfl]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [form_proj, Matrix.star_dotProduct, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
  rw [h1, dotProduct_zero] at h2
  have h3 : ∑ h, ‖star (phig U ϕ h) ⬝ᵥ v‖ ^ 2 = 0 := by
    have h4 : ((Fintype.card G : ℂ))⁻¹ * (((∑ h, ‖star (phig U ϕ h) ⬝ᵥ v‖ ^ 2 : ℝ)) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]; exact h2.symm
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (inv_ne_zero card_ne)
    · exact_mod_cast h5
  have h5 : star (phig U ϕ g) ⬝ᵥ v = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => sq_nonneg _)).mp h3 g (Finset.mem_univ _)
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P_herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, P_idem]
    abel
  have h6 : star v ⬝ᵥ v = 0 := by
    rw [hv, star_mulVec_dot, Matrix.mulVec_mulVec, hQ]
    exact h5
  have h7 : v = 0 := dotProduct_star_self_eq_zero.mp h6
  rw [hv, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h7
  exact h7.symm

lemma S_psd : (F (rhoA_psd U ϕ).1 Real.sqrt).PosSemidef :=
  F_psd _ _ (fun i => Real.sqrt_nonneg _)

lemma trS_real : (F (rhoA_psd U ϕ).1 Real.sqrt).trace =
    (((F (rhoA_psd U ϕ).1 Real.sqrt).trace.re : ℝ) : ℂ) := by
  have him : (F (rhoA_psd U ϕ).1 Real.sqrt).trace.im = 0 := by
    rw [F_trace, ← Complex.ofReal_sum, Complex.ofReal_im]
  exact Complex.ext (by simp) (by simp [him])

lemma phig_R_tau (g : G) : star (phig U ϕ g) ⬝ᵥ (F (rhoA_psd U ϕ).1 rf *ᵥ phig U ϕ g) =
    (((F (rhoA_psd U ϕ).1 Real.sqrt).trace.re : ℝ) : ℂ) := by
  rw [phig_R, tau_eq]
  exact trS_real U ϕ

lemma opt_g (g : G) (M : Matrix κ κ ℂ) (hM : M.PosSemidef) :
    (star (phig U ϕ g) ⬝ᵥ (M *ᵥ phig U ϕ g)).re ≤
      (F (rhoA_psd U ϕ).1 Real.sqrt).trace.re * (M * F (rhoA_psd U ϕ).1 Real.sqrt).trace.re := by
  set S := F (rhoA_psd U ϕ).1 Real.sqrt with hS
  set R := F (rhoA_psd U ϕ).1 rf with hR
  set τ := S.trace.re with hτ
  set v := phig U ϕ g with hv
  have hSh : Sᴴ = S := F_herm _ _
  have hRh : Rᴴ = R := F_herm _ _
  -- v = S (R v)
  have hvSR : S *ᵥ (R *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hS, hR, S_R, supp]
  obtain ⟨B, hB⟩ := psd_eq_BB S (S_psd U ϕ)
  have hcs : ∀ x, ‖star v ⬝ᵥ x‖ ^ 2 ≤ τ * (star x ⬝ᵥ (S *ᵥ x)).re := by
    intro x
    have e1 : star v ⬝ᵥ x = star (B *ᵥ (R *ᵥ v)) ⬝ᵥ (B *ᵥ x) := by
      rw [star_mulVec_dot B (R *ᵥ v) (B *ᵥ x), Matrix.mulVec_mulVec, ← hB]
      conv_lhs => rw [← hvSR]
      rw [star_mulVec_dot S (R *ᵥ v) x, hSh]
    have e2 : (star (B *ᵥ (R *ᵥ v)) ⬝ᵥ (B *ᵥ (R *ᵥ v))).re = τ := by
      rw [star_mulVec_dot, Matrix.mulVec_mulVec, ← hB, star_mulVec_dot, hRh, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hR, hS, R_S_R, hv, phig_R_tau, Complex.ofReal_re]
    have e3 : (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re = (star x ⬝ᵥ (S *ᵥ x)).re := by
      rw [star_mulVec_dot, Matrix.mulVec_mulVec, ← hB]
    rw [e1, ← e2, ← e3]
    exact cs_sum _ _
  have hX : ((τ : ℂ) • S - proj v).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hSh, proj_herm',
        Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        form_proj, hS, F_form]
      set a : ℝ := ∑ i, Real.sqrt ((rhoA_psd U ϕ).1.eigenvalues i) *
        ‖(star ((rhoA_psd U ϕ).1.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ x) i‖ ^ 2 with ha
      have hxa : (star x ⬝ᵥ (S *ᵥ x)).re = a := by
        rw [hS, F_form, ← Complex.ofReal_sum, Complex.ofReal_re]
      have hc := hcs x
      rw [hxa] at hc
      have e4 : (star x ⬝ᵥ v) * (star v ⬝ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.star_dotProduct, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
      rw [e4, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.mpr (by rw [← ha]; linarith)
  have ht := trace_psd_mul_nonneg M _ hM hX
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, trace_mul_proj,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at ht
  linarith

lemma one_sub_P_psd : (1 - F (rhoA_psd U ϕ).1 indf).PosSemidef := by
  have h1 : (1 : Matrix κ κ ℂ) = F (rhoA_psd U ϕ).1 (fun _ => 1) := by
    rw [F_const]; simp
  have h2 : F (rhoA_psd U ϕ).1 (fun _ => 1) - F (rhoA_psd U ϕ).1 indf =
      F (rhoA_psd U ϕ).1 (fun x => 1 - indf x) := by
    unfold F
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3
    funext i
    push_cast
    rfl
  rw [h1, h2]
  apply F_psd
  intro i
  unfold indf
  split_ifs <;> norm_num

lemma proj_smul' (c : ℂ) (v : κ → ℂ) : proj (c • v) = (c * star c) • proj v := by
  ext i j
  unfold proj
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul',
    Matrix.smul_apply]
  ring

lemma csq : ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) =
    ((Fintype.card G : ℂ))⁻¹ := by
  have hs : star ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) = ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  rw [hs, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

lemma sum_proj_prime : ∑ g, proj (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) = rhoA U ϕ := by
  simp only [proj_smul', csq]
  rw [← Finset.smul_sum]
  rfl

lemma invSqrt_eq : invSqrt (rhoA U ϕ) = F (rhoA_psd U ϕ).1 rf := by
  unfold invSqrt
  exact cfc_eq_F (rhoA_psd U ϕ).1 rf

lemma sqrtM_eq : sqrtM (rhoA U ϕ) = F (rhoA_psd U ϕ).1 Real.sqrt := by
  unfold sqrtM
  exact cfc_eq_F (rhoA_psd U ϕ).1 Real.sqrt

lemma pgm_eq (s : G) :
    pgm (fun g => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) 0 s =
      F (rhoA_psd U ϕ).1 rf * proj (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ s) *
        F (rhoA_psd U ϕ).1 rf + if s = 0 then 1 - F (rhoA_psd U ϕ).1 indf else 0 := by
  unfold pgm
  simp only
  rw [sum_proj_prime, invSqrt_eq, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_proj_prime, R_rho_R]

lemma pgm_succ (g : G) :
    (star (phig U ϕ g) ⬝ᵥ (pgm (fun g => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) 0 g *ᵥ
      phig U ϕ g)).re = (Fintype.card G : ℝ)⁻¹ * ((F (rhoA_psd U ϕ).1 Real.sqrt).trace.re) ^ 2 := by
  rw [pgm_eq, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have h2 : (star (phig U ϕ g) ⬝ᵥ ((if g = 0 then 1 - F (rhoA_psd U ϕ).1 indf else 0) *ᵥ
      phig U ϕ g)).re = 0 := by
    split_ifs
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, supp, sub_self, dotProduct_zero, Complex.zero_re]
    · rw [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
  rw [h2, add_zero]
  set R := F (rhoA_psd U ϕ).1 rf with hR
  set c : ℂ := ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) with hc
  set τ := (F (rhoA_psd U ϕ).1 Real.sqrt).trace.re with hτ
  have hRh : Rᴴ = R := F_herm _ _
  have hτ' : star (phig U ϕ g) ⬝ᵥ (R *ᵥ phig U ϕ g) = (τ : ℂ) := phig_R_tau U ϕ g
  have hsc : star c = c := by
    rw [hc, ← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  have e1 : star (phig U ϕ g) ⬝ᵥ ((R * proj (c • phig U ϕ g) * R) *ᵥ phig U ϕ g) =
      (c * τ) * (c * τ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    conv_lhs => rw [← hRh]
    rw [← star_mulVec_dot, hRh, form_proj, dotProduct_smul, smul_eq_mul, star_smul, smul_dotProduct,
      smul_eq_mul, hsc, star_mulVec_dot, hRh, hτ']
  rw [e1]
  have hcc : c * c = ((((Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) := by
    have := csq (G := G)
    rw [← hc, hsc] at this
    rw [this]
    push_cast
    rfl
  have : (c * τ) * (c * τ) = (c * c) * ((τ : ℂ) ^ 2) := by ring
  rw [this, hcc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end GU

end L42

open L42 in
theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Multiplicative G →* Matrix.unitaryGroup κ ℂ) (ϕ : κ → ℂ) (hϕ : IsUnitVec ϕ) :
    let ϕg : G → κ → ℂ := fun g => (U (Multiplicative.ofAdd g) : Matrix κ κ ℂ) *ᵥ ϕ
    let ρavg : Matrix κ κ ℂ := ((Fintype.card G : ℂ)⁻¹) • ∑ g, proj (ϕg g)
    let Popt : ℝ := (Fintype.card G : ℝ)⁻¹ * ((sqrtM ρavg).trace.re) ^ 2
    let PGM := pgm (fun g => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • ϕg g) 0
    (∀ M : G → Matrix κ κ ℂ, IsPOVM M →
        (Fintype.card G : ℝ)⁻¹ * ∑ g, succProb M g (ϕg g) ≤ Popt) ∧
      IsPOVM PGM ∧ (Fintype.card G : ℝ)⁻¹ * ∑ g, succProb PGM g (ϕg g) = Popt := by
  intro ϕg ρavg Popt PGM
  have hρ : ρavg = rhoA U ϕ := rfl
  set τ := (F (rhoA_psd U ϕ).1 Real.sqrt).trace.re with hτ
  have hPopt : Popt = (Fintype.card G : ℝ)⁻¹ * τ ^ 2 := by
    show (Fintype.card G : ℝ)⁻¹ * ((sqrtM ρavg).trace.re) ^ 2 = _
    rw [hρ, sqrtM_eq]
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    rw [hPopt]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard.le)
    calc ∑ g, succProb M g (ϕg g) ≤ ∑ g, τ * (M g * F (rhoA_psd U ϕ).1 Real.sqrt).trace.re :=
          Finset.sum_le_sum (fun g _ => opt_g U ϕ g (M g) (hM.1 g))
      _ = τ * ((∑ g, M g) * F (rhoA_psd U ϕ).1 Real.sqrt).trace.re := by
          rw [← Finset.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ = τ ^ 2 := by rw [hM.2, Matrix.one_mul, sq]
  · constructor
    · intro s
      show (pgm (fun g => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) 0 s).PosSemidef
      rw [pgm_eq]
      apply Matrix.PosSemidef.add
      · have := (proj_psd (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ s)).conjTranspose_mul_mul_same
          (F (rhoA_psd U ϕ).1 rf)
        rwa [F_herm] at this
      · split_ifs
        · exact one_sub_P_psd U ϕ
        · exact Matrix.PosSemidef.zero
    · show ∑ s, pgm (fun g => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℂ) • phig U ϕ g) 0 s = 1
      simp only [pgm_eq]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← Matrix.sum_mul,
        ← Matrix.mul_sum, sum_proj_prime, R_rho_R]
      abel
  · rw [hPopt]
    have e : ∀ g, succProb PGM g (ϕg g) = (Fintype.card G : ℝ)⁻¹ * τ ^ 2 := fun g => pgm_succ U ϕ g
    simp only [e]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne',
      one_mul]

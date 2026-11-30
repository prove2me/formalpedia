-- Prove2me | solution 1 for PositivityTheory.KB.MeanLatticeAction.mean_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:46:57.791923+00:00
-- url     : https://prove2.me/submissions/7a0f30b5-bea8-44b6-9325-8fd9b40b411c

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_a6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MeanLatticeCounts_CountableLatS
import Theorems.hex_e6.hex_5c.Thm_PositivityTheory_KB_MeanLatticeAction_mean_shift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
namespace PositivityTheory.KB.MeanLatticeAction
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem fr_eq_of_actL_eq {q : ℕ} (ω : Form (HS L N) q) {x y : Gp L N}
    (h : actL x = actL y) : fr ω x = fr ω y := by
  unfold fr; rw [h]
private theorem fr_mul_eq_comp_actL_of_fixes_one {q : ℕ} (ω : Form (HS L N) q) (x u : Gp L N)
    (hu : actL u (one L N).1 = (one L N).1) :
    fr ω (x * u) = (fr ω x).compContinuousLinearMap (actL u) := by
  have hc : actL (x * u) = (actL x).comp (actL u) := by
    ext h; simp [actL_mul]
  unfold fr
  rw [hc, ContinuousLinearMap.comp_apply, hu]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.coe_comp']
  rfl
private theorem fr_emb_mul_eq_of_fInv {q : ℕ} (ω : Form (HS L N) q) (hγ : ∀ γ, FInv ω (emb L N γ))
    (γ : Gm L N) (x : Gp L N) : fr ω (emb L N γ * x) = fr ω x := by
  have hc : actL (emb L N γ * x) = (actL (emb L N γ)).comp (actL x) := by
    ext h; simp [actL_mul]
  have hp : actL x (one L N).1 ∈ Pos L N := actL_pos x (one L N).2
  unfold fr
  rw [hc, ContinuousLinearMap.comp_apply, ← hγ γ _ hp]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.coe_comp']
  rfl
private theorem exists_emb_eq_ofS_of_mem_latS (g : Sp L N) (hg : g ∈ latS L N) :
    ∃ γ : Gm L N, ofS L N g = emb L N γ := by
  obtain ⟨A, rfl⟩ := hg
  refine ⟨Matrix.SpecialLinearGroup.toGL A, ?_⟩
  funext w
  apply Units.ext
  ext i j
  rfl
private theorem exists_ofS_actL_eq_of_fixes_one (hN : 1 ≤ N) (u : Gp L N) (hu : actL u (one L N).1 = (one L N).1) :
    ∃ k : Sp L N, actL u = actL (ofS L N k) := by
  have hone : ∀ w, mat ((one L N) : HS L N) w = 1 := by
    intro w; unfold one; simp [mat_mkHS]
  have hN0 : N ≠ 0 := by omega
  have hV : ∀ w, ((u w)⁻¹).valᴴ * ((u w)⁻¹).val = 1 := by
    intro w
    have := congrArg (fun h => mat h w) hu
    simp only [mat_actL, hone, Matrix.mul_one] at this
    exact this
  have hdet : ∀ w, ‖(u w).val.det‖ = 1 := by
    intro w
    have h1 := congrArg Matrix.det (hV w)
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    have h2 : ‖((u w)⁻¹).val.det‖ = 1 := by
      have h3 : ((‖((u w)⁻¹).val.det‖ : ℂ)) ^ 2 = 1 := by
        rw [← Complex.conj_mul']; simpa using h1
      have h4 : ‖((u w)⁻¹).val.det‖ ^ 2 = 1 := by exact_mod_cast h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4
    have h5 := congrArg Matrix.det (Units.mul_inv (u w))
    rw [Matrix.det_mul, Matrix.det_one] at h5
    have h6 := congrArg norm h5
    rw [norm_mul, h2, mul_one, norm_one] at h6
    exact h6
  set c : InfinitePlace L → ℂ := fun w => (u w).val.det ^ ((N : ℂ)⁻¹) with hc
  have hcN : ∀ w, c w ^ N = (u w).val.det := fun w => Complex.cpow_nat_inv_pow _ hN0
  have hcn : ∀ w, ‖c w‖ = 1 := by
    intro w
    have h1 := congrArg norm (hcN w)
    rw [norm_pow, hdet] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).mp h1
  have hc0 : ∀ w, c w ≠ 0 := fun w h => by simpa [h] using hcn w
  have hU0 : ∀ w, (u w).val.det ≠ 0 := fun w h => by simpa [h] using hdet w
  let k : Sp L N := fun w => ⟨(c w)⁻¹ • (u w).val, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hcN, inv_mul_cancel₀ (hU0 w)]⟩
  refine ⟨k, ?_⟩
  ext h : 1
  apply HS_ext
  intro w
  rw [mat_actL, mat_actL]
  have hk : ((ofS L N k w)⁻¹).val = c w • ((u w)⁻¹).val := by
    rw [Matrix.coe_units_inv]
    apply Matrix.inv_eq_left_inv
    have : (ofS L N k w).val = (c w)⁻¹ • (u w).val := rfl
    rw [this, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hc0 w), one_smul]
    exact Units.inv_mul (u w)
  have hs : c w * star (c w) = 1 := by
    rw [mul_comm, show star (c w) = (starRingEnd ℂ) (c w) from rfl, Complex.conj_mul', hcn w]; simp
  rw [hk, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hs, one_smul]
end PositivityTheory.KB.MeanLatticeAction
namespace PositivityTheory.KB
end PositivityTheory.KB
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MeanLatticeAction
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MeanLatticeAction
theorem _root_.solution (hN : 1 ≤ N) (d : Dom L N) {q : ℕ} (ω : Form (HS L N) q)
    (hγ : ∀ γ, FInv ω (emb L N γ)) (hs : ∀ s, FInv ω (scal L N s))
    (hi : IntegrableOn (fun x => fr ω (ofS L N x)) d.D d.μ) {u : Gp L N}
    (hu : actL u (one L N).1 = (one L N).1) :
    (∫ y in d.D, fr ω (ofS L N y) ∂d.μ).compContinuousLinearMap (actL u) =
      ∫ y in d.D, fr ω (ofS L N y) ∂d.μ := by
  obtain ⟨k, hk⟩ := exists_ofS_actL_eq_of_fixes_one hN u hu
  have hinv : ∀ (g : latS L N) (x : Sp L N),
      fr ω (ofS L N ((g : Sp L N) * x)) = fr ω (ofS L N x) := by
    intro g x
    obtain ⟨γ, hγe⟩ := exists_emb_eq_ofS_of_mem_latS (g : Sp L N) g.2
    rw [map_mul, hγe]
    exact fr_emb_mul_eq_of_fInv ω hγ γ _
  have step : ∀ y : Sp L N, (fr ω (ofS L N y)).compContinuousLinearMap (actL u) =
      fr ω (ofS L N (y * k)) := by
    intro y
    rw [← fr_mul_eq_comp_actL_of_fixes_one ω _ u hu]
    apply fr_eq_of_actL_eq
    ext h : 1
    simp [map_mul, actL_mul, hk]
  have hcomm := (ContinuousAlternatingMap.compContinuousLinearMapCLM (actL u)).integral_comp_comm hi
  have happ : ∀ F : HS L N [⋀^Fin q]→L[ℝ] ℝ,
      ContinuousAlternatingMap.compContinuousLinearMapCLM (actL u) F = F.compContinuousLinearMap (actL u) :=
    fun F => rfl
  rw [happ] at hcomm
  simp only [happ, step] at hcomm
  rw [← hcomm]
  exact mean_shift d (fun y => fr ω (ofS L N y)) hinv k
end PositivityTheory.KB.MeanLatticeAction

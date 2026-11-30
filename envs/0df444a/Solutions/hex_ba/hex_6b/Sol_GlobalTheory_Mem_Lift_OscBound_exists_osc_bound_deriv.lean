-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.exists_osc_bound_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:04.601143+00:00
-- url     : https://prove2.me/submissions/13be18c9-64e5-4619-8b56-26c1efb88c19

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
import Theorems.hex_0b.hex_ae.Thm_GlobalTheory_Mem_Lift_OscBound_isOsc_osc
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_Mem_Lift_OscBound_norm_osc_le
import Theorems.hex_ec.hex_90.Thm_GlobalTheory_Mem_Lift_OscBound_hasDerivAt_osc
import Theorems.hex_b0.hex_3f.Thm_GlobalTheory_Mem_Lift_OscBound_quad_comp
import Theorems.hex_06.hex_f6.Thm_GlobalTheory_Mem_Lift_OscBound_isQuadOf_comp
import Theorems.hex_29.hex_16.Thm_GlobalTheory_Mem_Lift_OscBound_norm_det_le
import Theorems.hex_3a.hex_13.Thm_GlobalTheory_Mem_Lift_OscBound_detPlus_sandwich
import Theorems.hex_73.hex_36.Thm_GlobalTheory_Mem_Lift_OscBound_hasDerivAt_kL
import Theorems.hex_64.hex_2d.Thm_GlobalTheory_Mem_Lift_OscBound_differentiableAt_dP
import Theorems.hex_a0.hex_92.Thm_GlobalTheory_Mem_Lift_OscBound_omJ_kM
import Theorems.hex_14.hex_85.Thm_GlobalTheory_Mem_Lift_OscBound_detPlus_cocycle
import Theorems.hex_ca.hex_4c.Thm_GlobalTheory_Mem_Lift_OscDeriv_hasDerivAt_osc
import Theorems.hex_68.hex_3f.Thm_GlobalTheory_RealWeil_UnitaryOsc_cplx_cplx
import Theorems.hex_0f.hex_90.Thm_GlobalTheory_RealWeil_UnitaryOsc_isHeis_comp
import Theorems.hex_a1.hex_a0.Thm_GlobalTheory_RealWeil_UnitaryOsc_isOsc_comp
import Theorems.hex_1d.hex_a3.Thm_GlobalTheory_RealWeil_UnitaryOsc_omJ_cplx
import Theorems.hex_2c.hex_20.Thm_GlobalTheory_RealWeil_UnitaryOsc_sm_comp_iff
import Theorems.hex_c4.hex_f0.Thm_GlobalTheory_hermitian_congr_involution
import Theorems.hex_38.hex_07.Thm_P2M_GlobalTheory_RealWeil_UnitaryOsc_detPlus_one__5bca5be2c3a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ), Hᴴ = H → H.det ≠ 0 → ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (ρ : (ι → ℂ) → B →L[ℂ] B), IsHeis (fun x y => (star y ⬝ᵥ H *ᵥ x).im) ρ → ∀ (G : Type) [Group G] (m : G →* Matrix ι ι ℂ), (∀ g, (m g)ᴴ * H * m g = H) → ∃ Ω : G → B → B, IsOsc ρ (fun g v => m g *ᵥ v) Ω ∧ (∃ N : ℕ, ∀ f, Sm ρ f → ∃ C : ℝ, ∀ g, ‖Ω g f‖ ≤ C * (1 + ∑ i, ∑ j, ‖m g i j‖) ^ N) ∧ ∀ (γ : ℝ → G) (X : Matrix ι ι ℂ), γ 0 = 1 → (∀ i j, HasDerivAt (fun t => m (γ t) i j) (X i j) 0) → ∀ (κ : Type) [Fintype κ] (c : κ → ℂ) (p q : κ → ι → ℂ), IsQuadOf (fun x y => (star y ⬝ᵥ H *ᵥ x).im) (fun v => X *ᵥ v) c p q → ∃ lam : ℂ, ∀ f, Sm ρ f → HasDerivAt (fun t => Ω (γ t) f) (quad ρ c p q f + lam • f) 0 := by
  intro ι _ _ H h1 h2 B _ _ _ ρ hρ G _ m hm
  obtain ⟨R, s, hR, hs1, hs2, rfl⟩ := GlobalTheory.hermitian_congr_involution ι H h1 h2
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det R).2 hR.isUnit
  have hback : ∀ X : Matrix ι ι ℂ, (u⁻¹).1ᴴ * (u.1ᴴ * X * u.1) * (u⁻¹).1 = X := fun X =>
    calc _ = (u.1 * (u⁻¹).1)ᴴ * X * (u.1 * (u⁻¹).1) := by simp only [mul_assoc, conjTranspose_mul]
      _ = X := by simp
  let E₀ : (ι → ℂ) ≃L[ℝ] (ι → ℂ) := ContinuousLinearEquiv.equivOfInverse (mvL (u⁻¹).1) (mvL u.1)
    (fun v => by simp) fun v => by simp
  let E : EuclideanSpace ℂ ι ≃L[ℝ] (ι → ℂ) := (crd ι).trans E₀
  have hE : ∀ v, E v = (u⁻¹).1 *ᵥ crd ι v := fun _ => rfl
  have hJ := cplx_cplx s hs1 hs2
  have hEom : ∀ x y, (star (E y) ⬝ᵥ (u.1ᴴ * s * u.1) *ᵥ E x).im = omJ (cplx s hs1 hs2) x y := fun x y => by
    rw [hE, hE, form_mulVec, hback, omJ_cplx]
  have hρ' : IsHeis (omJ (cplx s hs1 hs2)) fun v => ρ (E v) :=
    isHeis_comp hρ (E : EuclideanSpace ℂ ι →L[ℝ] (ι → ℂ)) hEom
  let m' : G →* Matrix ι ι ℂ :=
    { toFun := fun g => u.1 * m g * (u⁻¹).1
      map_one' := by simp
      map_mul' := fun g g' => by simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left] }
  have hm' : ∀ g, m' g = u.1 * m g * (u⁻¹).1 := fun _ => rfl
  have hms : ∀ g, (m' g)ᴴ * s * m' g = s := fun g => by
    calc _ = (u⁻¹).1ᴴ * ((m g)ᴴ * (u.1ᴴ * s * u.1) * m g) * (u⁻¹).1 := by
          simp only [hm', mul_assoc, conjTranspose_mul]
      _ = s := by rw [hm, hback]
  have hEk : ∀ (M : Matrix ι ι ℂ) v, E (kL (u.1 * M * (u⁻¹).1) v) = M *ᵥ E v := fun M v => by
    simp only [hE, crd_kL, mulVec_mulVec, mul_assoc, Units.inv_mul_cancel_left]
  have hom := omJ_kM hs1 hs2 m' hms
  have hc1 : (fun g => dP s (m' g)) 1 = 1 := by simp only [map_one, detPlus_one₂]
  obtain ⟨hl, hmu⟩ := detPlus_cocycle hs1 hs2 m' hms
  have hΩ := isOsc_osc (c := fun g => dP s (m' g)) hJ hρ' hom hc1 hl hmu
  have hkM : ∀ g, kM m' g = kL (u.1 * m g * (u⁻¹).1) := fun _ => rfl
  have hΩ' : IsOsc ρ (fun g v => m g *ᵥ v) fun g => osc hρ' hom (fun g => dP s (m' g)) (MonoidHom.id G g) :=
    isOsc_comp E (MonoidHom.id G) (fun g v => by rw [MonoidHom.id_apply, hkM, hEk]) hΩ
  simp only [MonoidHom.id_apply] at hΩ'
  refine ⟨fun g => osc hρ' hom (fun g => dP s (m' g)) g, hΩ',
    ⟨Fintype.card ι, fun f hf => ?_⟩, fun γ X hγ hX κ _ a p q hq => ?_⟩
  · obtain ⟨K, hK0, hK⟩ := norm_osc_le (c := fun g => dP s (m' g)) hJ hρ' hom ((sm_comp_iff E ρ f).2 hf)
    obtain ⟨L, hL⟩ := norm_det_le (sand ((1 / 2 : ℂ) • ((1 + s) * u.1)) (u⁻¹).1)
      (Matrix.of.symm ((1 / 2 : ℂ) • (1 - s)))
    refine ⟨L * K, fun g => (hK g).trans ?_⟩
    rw [mul_right_comm, hm', detPlus_sandwich]
    exact mul_le_mul_of_nonneg_right (hL _) hK0
  · have hkX : HasDerivAt (fun t => kM m' (γ t)) (kL (u.1 * X * (u⁻¹).1)) 0 := hasDerivAt_kL u.1 (u⁻¹).1 hX
    have hcγ : DifferentiableAt ℝ (fun t => dP s (m' (γ t))) 0 := differentiableAt_dP s u.1 (u⁻¹).1 hX
    obtain ⟨l, hl⟩ := hasDerivAt_osc (c := fun g => dP s (m' g)) hJ hρ' hom hc1 γ hγ _ hkX hcγ a _ _
      (isQuadOf_comp E hEom (hEk X) hq)
    refine ⟨l, fun f hf => ?_⟩
    have := hl f ((sm_comp_iff E ρ f).2 hf)
    rwa [quad_comp] at this
end GlobalTheory.Mem.Lift.OscBound

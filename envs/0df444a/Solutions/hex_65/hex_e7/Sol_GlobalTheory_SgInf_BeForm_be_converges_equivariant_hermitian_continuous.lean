-- Prove2me | solution 1 for GlobalTheory.SgInf.BeForm.be_converges_equivariant_hermitian_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:44:18.87731+00:00
-- url     : https://prove2.me/submissions/2b29c38a-5b5f-4bb8-a691-dd8b6a9de7f4

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitian
import Theorems.hex_46.hex_71.Thm_GlobalTheory_SgInf_BeForm_integrable_bint
import Theorems.hex_27.hex_0d.Thm_GlobalTheory_SgInf_BeForm_be_left
import Theorems.hex_17.hex_fc.Thm_GlobalTheory_SgInf_BeForm_be_right
import Theorems.hex_03.hex_ed.Thm_GlobalTheory_SgInf_BeForm_be_adjoint
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_SgInf_BeForm_be_continuousOn
import Theorems.hex_02.hex_57.Thm_GlobalTheory_T_besselOpNormPowerIntegral_lt_top_closedSubgroup
import Theorems.hex_e6.hex_9c.Thm_GlobalTheory_T_besselSubgroupRepTwisted_isUnitaryRep
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_T_bessel_constant_bounds_of_ge_two_n_pow_five
import Theorems.hex_81.hex_12.Thm_GlobalTheory_T_bessel_subgroups_closed_unitaryW_compact
import Theorems.hex_c2.hex_db.Thm_GlobalTheory_T_unimodular_besselSubgroups_UW_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BeForm
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace GlobalTheory.SgInf.BeForm
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)) , Std σ w a μG d → Side z π μS → ∀ V : Set H, (∀ g ∈ GG k r, ∀ v ∈ V, σ g v ∈ V) → Decay σ V a → ∀ u ∈ V, ∀ u' ∈ V, Integrable (fun s : Mt k r => coef σ u u' (Matrix.of s) • PiS (psiGen k r z c) π (Matrix.of s)⁻¹) μS ∧ (∀ t ∈ Sset k r z, be (psiGen k r z c) π μS σ (σ t u) u' = (PiS (psiGen k r z c) π t).comp (be (psiGen k r z c) π μS σ u u') ∧ be (psiGen k r z c) π μS σ u (σ t u') = (be (psiGen k r z c) π μS σ u u').comp (PiS (psiGen k r z c) π t⁻¹)) ∧ ContinuousLinearMap.adjoint (be (psiGen k r z c) π μS σ u u') = be (psiGen k r z c) π μS σ u' u ∧ ContinuousOn (fun x => be (psiGen k r z c) π μS σ (σ x u) u') (GG k r) := by
  intro k r H _ _ _ Wp _ _ _ _ σ w a μG d z c π μS hStd hSide V hV hDec u hu u' hu'
  obtain ⟨hk, hσ, -, -, -, -, ha5, -, -⟩ := hStd
  obtain ⟨hz, hT, hπ, hHaar, -⟩ := hSide
  have hS : IsClosedSub k r (Sset k r z) := (GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact k r z hz hT).2.2.2.1
  have h47 := GlobalTheory.T.besselSubgroupRepTwisted_isUnitaryRep k r z c π hz hT hπ
  have hU : IsUnimod (Sset k r z) μS := (GlobalTheory.T.unimodular_besselSubgroups_UW_N k r z hz hT μS).1 hHaar
  have hb := GlobalTheory.T.bessel_constant_bounds_of_ge_two_n_pow_five k r a hk ha5
  have hn : (0:ℝ) ≤ 2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hapos : 0 < a := by linarith [hb.1]
  have hint : normInt μS a < ⊤ := GlobalTheory.T.besselOpNormPowerIntegral_lt_top_closedSubgroup k r _ μS a hS hHaar (by linarith [hb.1])
  obtain ⟨C, hC⟩ := hDec u hu u' hu'
  obtain ⟨C', hC'⟩ := hDec u' hu' u hu
  have hPc := h47.2.2.2.1
  have hPb : ∀ s ∈ Sset k r z, ‖PiS (psiGen k r z c) π s‖ ≤ 1 := fun s hs => (h47.2.2.1 s hs).1
  have hPa : ∀ s ∈ Sset k r z, ContinuousLinearMap.adjoint (PiS (psiGen k r z c) π s) =
      PiS (psiGen k r z c) π s⁻¹ := fun s hs => (h47.2.2.1 s hs).2
  have hI := GlobalTheory.SgInf.BeForm.integrable_bint hS hσ hPc hPb hHaar hint hC
  have hI' := GlobalTheory.SgInf.BeForm.integrable_bint hS hσ hPc hPb hHaar hint hC'
  refine ⟨hI, fun t ht => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact GlobalTheory.SgInf.BeForm.be_left hS hσ h47.2.1 hHaar hU hI ht
  · exact GlobalTheory.SgInf.BeForm.be_right hS hσ h47.2.1 hHaar hI ht
  · exact GlobalTheory.SgInf.BeForm.be_adjoint hS hσ hPa hHaar hU hI hI'
  · exact GlobalTheory.SgInf.BeForm.be_continuousOn hS hσ hPc hPb hHaar hint hapos hC
end GlobalTheory.SgInf.BeForm

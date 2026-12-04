-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArchPI.rankOneAvg_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:23.569942+00:00
-- url     : https://prove2.me/submissions/302e090e-ba0d-45cb-95c0-debf2d1e7a08

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_CompanionTheory_ArchPI_inner_rep
import Theorems.hex_2f.hex_21.Thm_GlobalTheory_CompanionTheory_ArchPI_rep_mul_apply
import Theorems.hex_a5.hex_6d.Thm_CompanionTheory_D_gk_admitted_integrable_cont
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_SchurOrth_inner_rep
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchPI
open CompanionTheory.Rg.Fl CompanionTheory.D.gk.admitted
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : K →* (H →L[ℂ] H)}
variable [μ.IsMulLeftInvariant]
namespace GlobalTheory.CompanionTheory.ArchPI
theorem _root_.solution (hiso : ∀ g v, ‖σ g v‖ = ‖v‖) (hc : ∀ v, Continuous fun x => σ x v) {s u : H}
    {B : H →L[ℂ] H} (hB : ∀ x, B x = ∫ k, ⟪σ k s, x⟫_ℂ • σ k u ∂μ) (g : K) (x : H) :
    B (σ g x) = σ g (B x) := by
  have hi : Integrable (fun k => ⟪σ k s, x⟫_ℂ • σ k u) μ :=
    integrable_cont (((hc s).inner continuous_const).smul (hc u))
  rw [hB, hB, ← (σ g).integral_comp_comm hi,
    ← integral_mul_left_eq_self (μ := μ) (fun k => ⟪σ k s, σ g x⟫_ℂ • σ k u) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  show ⟪σ (g * k) s, σ g x⟫_ℂ • σ (g * k) u = σ g (⟪σ k s, x⟫_ℂ • σ k u)
  rw [rep_mul_apply, rep_mul_apply, inner_rep hiso, map_smul]
end GlobalTheory.CompanionTheory.ArchPI

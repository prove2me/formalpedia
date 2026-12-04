-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArchPI.rep_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:19.336586+00:00
-- url     : https://prove2.me/submissions/a9661822-4f1d-4767-9d20-f14504022de1

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Theorems.hex_2f.hex_21.Thm_GlobalTheory_CompanionTheory_ArchPI_rep_mul_apply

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
variable {K : Type} [Group K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.ArchPI
theorem _root_.solution (σ : K →* (H →L[ℂ] H)) (k : K) (x : H) : σ k (σ k⁻¹ x) = x := by
  rw [← rep_mul_apply, mul_inv_cancel, map_one, ContinuousLinearMap.one_apply]
end GlobalTheory.CompanionTheory.ArchPI

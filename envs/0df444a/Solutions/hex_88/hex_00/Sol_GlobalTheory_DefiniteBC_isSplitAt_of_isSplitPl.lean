-- Prove2me | solution 1 for GlobalTheory.DefiniteBC.isSplitAt_of_isSplitPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:32:24.542393+00:00
-- url     : https://prove2.me/submissions/31728cee-23e2-4d31-b2d8-57abe8118781

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeDistinctness
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_46.hex_94.Thm_GlobalTheory_CuspRep_host_complexConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DefiniteBC
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
attribute [local instance] host_isCMField
variable {A : NAut N}
namespace GlobalTheory.DefiniteBC
theorem _root_.solution {w : PlE H} (h : IsSplitPl H w) : IsSplitAt w := by
  obtain ⟨x, hx, hy⟩ := h
  let c := IsCMField.ringOfIntegersComplexConj H.E
  refine ⟨w.comap c.toRingEquiv.toRingHom c.surjective, fun e => hy (c x) (host_complexConj H x) ?_,
    HeightOneSpectrum.ext (Ideal.ext fun y => ?_)⟩
  · rw [← e] at hx
    exact hx
  · change c (algebraMap _ _ y) ∈ w.asIdeal ↔ algebraMap _ _ y ∈ w.asIdeal
    rw [c.commutes]
end GlobalTheory.DefiniteBC

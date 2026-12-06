-- Prove2me | solution 1 for GlobalTheory.ExportSeries.TupleChars.resAt_of_isResAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:54:56.293888+00:00
-- url     : https://prove2.me/submissions/67f543e5-d34d-4e8b-af0f-eb31d1ff03e9

import Mathlib
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_3d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGood
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_ef.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTuple
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9d.hex_7e.Thm_GlobalTheory_ExportSeries_idemAt_eq
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.TupleChars
variable {D : D7}
open GlobalTheory.StepLaw (ResAt UnrOff)
namespace GlobalTheory.ExportSeries.TupleChars
theorem _root_.solution {χ : (AE D)ˣ →* Circle} {PP : Pl D.host.E} {c : (kP PP)ˣ →* Circle} (h : IsResAt χ PP c) :
    ResAt χ PP (Circle.toUnits.comp c) := by
  intro e he x hx hi u hu
  have he' := idemAt_eq he
  rw [h x (by rw [he']; linear_combination (-1 : AE D) * hx) hi u hu.symm]
  rfl
end GlobalTheory.ExportSeries.TupleChars

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice2.lev_finGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:20:43.775782+00:00
-- url     : https://prove2.me/submissions/a4f9c7bd-8d2d-4018-9cbf-c4d1bece6b40

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
theorem _root_.solution (a : GL (Fin r) (Af E)) (b : GL (Fin s) (Af E)) :
    lev (Ad E) r s (finGL E r a, finGL E s b) = finGL E (r + s) (lev (Af E) r s (a, b)) := by
  refine ga_ext ?_ ?_
  · rw [map_lev, pInf_finGL, pInf_finGL, pInf_finGL]
    exact map_one _
  · rw [map_lev, pFin_finGL, pFin_finGL, pFin_finGL]
end GlobalTheory.CompanionTheory.CTFin.Slice2

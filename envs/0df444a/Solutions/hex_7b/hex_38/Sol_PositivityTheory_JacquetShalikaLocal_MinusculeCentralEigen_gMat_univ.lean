-- Prove2me | solution 1 for PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.gMat_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:40.70774+00:00
-- url     : https://prove2.me/submissions/c0e451c7-7b44-4c8d-bf10-10b3372e5523

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
import Theorems.hex_28.hex_c1.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_unipC_univ
import Theorems.hex_d4.hex_72.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_lamS_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
theorem _root_.solution (c : Pairs (Finset.univ : Finset (Fin n)) → 𝓀[F]) :
    gMat (F := F) Finset.univ c = torusPow F n (fun _ => 1) := by
  rw [gMat, unipC_univ, one_mul, lamS_univ]
end PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen

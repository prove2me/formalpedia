-- Prove2me | solution 1 for GlobalTheory.OneMapRef.FinDatum.isFinOf_finR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:37:57.105522+00:00
-- url     : https://prove2.me/submissions/d9e70fcc-90f8-4056-9394-1f3061941d54

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignSecondStatement
import Definitions.hex_26.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointSmulIntegralOfFourierCoeffNeZero
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_20.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ConstantUniqueOfEqProduct
import Definitions.hex_b5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignExists
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_VacSign_isFinOf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.FinDatum
variable {D : D7}
namespace GlobalTheory.OneMapRef.FinDatum
theorem _root_.solution (S T : HSp D) {r : ℕ} (hr : T.rank = r) (y : Matrix (Fin S.rank) (Fin r) D.host.E) :
    GlobalTheory.AdTh.colsR hr (y.submatrix id (Fin.cast hr))ᵀ = y ∧
      GlobalTheory.AdTh.IsFinOf S T (y.submatrix id (Fin.cast hr))ᵀ (finR S hr y) := by
  subst hr
  exact ⟨rfl, (GlobalTheory.VacSign.isFinOf_iff _ _).2 rfl⟩
end GlobalTheory.OneMapRef.FinDatum

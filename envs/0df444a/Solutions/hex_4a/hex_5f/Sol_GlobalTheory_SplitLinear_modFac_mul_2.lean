-- Prove2me | solution 2 for GlobalTheory.SplitLinear.modFac_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:50.107127+00:00
-- url     : https://prove2.me/submissions/6f28e162-9f84-44d1-abec-ab5cebb134d4

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Theorems.hex_bf.hex_c4.Thm_GlobalTheory_SplitLinear_absFin_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d2.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitLinearModelNorm_absFin_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove
variable {D : D7} {S T : HSp D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.SplitLinear
theorem _root_.solution (x x' y y' : (AE D)ˣ) : modFac S T (x * x') (y * y') = modFac S T x y * modFac S T x' y' := by
  unfold modFac
  rw [absFin_mul, absFin_mul, Real.mul_rpow (absFin_pos D x).le (absFin_pos D x').le,
    Real.mul_rpow (absFin_pos D y).le (absFin_pos D y').le]
  ring
end GlobalTheory.SplitLinear

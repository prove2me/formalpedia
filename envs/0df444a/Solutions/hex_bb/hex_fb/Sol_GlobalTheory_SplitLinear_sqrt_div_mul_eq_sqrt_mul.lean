-- Prove2me | solution 1 for GlobalTheory.SplitLinear.sqrt_div_mul_eq_sqrt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:53:28.540177+00:00
-- url     : https://prove2.me/submissions/dc51678e-43ce-4e48-b8bf-a086585f66dd

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove GlobalTheory.VecInv
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {D : D7} {S T : HSp D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.SplitLinear
theorem _root_.solution {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℕ) :
    (Real.sqrt ((p ^ b * q⁻¹ ^ a)⁻¹))⁻¹ = p ^ ((b : ℝ) / 2) * q ^ (-(a : ℝ) / 2) := by
  rw [Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity), inv_pow,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_mul hp.le, ← Real.rpow_mul hq.le]
  congr 2 <;> ring
end GlobalTheory.SplitLinear

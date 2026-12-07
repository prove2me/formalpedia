-- Prove2me | solution 1 for GlobalTheory.SepPer.Long.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:57:10.673582+00:00
-- url     : https://prove2.me/submissions/df2ecaa8-fccd-4d07-ac19-e4eefadcd3ea

import Mathlib
import Definitions.hex_8d.hex_83.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OffQOfSizeRows
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows Matrix
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SepPer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SepPer
namespace Long
theorem _root_.solution {θ : InfFam D} {V : HSp D} {A : Fr V} {Λ : Lat V} {x : GA D V} {s s' : ℝ} (h : Long θ A Λ x s) (h0 : 0 ≤ s')
    (hs : s' ≤ s) : Long θ A Λ x s' := fun 𝔪 h1 w h2 h3 =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hs _) (Real.sqrt_nonneg _)).trans (h 𝔪 h1 w h2 h3)
end Long
end GlobalTheory.SepPer

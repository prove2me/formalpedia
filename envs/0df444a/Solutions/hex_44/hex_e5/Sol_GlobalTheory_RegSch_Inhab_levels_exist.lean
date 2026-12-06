-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.levels_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:56:32.566874+00:00
-- url     : https://prove2.me/submissions/0104201d-447d-47e9-8b0c-c16f3d959d3c

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_2a.hex_5f.Thm_GlobalTheory_RegSch_Inhab_exists_good
import Theorems.hex_c3.hex_42.Thm_GlobalTheory_RegSch_Inhab_exists_good_compat
import Theorems.hex_00.hex_87.Thm_GlobalTheory_RegSch_Inhab_good_iff_isLevel
import Theorems.hex_3d.hex_6b.Thm_GlobalTheory_RegSch_Lvl_exists_good
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
namespace GlobalTheory.RegSch.Inhab
theorem _root_.solution (D : D7) :
    (∀ V : HSp D, ∃ l : Lvl V, l.Good) ∧
    (∀ (T T' : HSp D) (t : ℕ) (d : HypDec T T' t) (l' : Lvl T'), l'.Good → ∃ l : Lvl T, l.Good ∧ Compat d l l') ∧
    ∀ (V : HSp D) (l : Lvl V), (l.Good ↔ GlobalTheory.EisCont.IsLevel V l.L l.c) ∧ l.K = GlobalTheory.EisCont.lev V l.L l.c :=
  ⟨exists_good, fun _ _ _ => exists_good_compat, fun _ l => ⟨good_iff_isLevel l, rfl⟩⟩
end GlobalTheory.RegSch.Inhab

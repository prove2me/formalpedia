-- Prove2me | solution 1 for CrystallineSemistableComparison.B.tors_i_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:16:15.993167+00:00
-- url     : https://prove2.me/submissions/f66649b4-d3a6-4d17-963e-4e56429ca35c

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
import Definitions.hex_70.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FKstep
import Definitions.hex_71.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {j : C' ⥤ C} {U : UF C}
namespace CrystallineSemistableComparison.B
theorem _root_.solution (L : Line j U) (S : C) (m : ℕ) :
    L.i.app S ≫ (torsGp L S m : L.Ξ.obj S ⟶ L.Ξ.obj S) = L.i.app S := by
  have h1 : L.i.app S ≫ L.γ.app S = L.i.app S := by
    have := congrArg (fun t => NatTrans.app t S) L.iγ
    simpa using this
  induction m with
  | zero => exact Category.comp_id _
  | succ m ih =>
    rw [torsGp, pow_succ, End.mul_def, ← Category.assoc, h1, ← torsGp, ih]
end CrystallineSemistableComparison.B

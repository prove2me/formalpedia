-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.cupEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:40:31.998528+00:00
-- url     : https://prove2.me/submissions/d3c808b0-2442-49cb-81da-349b723d9fc0

import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_66.hex_13.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_PCupEx
import Theorems.hex_f3.hex_96.Thm_LateralTheory_EtaleTrace_LRingPf_cupL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution :
    UpperTheory.Gal.KunnethLefschetz.CupEx := by
  intro hB l _ K M i j x y
  exact ⟨LateralTheory.EtaleTrace.LRingPf.cupL l M.spc (Nat.cast_add i j).symm hB x y,
    fun k => LateralTheory.EtaleTrace.LRingPf.cupL_apply l M.spc (Nat.cast_add i j).symm hB x y k⟩
end UpperTheory.Gal.KunnethLefschetz

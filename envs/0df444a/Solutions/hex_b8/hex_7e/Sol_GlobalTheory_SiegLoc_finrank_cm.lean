-- Prove2me | solution 1 for GlobalTheory.SiegLoc.finrank_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:08:44.491145+00:00
-- url     : https://prove2.me/submissions/e43384ce-13a3-452d-ac76-eac014405d41

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_c4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFanStatement
import Definitions.hex_5c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOddLevelCoverStatement
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralFanSiegelBaseChangeStatement
import Definitions.hex_c0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelLocalOfToroidalIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc
open GlobalTheory GlobalTheory.SiegLoc
namespace GlobalTheory.SiegLoc
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] :
    2 ≤ Module.finrank ℚ E ∧ 2 ∣ Module.finrank ℚ E := by
  have h := IsTotallyComplex.finrank (K := E)
  have hp : 0 < Module.finrank ℚ E := Module.finrank_pos
  exact ⟨by omega, ⟨_, h⟩⟩
end GlobalTheory.SiegLoc

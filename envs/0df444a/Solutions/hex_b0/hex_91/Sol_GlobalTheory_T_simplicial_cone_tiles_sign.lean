-- Prove2me | solution 1 for GlobalTheory.T.simplicial_cone_tiles_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:14:46.582129+00:00
-- url     : https://prove2.me/submissions/7e73ea97-bb27-43ae-aa3c-5e77f3679705

import Mathlib
import Definitions.hex_ac.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilesSign
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_7d.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilesSignStatement
import Theorems.hex_eb.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_main_69150701f62f
import Theorems.hex_77.hex_55.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_main_a953eca39ced


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (P : ConvexCone ℚ V) (l : V →ₗ[ℚ] ℚ) (s : Finset V), LinearIndepOn ℚ id (s : Set V) → (s : Set V) ⊆ P →
    Tile (P : Set V) (SignConst l) (coneOn s) := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.TileSign.main | exact GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.TileSign.main | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.TileSign.main <;> assumption)
end _root_.GlobalTheory.T

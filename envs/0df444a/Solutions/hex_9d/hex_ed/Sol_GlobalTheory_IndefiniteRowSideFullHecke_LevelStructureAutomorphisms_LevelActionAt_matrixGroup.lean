-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.LevelActionAt.matrixGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:06.317228+00:00
-- url     : https://prove2.me/submissions/db02aef4-dbb3-4473-b666-e9e084d69252

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LevelCarrying
import Theorems.hex_d4.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelStructureAutomorphisms_ActionLaws_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
namespace LevelActionAt
theorem _root_.solution {T : Core D} {j : ℕ} (h : LevelActionAt T j)
    (f : G0g D.nd →* LevelAut (T.Q.Dw j) T.Q.l) :
    ActionLaws (fun g => levelRel (T.Q.Xo j) T.Q.c (f g) : RelFam (T.Q.Xo j) T.Q.c (G0g D.nd)) ∧
      ∀ c' : Coeff T.Q.l, T.Q.c.F ≤ c'.F →
        ActionLaws (fun g => levelRel (T.Q.Xo j) c' (f g) : RelFam (T.Q.Xo j) c' (G0g D.nd)) :=
  ⟨ActionLaws.comap h.1 f, fun c' hc => ActionLaws.comap (h.2 c' hc) f⟩
end LevelActionAt
end GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms

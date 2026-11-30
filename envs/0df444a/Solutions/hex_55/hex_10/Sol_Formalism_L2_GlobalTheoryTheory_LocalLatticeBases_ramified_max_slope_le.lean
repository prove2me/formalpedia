-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_max_slope_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:41:57.955586+00:00
-- url     : https://prove2.me/submissions/e60c0083-3621-447c-8b76-8414d9680864

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Theorems.hex_04.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_max_slope_mono
import Theorems.hex_e0.hex_66.Thm_Formalism_HN_place_lattice_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hne : (D.fm u).ramL ≠ ⊥) :
    (D.fm u).ramLat.muMax ≤ ((D.fm u).lat 0).muMax := by
  have hg := (D.fm u).lat_good 0
  have hlat := (Formalism.HN.place_lattice_structure D.what₂.LL ((D.fm u).lat 0).V ((D.fm u).lat 0).ι ((D.fm u).lat 0).b
    ((D.fm u).lat 0).X hg.1 ((D.fm u).lat 0).L hg.2.1).1
  have hle : (D.fm u).ramL ≤ ((D.fm u).lat 0).L := inf_le_left
  have h := max_slope_mono _ _ _ hlat hle hne
  unfold Formalism.BasicNotions.HLat.muMax Formalism.HN.muMaxDef
  show 2 * Formalism.HN.muMax (Formalism.HermitianLatticesTheory.realize ((D.fm u).lat 0).b ((D.fm u).lat 0).X) (D.fm u).ramL - _ + _ ≤ _
  linarith
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

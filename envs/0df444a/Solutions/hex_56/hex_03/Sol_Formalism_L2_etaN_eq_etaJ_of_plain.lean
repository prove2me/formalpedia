-- Prove2me | solution 1 for Formalism.L2.etaN_eq_etaJ_of_plain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:46.2533+00:00
-- url     : https://prove2.me/submissions/7bb65201-444f-4bfd-b177-d2b55679669b

import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Definitions.hex_3e.hex_75.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverF
import Definitions.hex_a0.hex_12.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverFP
import Theorems.hex_03.hex_2d.Thm_Formalism_L2_etaN_eq_etaJ
import Theorems.hex_55.hex_46.Thm_Formalism_L2_genOutBad_of
import Theorems.hex_25.hex_5a.Thm_Formalism_L2_heckeStd_of_plain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M) (hP : HeckeStdPlain) (HT : HeckeTied D M)
    (hex : SplitEx D) {j : ℕ} {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) : etaN T j w = D.what₂.etaJ j w :=
  etaN_eq_etaJ T (heckeStd_of_plain T hP HT hex (genOutBad_of T)) HT hex h1 h2 hw
end Formalism.L2

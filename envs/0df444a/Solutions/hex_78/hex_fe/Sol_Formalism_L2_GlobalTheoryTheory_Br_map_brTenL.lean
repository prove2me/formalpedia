-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.map_brTenL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:47:57.694626+00:00
-- url     : https://prove2.me/submissions/3b03e595-67e2-48ea-9da9-18474ae9fb75

import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
import Definitions.hex_5d.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapBrTenL
import Theorems.hex_45.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_Br_map_brStdP
import Theorems.hex_74.hex_7a.Thm_Formalism_L2_Ker_blk_brOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (j : D.what₂.LL →+* ℂ) (F : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) D.what₂.LL) :
    map j (brTenL D u F) = Formalism.L2.Ker.brTen D u (map j F) := by
  unfold brTenL Formalism.L2.Ker.brTen
  rw [map_brStdP, Formalism.L2.Ker.blk_brOne]
end Formalism.L2.GlobalTheoryTheory.Br

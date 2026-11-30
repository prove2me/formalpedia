-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.norm_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:31.659294+00:00
-- url     : https://prove2.me/submissions/65e08def-03e1-410d-899f-3c12ac3dd02c

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Theorems.hex_a7.hex_58.Thm_GlobalTheory_MinkowskiExact_norm_root
import Theorems.hex_28.hex_cb.Thm_GlobalTheory_MinkowskiExact_card_roots
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {m : ℕ} (hm : m ≠ 0) (h : A ^ m = 1) :
    ‖A.trace‖ ≤ n := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr rfl fun z hz => norm_root A hm h hz]
  simp [card_roots]
end GlobalTheory.MinkowskiExact

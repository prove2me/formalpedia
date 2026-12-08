-- Prove2me | solution 3 for Formalism.MainNotions.G.ColumnFamilies.pathWordEquiv_fst_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:49:46.66327+00:00
-- url     : https://prove2.me/submissions/40eb2047-877f-4b6e-a830-2df9411436c3

import Definitions.hex_9f.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_PeBnOfLt
import Definitions.hex_de.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExtendByZeroRestrictOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
theorem solution (hT : RestPathTo) (hF : RestPathFrom) (hS : RestStd) {n N : ℕ} {LL : Letters (Fin N)}
    {B : Fin N → ℕ} (x : WIdx n N LL B) : (e17 hT hF hS n N LL B x).1 = (ext x.1.1.mu, x.1.2) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ext; first | rfl | omega | ring | norm_num | simp_all | grind)

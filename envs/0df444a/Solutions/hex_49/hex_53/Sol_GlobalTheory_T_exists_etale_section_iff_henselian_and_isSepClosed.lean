-- Prove2me | solution 1 for GlobalTheory.T.exists_etale_section_iff_henselian_and_isSepClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:46.943599+00:00
-- url     : https://prove2.me/submissions/f491e7cf-45db-4da0-a2f8-fb959ffd1901

import Mathlib
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff
import Mathlib
import Definitions.hex_83.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIffStatement
import Theorems.hex_e8.hex_49.Thm_GlobalTheory_StrictHensel_strictlyHenselian_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R], (∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime], q.comap (algebraMap R A) = maximalIdeal R → ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q) ↔ (HenselianLocalRing R ∧ IsSepClosed (ResidueField R)) := by
  first | exact @GlobalTheory.StrictHensel.strictlyHenselian_iff | exact GlobalTheory.StrictHensel.strictlyHenselian_iff | (intros; apply GlobalTheory.StrictHensel.strictlyHenselian_iff <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.dz_real_smul_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:24:17.712206+00:00
-- url     : https://prove2.me/submissions/3bb4e266-06c2-4c6e-b6ad-74e9f9afe987

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (f : Pt E g → ℂ) (P v : Pt E g) (r : ℝ) :
    d10 f P (r • v) = r • d10 f P v := by
  simp only [d10, smul_comm Complex.I r v, map_smul, smul_eq_mul, Complex.real_smul]; ring
end GlobalTheory.TorsionForm.Pullback

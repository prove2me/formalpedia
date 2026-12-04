-- Prove2me | solution 2 for GlobalTheory.FinTF.f_out_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:57:19.374142+00:00
-- url     : https://prove2.me/submissions/549c3186-def8-47d0-9739-a26cd06b8199

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.FinTF
theorem _root_.solution {K : Subgroup G} (f : G → ℂ) (hfr : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : G) :
    f (QuotientGroup.mk g : G ⧸ K).out = f g := by
  obtain ⟨k, he⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [he, hfr _ _ k.2]
end GlobalTheory.FinTF

-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.br_proj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:18:38.575278+00:00
-- url     : https://prove2.me/submissions/5a62d257-393d-4f82-91e5-83866ab7a9ee

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Theorems.hex_b5.hex_42.Thm_Formalism_MainNotions_PlaneGram_br_fock_comm
import Theorems.hex_92.hex_f8.Thm_Formalism_MainNotions_PlaneGram_br_fock_sub_left
import Theorems.hex_f1.hex_72.Thm_Formalism_MainNotions_PlaneGram_br_Aset_eq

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {K : Type} [Field K]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution {L : Type} [DecidableEq L] {r : ℕ} [NeZero r] (sg : L → Bool) (S : Finset L) (d : L → ℕ)
    (th : ℤ) (π : MvPolynomial (L × Fin r) K →ₗ[K] MvPolynomial (L × Fin r) K) :
    IsFockProj (K := K) d (Aset sg S th) π ↔
      Formalism.MainNotions.PlaneGramData.IsFockProj d (Formalism.MainNotions.PlaneGramData.AK (K := K) (r := r) (⟨sg⟩ : Letters L) (↑S : Set L) d th) π := by
  rw [br_Aset_eq]
  constructor
  · intro h
    refine ⟨fun F hF => ⟨(h F hF).1, (h F hF).1, (h F hF).2.1⟩, fun F hF hU => (h F hF).2.2.1 hU.2, ?_⟩
    intro F hF G hG
    have h1 : Formalism.MainNotions.G.fock (G - π G) (π F) = 0 := (h G hG).2.2.2 (π F) (h F hF).1 (h F hF).2.1
    have h2 : Formalism.MainNotions.G.fock (F - π F) (π G) = 0 := (h F hF).2.2.2 (π G) (h G hG).1 (h G hG).2.1
    rw [br_fock_sub_left, sub_eq_zero] at h1 h2
    rw [br_fock_comm (π F) G, h1, br_fock_comm (π G) (π F), h2]
  · intro h F hF
    refine ⟨(h.1 F hF).1, (h.1 F hF).2.2, fun hU => h.2.1 F hF ⟨hF, hU⟩, fun G hG hGU => ?_⟩
    show Formalism.MainNotions.G.fock (F - π F) G = 0
    rw [br_fock_sub_left, h.2.2 F hF G hG, h.2.1 G hG ⟨hG, hGU⟩, sub_self]
end Formalism.MainNotions.PlaneGram

-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RawChart.typ_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:07:05.15569+00:00
-- url     : https://prove2.me/submissions/3493d852-2680-4511-9cd4-a097686e401c

import Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
import Definitions.hex_7f.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllOps
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e5.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_tyS_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RawChart
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] (X : RawChart C d I κ)
namespace Formalism.L2.FormalSeriesBounds.RawChart
theorem _root_.solution (V : VF C) (g : Fin 2) {L : ℕ → I g ⊕ JJ I g → C} (hL : L ∈ X.AllSet V g)
    (h0 : ∀ n k, (¬ ∃ s, V.l ^ s = n) → L n k = 0) :
    (fun s k => L (V.l ^ s) k) ∈ X.TySet V g := by
  obtain ⟨γ, lam, hγ, hlam, h1, h2⟩ := hL
  have key : ∀ k, tyS V.l (fun s => L (V.l ^ s) k) = PowerSeries.mk (fun n => L n k) := by
    intro k
    apply tyS_eq V.l_prime.two_le
    · intro s; rw [PowerSeries.coeff_mk]
    · intro m hm
      rw [PowerSeries.coeff_mk]
      exact h0 m k (fun ⟨s, hs⟩ => hm s hs)
  refine ⟨γ, lam, hγ, hlam, ?_, ?_⟩
  · intro i; simp only [key]; exact h1 i
  · intro q; simp only [key]; exact h2 q
end Formalism.L2.FormalSeriesBounds.RawChart

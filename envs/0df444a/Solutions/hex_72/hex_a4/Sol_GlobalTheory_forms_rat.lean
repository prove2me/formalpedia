-- Prove2me | solution 1 for GlobalTheory.forms_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:14:58.963179+00:00
-- url     : https://prove2.me/submissions/7b51e0e6-bb37-4702-962d-730b6277ce28

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Theorems.hex_a3.hex_48.Thm_GlobalTheory_FormsDescent_hasRatBasis_of_act
import Theorems.hex_a9.hex_1e.Thm_GlobalTheory_FormsDescent_repr_mem_of_isRat
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K), ((∀ c (γ : S.Gam c) i j, S.bV.repr (S.ρ c γ (S.bV j)) i ∈ cmMax K) → S.HasRatBasis) ∧ ∀ T : Module.End K S.Forms, S.HasRatBasis → (∀ f : S.Forms, S.IsRat (f : S.Cl → S.V) → S.IsRat ((T f : S.Forms) : S.Cl → S.V)) → ∀ a b, LinearMap.toMatrix S.basis S.basis T a b ∈ cmMax K := by
  intro K _ _ _ S
  refine ⟨FormsDescent.hasRatBasis_of_act S, fun T h hT a b => ?_⟩
  rw [LinearMap.toMatrix_apply]
  refine FormsDescent.repr_mem_of_isRat S h _ (hT _ ?_) a
  have : S.basis = h.choose := by
    unfold CSD.basis
    exact dif_pos h
  rw [this]
  exact h.choose_spec b
end GlobalTheory

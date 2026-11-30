-- Prove2me | solution 1 for GlobalTheory.LoopC.FrCount.cntCl_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:29:48.577408+00:00
-- url     : https://prove2.me/submissions/0a5b2217-9b48-44f6-bb49-f92e9c32c807

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLeStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsExactGramFrameInTermClassStatement
import Definitions.hex_17.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLatticeStatement
import Definitions.hex_d0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBound
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_74.hex_f4.Thm_GlobalTheory_LoopC_FrEqv_cntCl_eq_encard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrCount
open GlobalTheory.LoopC.FrEqv
namespace GlobalTheory.LoopC.FrCount
theorem _root_.solution {α β : Type} {R : α → α → Prop} {R' : β → β → Prop} (hR : Equivalence R)
    (hR' : Equivalence R') (X : Set α) (Y : Set β) (φ : α → β)
    (h1 : ∀ a ∈ X, ∃ c, R a c ∧ φ c ∈ Y) (h2 : ∀ c c', R' (φ c) (φ c') → R c c') :
    cntCl X R ≤ cntCl Y R' := by
  rw [cntCl_eq_encard hR, cntCl_eq_encard hR']
  refine le_trans (Set.encard_le_encard ?_)
    (Set.encard_image_le (fun C : Set β => {d | ∃ c, φ c ∈ C ∧ R c d}) _)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨c, hc, hY⟩ := h1 a ha
  refine ⟨_, ⟨φ c, hY, rfl⟩, ?_⟩
  ext d
  constructor
  · rintro ⟨c', h3, h4⟩
    exact hR.trans hc (hR.trans (h2 c c' h3) h4)
  · intro hd
    exact ⟨c, hR'.refl _, hR.trans (hR.symm hc) hd⟩
end GlobalTheory.LoopC.FrCount

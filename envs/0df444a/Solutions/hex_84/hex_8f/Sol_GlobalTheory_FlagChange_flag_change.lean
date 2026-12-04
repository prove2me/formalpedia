-- Prove2me | solution 1 for GlobalTheory.FlagChange.flag_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:41:20.037902+00:00
-- url     : https://prove2.me/submissions/f9e305f2-d48e-48ae-9902-62994f547b95

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Theorems.hex_14.hex_bb.Thm_GlobalTheory_FlagChange_exists_chg
import Theorems.hex_51.hex_0b.Thm_GlobalTheory_FlagChange_exists_unip
import Theorems.hex_20.hex_7e.Thm_GlobalTheory_FlagChange_tri_of_unip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlagChange
namespace GlobalTheory.FlagChange
theorem _root_.solution : ∀ (D : D7) {T : D.host.E} (F : LFlag (VS D) D.R.rS T), T ≠ 0 →
    (∀ A : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E, Uni A →
      ∃ F₁ : LFlag (VS D) D.R.rS T, Chg (frame F) A (frame F₁)) ∧
    (∀ F₁ : LFlag (VS D) D.R.rS T, Tri D.host.E (frame F) (frame F₁) ↔
      ∃ n ∈ Formalism.L2.SG.NGData.NRat F, ∀ a, frame F₁ a = n (frame F a)) := by
  intro D T F hT
  refine ⟨fun A hA => ?_, fun F₁ => ⟨?_, ?_⟩⟩
  · obtain ⟨G, hG⟩ := exists_chg F.fl hT hA
    exact ⟨⟨G, G.z⟩, hG⟩
  · rintro ⟨A, hA, hc⟩
    obtain ⟨n, hi, hf, hp, hn⟩ := exists_unip F.fl F₁.fl hT hA hc
    exact ⟨n, ⟨hi, hf, hp⟩, hn⟩
  · rintro ⟨n, ⟨-, hf, hp⟩, hn⟩
    exact tri_of_unip F.fl F₁.fl n hf hp hn
end GlobalTheory.FlagChange

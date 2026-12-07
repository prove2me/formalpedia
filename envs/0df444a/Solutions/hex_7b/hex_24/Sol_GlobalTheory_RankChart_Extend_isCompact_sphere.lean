-- Prove2me | solution 1 for GlobalTheory.RankChart.Extend.isCompact_sphere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:12.424953+00:00
-- url     : https://prove2.me/submissions/2c582a3f-32ee-49eb-8c69-79b7017b4066

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_b0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecomposition
import Definitions.hex_72.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRank
import Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentation
import Theorems.hex_24.hex_f9.Thm_GlobalTheory_RankChart_Extend_isOpen_valuation_lt
import Theorems.hex_26.hex_89.Thm_GlobalTheory_IdeleCovolume_isCompact_box
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_3f.hex_3f.Thm_GlobalTheory_LocMod_Inhab_isCompact_box
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
open GlobalTheory GlobalTheory.RankChart GlobalTheory.RankChart.Extend
open ValuativeRel GlobalTheory.LocMod.Inhab
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {R T D : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
namespace GlobalTheory.RankChart.Extend
theorem _root_.solution (b : kˣ) :
    IsCompact ((box T R b : Set (Matrix T R k)) ∩ {C | ∀ t i, valuation k (C t i) < valuation k (b : k)}ᶜ) := by
  refine (isCompact_box b).inter_right (IsOpen.isClosed_compl ?_)
  have : {C : Matrix T R k | ∀ t i, valuation k (C t i) < valuation k (b : k)} =
      Set.pi Set.univ fun _ : T => Set.pi Set.univ fun _ : R => {x : k | valuation k x < valuation k (b : k)} := by
    ext C
    exact ⟨fun h r _ q _ => h r q, fun h r q => h r trivial q trivial⟩
  rw [this]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ => isOpen_valuation_lt b
end GlobalTheory.RankChart.Extend

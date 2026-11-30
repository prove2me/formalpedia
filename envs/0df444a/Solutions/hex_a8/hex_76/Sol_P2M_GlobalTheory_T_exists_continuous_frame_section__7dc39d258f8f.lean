-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_continuous_frame_section__7dc39d258f8f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:43:03.24119+00:00
-- url     : https://prove2.me/submissions/264c9738-cd88-484f-b3a3-b6146ba66f9c

import Mathlib
import Definitions.hex_da.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSection
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSectionStatement
import Theorems.hex_91.hex_05.Thm_GlobalTheory_FrameSection_exists_continuous_frame_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r), D.IsBaseFrame Bs ν' m₀ → ∃ γ : (Fin (r + 1) → ℂ) → B.Mat k r, ContinuousOn γ {c | (∀ a, c a ≠ 0) ∧ Tz k r Bs.z * Tz k r Bs.z' < Complex.normSq (c (Fin.last r))} ∧ ∀ c : Fin (r + 1) → ℂ, (∀ a, c a ≠ 0) → Tz k r Bs.z * Tz k r Bs.z' < Complex.normSq (c (Fin.last r)) → γ c ∈ B.GV k r ∧ Zhat k r Bs.z Bs.z' (γ c) = D.ptMatN (TBB.bigPt r c) (r + 1) ∧ D.IsDFrame Bs ν' m₀ (γ c) := by
  first | exact @GlobalTheory.FrameSection.exists_continuous_frame_section | exact GlobalTheory.FrameSection.exists_continuous_frame_section | (intros; apply GlobalTheory.FrameSection.exists_continuous_frame_section <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.KummerMove.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:35:00.191999+00:00
-- url     : https://prove2.me/submissions/3797b159-96d2-41a5-ab94-443378de0007

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
import Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
import Theorems.hex_4b.hex_a9.Thm_GlobalTheory_KummerMove_tilt_step
import Theorems.hex_32.hex_44.Thm_GlobalTheory_KummerMove_exists_move
import Theorems.hex_38.hex_fa.Thm_GlobalTheory_BKReal_PiSys_gal_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KummerMove
namespace GlobalTheory.KummerMove
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e), l ≠ 2 →
    ∃ (g : Gl l) (ε : OCb l) (c : ℕ), IsEps ε ∧ c ≠ 0 ∧ sQ l g ∈ GK (ϖ.field a) ∧
      ∀ k : ℕ, ϖ.kummer (sQ l (g ^ k)) = ε ^ (c * k) := by
  intro l _ a e _ _ ϖ _
  obtain ⟨g, hgK, hroot, hmove⟩ := exists_move a ϖ
  obtain ⟨ε, c, hε, hc, hk⟩ := tilt_step ϖ g (ϖ.gal_pi a ⟨g, hgK⟩) hroot hmove
  refine ⟨⟨g, GK_le (K := Formalism.MainNotions.ElementDenominator.qlExt l) (K' := ϖ.field a) bot_le hgK⟩, ε, c, hε, hc, hgK, fun k => ?_⟩
  rw [map_pow]
  exact hk k
end GlobalTheory.KummerMove

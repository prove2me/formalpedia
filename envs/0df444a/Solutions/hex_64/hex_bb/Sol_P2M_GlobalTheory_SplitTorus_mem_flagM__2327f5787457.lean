-- Prove2me | solution 1 for P2M_GlobalTheory_SplitTorus_mem_flagM__2327f5787457
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:35.439462+00:00
-- url     : https://prove2.me/submissions/0fe4b0bb-f35e-41f3-877f-4bbbdc17e119

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_01.hex_f7.Thm_GlobalTheory_SplitTorus_one_le_of_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (hW : IsIsoFlag ε j W) (h : 0 < a)
    {e : Fin n → ℂ} (he : e ∈ W ⟨1, Nat.succ_lt_succ h⟩) (g : Formalism.REAL.UJ ε)
    (hk : ∀ y, bJ ε e y = 0 → (∃ s : ℂ, uMat g *ᵥ y = y + s • e) ∧ ∃ s : ℂ, (uMat g)ᴴ *ᵥ y = y + s • e) :
    g ∈ flagM ε W := by
  intro i y hy
  have hel : e ∈ W (Fin.last a) := hW.2.1 (Fin.le_last _) he
  have hb : bJ ε e y = 0 := hW.2.2.2 e hel y (hW.2.1 (Fin.le_last i) hy)
  by_cases hi : i = 0
  · subst hi
    rw [hW.1, Submodule.mem_bot] at hy
    subst hy
    simp
  · have hei : e ∈ W i := hW.2.1 (show (⟨1, Nat.succ_lt_succ h⟩ : Fin (a + 1)) ≤ i from
      Fin.le_def.2 (one_le_of_ne i hi)) he
    obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := hk y hb
    exact ⟨hs ▸ add_mem hy (Submodule.smul_mem _ s hei), hs' ▸ add_mem hy (Submodule.smul_mem _ s' hei)⟩

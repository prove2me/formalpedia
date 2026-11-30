-- Prove2me | solution 1 for GlobalTheory.FlagMeas.flag_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:57:26.826634+00:00
-- url     : https://prove2.me/submissions/0d7a12e1-2ad2-4ddb-a3b1-9db67df3c1cf

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (x : I.GA) {a : ℕ} {S S' : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)}
    {τ τ' : Fin a → ℝ} (h : HasFlag I x S τ) (h' : HasFlag I x S' τ') : S = S' := by
  have sub : ∀ {T T' : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)} {σ σ' : Fin a → ℝ},
      HasFlag I x T σ → HasFlag I x T' σ' → Set.range T ⊆ Set.range T' := by
    intro T T' σ σ' hT hT'
    obtain ⟨t0, -, -, -, hσ, -⟩ := hT
    obtain ⟨t0', -, -, -, -, hall'⟩ := hT'
    rintro _ ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact ⟨0, by rw [t0, t0']⟩
    | succ j =>
      rw [(hσ j).2.2.1]
      exact hall' _ (hσ j).2.1
  obtain ⟨-, hm, -⟩ := (id h : HasFlag I x S τ)
  obtain ⟨-, hm', -⟩ := (id h' : HasFlag I x S' τ')
  exact (StrictMono.range_inj hm hm').1 (Set.Subset.antisymm (sub h h') (sub h' h))
end GlobalTheory.FlagMeas

-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.kSpan_fin_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:44:38.148798+00:00
-- url     : https://prove2.me/submissions/5a173c83-f6a1-4f70-bb49-a7e0867c9e3d

import Definitions.hex_cc.hex_bd.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SecondDerivativeHolds
import Definitions.hex_12.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_KSpanFinB
import Theorems.hex_8f.hex_09.Thm_CompanionTheory_D_gk_HC_exists_sub_B
import Theorems.hex_98.hex_69.Thm_Formalism_REAL_compact_span_le_stable
import Theorems.hex_60.hex_68.Thm_Formalism_REAL_compact_span_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hK : KFSm) (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ)
    (hirr : Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ) {v : smD ε σ} (hv : v ∈ KF ε σ) :
    FiniteDimensional ℂ (Formalism.REAL.kSpan ε (smE ε σ) v) ∧
      IsKStableSub ε (smE ε σ) (Formalism.REAL.kSpan ε (smE ε σ) v) := by
  obtain ⟨S, hSf, hvS, -, hSst, -⟩ := exists_sub_B hK hσ hirr hv
  exact ⟨Submodule.finiteDimensional_of_le (Formalism.REAL.compact_span_le_stable hvS hSst), Formalism.REAL.compact_span_stable v⟩
end CompanionTheory.D.gk.HC

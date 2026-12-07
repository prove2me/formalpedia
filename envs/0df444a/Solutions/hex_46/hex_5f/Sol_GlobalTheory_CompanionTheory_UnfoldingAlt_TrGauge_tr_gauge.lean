-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge.tr_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:11.679212+00:00
-- url     : https://prove2.me/submissions/3ee8afc4-0ad4-4331-b110-335e83b355bf

import Mathlib
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_d4.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecay
import Theorems.hex_c3.hex_1f.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrGauge_tr_dg_mul
import Theorems.hex_ab.hex_f5.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrGauge_c_ti_mem
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge
theorem _root_.solution : ∀ W : G3 → ℂ, (∀ (a : (𝔸[ℚ])ˣ) g, W (dg a a a * g) = W g) → (∃ Ω : Set (FiniteAdeleRing (𝓞 ℚ) ℚ), IsCompact Ω ∧ ∃ T : ℕ, ∀ N : ℕ, ∃ C : ℝ, ∀ a b : (𝔸[ℚ])ˣ,
    ∀ k ∈ (maxCompact : Subgroup G3), ∀ w : InfinitePlace ℚ,
      ‖W (dg (a * b) b 1 * k)‖ ≤ C / ((IdeleGroup.ideleModule ℚ a : ℝ) * IdeleGroup.ideleModule ℚ b) ^ T /
        ((1 + ‖(a : 𝔸[ℚ]).1 w‖) * (1 + ‖(b : 𝔸[ℚ]).1 w‖)) ^ N ∧
      (W (dg (a * b) b 1 * k) ≠ 0 → (a : 𝔸[ℚ]).2 ∈ Ω ∧ (b : 𝔸[ℚ]).2 ∈ Ω)) → (∃ Ω : Set (FiniteAdeleRing (𝓞 ℚ) ℚ), IsCompact Ω ∧ ∃ T : ℕ, ∀ N : ℕ, ∃ C : ℝ, ∀ a b : (𝔸[ℚ])ˣ,
    ∀ k ∈ (maxCompact : Subgroup G3), ∀ w : InfinitePlace ℚ,
      ‖(tr W) (dg (a * b) b 1 * k)‖ ≤ C / ((IdeleGroup.ideleModule ℚ a : ℝ) * IdeleGroup.ideleModule ℚ b) ^ T /
        ((1 + ‖(a : 𝔸[ℚ]).1 w‖) * (1 + ‖(b : 𝔸[ℚ]).1 w‖)) ^ N ∧
      ((tr W) (dg (a * b) b 1 * k) ≠ 0 → (a : 𝔸[ℚ]).2 ∈ Ω ∧ (b : 𝔸[ℚ]).2 ∈ Ω)) := by
  rintro W hW ⟨Ω, hΩ, T, h⟩
  refine ⟨Ω, hΩ, T, fun N => ?_⟩
  obtain ⟨C, hC⟩ := h N
  refine ⟨C, fun a b k hk w => ?_⟩
  obtain ⟨h1, h2⟩ := hC b a _ (c_ti_mem hk) w
  rw [tr_dg_mul W hW a b k]
  refine ⟨?_, fun hne => (h2 hne).symm⟩
  rw [mul_comm (IdeleGroup.ideleModule ℚ a : ℝ), mul_comm (1 + ‖(a : 𝔸[ℚ]).1 w‖)]
  exact h1
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge

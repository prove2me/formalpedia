-- Prove2me | solution 1 for GlobalTheory.T.tendsto_finsum_div_rho_pow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:11:17.48189+00:00
-- url     : https://prove2.me/submissions/53f8b7c6-de1b-41fa-b1f5-58ccbd25f720

import Mathlib
import Definitions.hex_a6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoBadWindowDivRho
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoBadWindowDivRhoStatement
import Theorems.hex_c1.hex_da.Thm_GlobalTheory_UnitLemma_Desc_tendsto_badWindow_div_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc Polynomial Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : UQ) (B : InvAlg K) (ι : Type) [Fintype ι] (e π : ι → B.A) (S : Finset ι) (a : K.O), B.P.Separable → K.Small a → IsFrame B e π S → ∀ (I I' : Finset ι), (∀ i ∈ S, i ∈ I ∨ i ∈ I') → ∀ (N L : ℕ) (D : ℚ) (f : ℕ → Submodule K.O B.A → ℚ), (∀ M ∈ B.Lin, ∃ p, Pos B a e N M p) → (∀ k M, |f k M| ≤ D) → (∀ k, L ≤ k → ∀ M ∈ B.Lin, ∀ p, Pos B a e N M p → f k M ≠ 0 → Win I I' L k p ∧ ¬ Mid S L k p) → Tendsto (fun k : ℕ => ((∑ᶠ M ∈ B.Lin, f k M : ℚ) : ℝ) / (B.rho (algebraMap K.O B.A a ^ k) : ℝ)) atTop (𝓝 0) := by
  first | exact @GlobalTheory.UnitLemma.Desc.tendsto_badWindow_div_rho | exact GlobalTheory.UnitLemma.Desc.tendsto_badWindow_div_rho | (intros; apply GlobalTheory.UnitLemma.Desc.tendsto_badWindow_div_rho <;> assumption)
end _root_.GlobalTheory.T

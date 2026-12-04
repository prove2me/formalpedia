-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GGPS.rho_le_of_ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:48.279093+00:00
-- url     : https://prove2.me/submissions/0434f947-6efd-48e6-9729-f9843c55bacd

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GGPS
open MeasureTheory Set Filter Topology Function IsDedekindDomain
open AutomorphicForm CuspidalSpectrum
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.GGPS
theorem _root_.solution {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hprod : ∏ i, ρ i = 1) {R : ℝ}
    (hR1 : 1 ≤ R) (hR : ∀ i j : Fin n, ρ i / ρ j ≤ R) (i : Fin n) : ρ i ≤ R ∧ (ρ i)⁻¹ ≤ R := by
  have hn : n ≠ 0 := (Fin.pos i).ne'
  have hR0 : 0 ≤ R := by linarith
  have hprodR : ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) → (∀ j, f j ≤ R) → ∏ j, f j ≤ R ^ n := by
    intro f hf0 hfR
    calc ∏ j, f j ≤ ∏ _j : Fin n, R := Finset.prod_le_prod (fun j _ => hf0 j) fun j _ => hfR j
      _ = R ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  constructor
  · have e1 : ρ i ^ n = ∏ j, (ρ i / ρ j) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod,
        div_one]
    have h1 : ρ i ^ n ≤ R ^ n := by
      rw [e1]
      exact hprodR _ (fun j => (div_pos (hρ i) (hρ j)).le) fun j => hR i j
    exact le_of_pow_le_pow_left₀ hn hR0 h1
  · have e1 : (ρ i)⁻¹ ^ n = ∏ j, (ρ j / ρ i) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod,
        one_div, inv_pow]
    have h1 : (ρ i)⁻¹ ^ n ≤ R ^ n := by
      rw [e1]
      exact hprodR _ (fun j => (div_pos (hρ j) (hρ i)).le) fun j => hR j i
    exact le_of_pow_le_pow_left₀ hn hR0 h1
end GlobalTheory.CompanionTheory.GGPS

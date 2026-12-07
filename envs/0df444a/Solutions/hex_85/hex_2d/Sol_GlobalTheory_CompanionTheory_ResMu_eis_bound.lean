-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ResMu.eis_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:37.44266+00:00
-- url     : https://prove2.me/submissions/28e97f54-713a-4823-8267-8519db072e45

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_41.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ResMu
open Set GlobalTheory.Eis
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.ResMu
theorem _root_.solution (hS : SphBound) (hp : 1 ≤ p) {H : G D p → ℝ≥0} (hH : IsHt H) {C : Set (G D p)} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Ioc ((p : ℝ) / 2) (p / 2 + 1), ∀ h ∈ C, ∀ (s : G D p → ℂ) (δ : ℝ),
      (∀ g, ‖s g‖ ≤ δ * (H g : ℝ) ^ (σ + p / 2)) →
      CosetConv (P D p) (GF D p) s h ∧ (σ - p / 2) * ‖eisS s h‖ ≤ δ * B := by
  obtain ⟨B, hB⟩ := hS D p hp H hH C hC
  refine ⟨max B 0, le_max_right _ _, fun σ hσ h hh s δ hs => ?_⟩
  obtain ⟨hsum, hle⟩ := hB σ hσ h hh
  have hσ0 : 0 < σ - p / 2 := by linarith [hσ.1]
  have hδ : 0 ≤ δ := by
    have h1 := (norm_nonneg _).trans (hs 1)
    have h2 : 0 < (H 1 : ℝ) ^ (σ + p / 2) := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hH.2.1 1)) _
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h1) h2
  have hbd : ∀ q : GlobalTheory.Eis.Cosets (P D p) (GF D p), ‖GlobalTheory.Eis.term (P D p) (GF D p) s h q‖ ≤ δ * (H (↑(Quotient.out q) * h) : ℝ) ^ (σ + p / 2) := fun q => hs _
  have hconv : CosetConv (P D p) (GF D p) s h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hsum.mul_left δ)
  refine ⟨hconv, ?_⟩
  have h1 : ‖eisS s h‖ ≤ δ * ∑' q : GlobalTheory.Eis.Cosets (P D p) (GF D p), (H (↑(Quotient.out q) * h) : ℝ) ^ (σ + p / 2) := by
    unfold eisS GlobalTheory.Eis.cosetSum
    refine (norm_tsum_le_tsum_norm hconv).trans ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hbd hconv (hsum.mul_left δ)
  calc (σ - p / 2) * ‖eisS s h‖ ≤ (σ - p / 2) * (δ * ∑' q : GlobalTheory.Eis.Cosets (P D p) (GF D p), (H (↑(Quotient.out q) * h) : ℝ) ^ (σ + p / 2)) := mul_le_mul_of_nonneg_left h1 hσ0.le
    _ = δ * ((σ - p / 2) * ∑' q : GlobalTheory.Eis.Cosets (P D p) (GF D p), (H (↑(Quotient.out q) * h) : ℝ) ^ (σ + p / 2)) := by ring
    _ ≤ δ * max B 0 := mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) hδ
end GlobalTheory.CompanionTheory.ResMu

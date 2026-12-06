-- Prove2me | solution 1 for GlobalTheory.Mem.LiftGrow.growth_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:59.971375+00:00
-- url     : https://prove2.me/submissions/a02a5840-d40e-45f1-b972-0e09a60a5c8d

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicHeightGrowthOfCosetGrowthUnitaryPair
import Theorems.hex_25.hex_e1.Thm_GlobalTheory_Mem_LiftGrow_reduction_unif
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_54.hex_37.Thm_GlobalTheory_SmoothForms_normInf_nonneg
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftGrow
namespace GlobalTheory.Mem.LiftGrow
theorem _root_.solution : ∀ (D : D7) (θ : InfF D), IsInfFam θ → ∀ (V W : HSp D) (N : ℕ), ∃ N' : ℕ, ∀ K : GA D V → GA D W → ℂ, (∀ γ ∈ GQ V, ∀ δ ∈ GQ W, ∀ g h, K (γ * g) (δ * h) = K g h) → (∃ (U : Subgroup (GA D V)) (U' : Subgroup (GA D W)), IsOpen (U : Set (GA D V)) ∧ IsOpen (U' : Set (GA D W)) ∧ ∀ k ∈ U, k ∈ GfC V → ∀ k' ∈ U', k' ∈ GfC W → ∀ g h, K (g * k) (h * k') = K g h) → (∀ x y, ∃ C : ℝ, ∀ a ∈ GinfC V, ∀ b ∈ GinfC W, ‖K (x * a) (y * b)‖ ≤ C * ((1 + normInf θ V a) * (1 + normInf θ W b)) ^ N) → ∃ C : ℝ, ∀ g h, ‖K g h‖ ≤ C * ((height θ V g : ℝ) * (height θ W h : ℝ)) ^ N' := by
  intro D θ hθ V W N
  obtain ⟨M, hM⟩ := reduction_unif hθ V
  obtain ⟨M', hM'⟩ := reduction_unif hθ W
  refine ⟨(M + M') * N, ?_⟩
  rintro K hL ⟨U, U', hU, hU', hR⟩ hG
  obtain ⟨S, A, hA, hS⟩ := hM U hU
  obtain ⟨S', A', hA', hS'⟩ := hM' U' hU'
  choose C hC using hG
  refine ⟨(∑ p ∈ S ×ˢ S', |C p.1 p.2|) * (A * A') ^ N, fun g h => ?_⟩
  obtain ⟨γ, hγ, x, hx, a, ha, k, hk, hk2, e, hb⟩ := hS g
  obtain ⟨δ, hδ, y, hy, b, hb', k', hk', hk2', e', hb2⟩ := hS' h
  have g1 : (1 : ℝ) ≤ (height θ V g : ℝ) := by exact_mod_cast GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.one_le_height θ V g
  have h1 : (1 : ℝ) ≤ (height θ W h : ℝ) := by exact_mod_cast GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.one_le_height θ W h
  have na : 0 ≤ 1 + normInf θ V a := add_nonneg zero_le_one (GlobalTheory.SmoothForms.normInf_nonneg a)
  have nb : 0 ≤ 1 + normInf θ W b := add_nonneg zero_le_one (GlobalTheory.SmoothForms.normInf_nonneg b)
  have key : (1 + normInf θ V a) * (1 + normInf θ W b) ≤
      A * A' * ((height θ V g : ℝ) * (height θ W h : ℝ)) ^ (M + M') := by
    have p1 : (height θ V g : ℝ) ^ M ≤ (height θ V g : ℝ) ^ (M + M') := pow_le_pow_right₀ g1 (Nat.le_add_right _ _)
    have p2 : (height θ W h : ℝ) ^ M' ≤ (height θ W h : ℝ) ^ (M + M') := pow_le_pow_right₀ h1 (Nat.le_add_left _ _)
    have q1 := hb.trans (mul_le_mul_of_nonneg_left p1 hA)
    have q2 := hb2.trans (mul_le_mul_of_nonneg_left p2 hA')
    refine (mul_le_mul q1 q2 nb (na.trans q1)).trans_eq ?_
    rw [mul_pow]; ring
  rw [← hL γ hγ δ hδ g h, e, e', hR k hk hk2 k' hk' hk2', pow_mul, mul_assoc, ← mul_pow]
  refine (hC x y a ha b hb').trans (mul_le_mul ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p : GA D V × GA D W => |C p.1 p.2|) (fun _ _ => abs_nonneg _)
      (Finset.mk_mem_product hx hy)))
    (pow_le_pow_left₀ (mul_nonneg na nb) key N) (pow_nonneg (mul_nonneg na nb) N)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))
end GlobalTheory.Mem.LiftGrow

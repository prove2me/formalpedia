-- Prove2me | solution 1 for GlobalTheory.OTY.LeviLarge.curv_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:11.414736+00:00
-- url     : https://prove2.me/submissions/36a37139-b4e0-4c12-97b8-8f55ba3c3e6c

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtWeightAddNsmulLargeOnCompact
import Theorems.hex_c1.hex_3a.Thm_GlobalTheory_OTY_LeviLarge_leviAt_ph_nsmul
import Theorems.hex_45.hex_21.Thm_GlobalTheory_OTY_LeviLarge_re_leviV_lower
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_b1.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Y_continuousOn_wd_wdb
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_37.hex_2e.Thm_ReciprocityTheory_L2DbarEstimates_Y_levi_pos_compact
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.OTY GlobalTheory.OTY.LeviLarge
namespace GlobalTheory.OTY.LeviLarge
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ H G : La, (∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < A.leviAt i (A.ph H i) y ξ) → ∀ (i : ι) (K : Set (V n)) (t : ℝ), IsCompact K → K ⊆ (A.chart i).target → ∃ k0 : ℕ, ∀ k ≥ k0, ∀ v ∈ K, ∀ ξ : Fin n → ℂ, t * ∑ j, ‖ξ j‖ ^ 2 ≤ A.leviAt i (A.ph (G + k • H) i) ((A.chart i).symm v) ξ := by
  intro n Y _ _ _ _ _ ι La _ A H G hH i K t hK hKU
  have hU : IsOpen (A.chart i).target := (A.chart i).open_target
  have hsm : ∀ la : La, ContDiffOn ℝ ∞ (fun v => ((A.ph la i ((A.chart i).symm v) : ℝ) : ℂ))
      (A.chart i).target :=
    fun la => Complex.ofRealCLM.contDiff.comp_contDiffOn (A.smooth_ph la i)
  obtain ⟨c, hc, hcK⟩ := levi_pos_compact hU (hsm H) hK hKU (fun u hu ζ hζ => by
    have hyu := (A.chart i).map_target (hKU hu)
    have hne : ζ.ofLp ≠ 0 := by simpa using hζ
    have := hH i _ hyu ζ.ofLp hne
    simpa [WeightedAtlas.leviAt, (A.chart i).right_inv (hKU hu)] using this)
  have hF : ContinuousOn (fun u => ∑ j, ∑ k,
      ‖wd n j (wdb n k (fun v => ((A.ph G i ((A.chart i).symm v) : ℝ) : ℂ))) u‖) K :=
    continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
      ((continuousOn_wd_wdb hU (hsm G) j k).mono hKU).norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨⌈(t + 2 * B) / c⌉₊, fun k hk v hv ξ => ?_⟩
  have hy := (A.chart i).map_target (hKU hv)
  rw [leviAt_ph_nsmul A G H i hy ξ k]
  simp only [WeightedAtlas.leviAt, (A.chart i).right_inv (hKU hv)]
  have hFu := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hB v hv)
  have hG := re_leviV_lower _ v B hFu ξ
  have hc' := hcK v hv (WithLp.toLp 2 ξ)
  rw [EuclideanSpace.norm_sq_eq] at hc'
  simp only [PiLp.toLp_apply, WithLp.ofLp_toLp] at hc'
  have hk' : (t + 2 * B) / c ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hkc : t + 2 * B ≤ k * c := by rwa [div_le_iff₀ hc] at hk'
  have hS0 : 0 ≤ ∑ j, ‖ξ j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) k)
  have h2 := mul_le_mul_of_nonneg_right hkc hS0
  nlinarith
end GlobalTheory.OTY.LeviLarge

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eventually_ncard_inter_lt_bf0ee8fe8ce5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:28:26.545104+00:00
-- url     : https://prove2.me/submissions/79fabf10-cc6c-4843-ab66-22a0a0267323

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
import Theorems.hex_50.hex_15.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_one_div_le_dist_0534f6f51686
import Theorems.hex_6c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_exists_gridPoint_bf9276db14fa
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution {n : ℕ} (Z : Set (Fin n → AddCircle (1 : ℝ)))
    (hZ : IsClosed Z) (hZ0 : volume Z = 0) :
    ∀ᶠ m : ℕ in atTop, ((torusTorsion n m ∩ Z).ncard : ℝ) * 12 < (m : ℝ) ^ n := by
  set ε : ENNReal := ENNReal.ofReal ((2 / 3 : ℝ) ^ n / 12) with hε
  have hεpos : 0 < ε := ENNReal.ofReal_pos.2 (by positivity)
  have hlim : Tendsto (fun r : ℝ => volume (cthickening r Z)) (𝓝 0) (𝓝 0) := by
    have := tendsto_measure_cthickening_of_isClosed (μ := volume) (s := Z)
      ⟨1, one_pos, measure_ne_top _ _⟩ hZ
    rwa [hZ0] at this
  have hr : Tendsto (fun m : ℕ => (1 / 3 : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hev := (hlim.comp hr).eventually (gt_mem_nhds hεpos)
  filter_upwards [hev, eventually_ge_atTop 1] with m hvol hm1
  simp only [Function.comp_apply] at hvol
  have hm : 0 < m := hm1
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set r : ℝ := (1 / 3 : ℝ) / m with hrdef
  have hr0 : 0 < r := by positivity
  have hTfin : (torusTorsion n m).Finite := by
    refine ((Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) m).finite_toSet.image
      (gridPoint n m)).subset ?_
    intro x hx
    obtain ⟨j, hj, rfl⟩ := exists_gridPoint hm hx
    exact ⟨j, hj, rfl⟩
  have hSfin : (torusTorsion n m ∩ Z).Finite := hTfin.subset inter_subset_left
  set F := hSfin.toFinset with hF
  have hdisj : PairwiseDisjoint (F : Set (Fin n → AddCircle (1 : ℝ))) fun x => closedBall x r := by
    intro x hx y hy hxy
    simp only [hF, Set.Finite.coe_toFinset] at hx hy
    apply closedBall_disjoint_closedBall
    have := one_div_le_dist hm hx.1 hy.1 hxy
    have h2 : r + r < 1 / m := by
      rw [hrdef]; field_simp; norm_num
    linarith
  have hball : ∀ x : Fin n → AddCircle (1 : ℝ), volume (closedBall x r) = ENNReal.ofReal (2 * r) ^ n := by
    intro x
    rw [volume_pi_closedBall _ hr0.le]
    simp only [AddCircle.volume_closedBall]
    have : min (1 : ℝ) (2 * r) = 2 * r := by
      apply min_eq_right
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h2 : (1 / 3 : ℝ) / m ≤ 1 / 3 := div_le_self (by norm_num) h1
      rw [hrdef]; linarith
    simp [this]
  have hsub : (⋃ x ∈ F, closedBall x r) ⊆ cthickening r Z := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨x, hx, hy⟩ := hy
    simp only [hF, Set.Finite.mem_toFinset] at hx
    exact closedBall_subset_cthickening hx.2 r hy
  have hsum : (F.card : ENNReal) * ENNReal.ofReal (2 * r) ^ n < ε := by
    calc (F.card : ENNReal) * ENNReal.ofReal (2 * r) ^ n
        = ∑ x ∈ F, volume (closedBall x r) := by simp [hball]
      _ = volume (⋃ x ∈ F, closedBall x r) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_closedBall).symm
      _ ≤ volume (cthickening r Z) := measure_mono hsub
      _ < ε := hvol
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), hε,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hsum
  have hcard : (torusTorsion n m ∩ Z).ncard = F.card := by
    rw [hF, Set.ncard_eq_toFinset_card _ hSfin]
  rw [hcard]
  have h2r : 2 * r = (2 / 3) / m := by rw [hrdef]; ring
  rw [h2r, div_pow] at hsum
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have ha : (0 : ℝ) < (2 / 3 : ℝ) ^ n := by positivity
  rw [mul_div_assoc', div_lt_div_iff₀ hmn (by norm_num)] at hsum
  nlinarith
end GroundTheory.Heights₂.Heights.TorsionEquidistribution

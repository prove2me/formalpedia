-- Prove2me | solution 1 for DynThreshRD.sparse_label_slice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:19:30.118398+00:00
-- url     : https://prove2.me/submissions/db13a11e-4f7c-4c07-8727-423bdf244126

import Theorems.hex_b2.hex_eb.Thm_DynThreshRD_sparse_path_laws
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private lemma mL : Measurable (fun ω => ⌊Yt ω 0⌋₊) := (measurable_snd.snd.comp (measurable_pi_apply _)).nat_floor
private lemma Y0 (j : ℕ) (z : EReal) : ⌊Yt (observations j z) 0⌋₊ = j := by simp [observations,Yt,fill]

theorem solution (j : ℕ) : (law model 0).restrict {ω | ⌊Yt ω 0⌋₊ = j} =
    ENNReal.ofReal ((1/2:ℝ)^j * (1/2)) • (scheduled j).map (observations j) := by
  classical
  have mA : MeasurableSet {ω | ⌊Yt ω 0⌋₊ = j} := measurableSet_eq_fun mL measurable_const
  have hmass : geom {j} = ENNReal.ofReal ((1/2:ℝ)^j * (1/2)) := by
    unfold geom
    rw [geometricMeasure_singleton (by intro h; have hh := congrArg Subtype.val h; norm_num at hh)]
    norm_num
  ext S hS
  rw [Measure.restrict_apply hS,sparse_path_laws.1,trajectoryMixture,Measure.bind_apply (hS.inter mA) Measurable.of_discrete.aemeasurable,Measure.smul_apply]
  let val := ((scheduled j).map (observations j)) S
  have he (l : ℕ) :
      (scheduled l).map (observations l) (S ∩ {ω | ⌊Yt ω 0⌋₊ = j}) = ({j} : Set ℕ).indicator (fun _ => val) l := by
    have mo : Measurable (observations l) := measurable_fill _ _
    rw [Measure.map_apply mo (hS.inter mA)]
    by_cases h : l = j
    · subst l
      rw [indicator_of_mem (mem_singleton _)]
      dsimp [val]
      rw [Measure.map_apply mo hS]
      congr 1
      ext x
      simp [Y0]
    · rw [indicator_of_notMem (by simpa using h)]
      have hem : observations l ⁻¹' (S ∩ {ω | ⌊Yt ω 0⌋₊ = j}) = ∅ := by ext x; simp [Y0,h]
      rw [hem,measure_empty]
  simp_rw [he]
  rw [lintegral_indicator (measurableSet_singleton _),lintegral_const,Measure.restrict_apply_univ,hmass]
  exact mul_comm _ _

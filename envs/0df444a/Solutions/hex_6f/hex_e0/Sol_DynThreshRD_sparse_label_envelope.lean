-- Prove2me | solution 1 for DynThreshRD.sparse_label_envelope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:00:56.063654+00:00
-- url     : https://prove2.me/submissions/f89e2924-e5f6-4e51-8f8f-dcb275b6a81b

import Theorems.hex_b2.hex_eb.Thm_DynThreshRD_sparse_path_laws
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

private lemma Y0_eq (j : ℕ) (z : EReal) : Yt (observations j z) 0 = j := by
  simp [observations,Yt,fill]
private lemma mY : Measurable (fun ω => Yt ω 0) :=
  measurable_snd.snd.comp (measurable_pi_apply _)
private lemma label_map :
    (law model 0).map (fun ω => ⌊Yt ω 0⌋₊) = geom := by
  apply Measure.ext_of_lintegral
  intro F mF
  have mf : Measurable (fun ω => F ⌊Yt ω 0⌋₊) := mF.comp mY.nat_floor
  rw [sparse_path_laws.1,lintegral_map mF mY.nat_floor,trajectoryMixture,Measure.lintegral_bind
    Measurable.of_discrete.aemeasurable mf.aemeasurable]
  apply lintegral_congr
  intro j
  have mo : Measurable (observations j) := measurable_fill _ _
  rw [lintegral_map mf mo]
  simp [Y0_eq,show fill (t:=1) (fun _ => (⊥,false,(j:ℝ))) j = observations j from rfl]

private lemma geom_atom (j : ℕ) : geom {j} = ENNReal.ofReal ((1/2:ℝ)^j*(1/2)) := by
  unfold geom
  rw [geometricMeasure_singleton (by intro h; have hh := congrArg Subtype.val h; norm_num at hh)]
  norm_num
private lemma geom_tail (m : ℕ) : geom (Ici m) = ENNReal.ofReal ((1/2:ℝ)^m) := by
  have eq : Ici m = ⋃ k : ℕ, ({m+k} : Set ℕ) := by
    ext n
    simp only [mem_Ici,mem_iUnion,mem_singleton_iff]
    exact ⟨fun h => ⟨n-m,by omega⟩,fun ⟨k,h⟩ => by omega⟩
  rw [eq,measure_iUnion (by intro i j hij; simp [hij]) (fun _ => measurableSet_singleton _)]
  simp_rw [geom_atom,pow_add,mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ (1/2:ℝ)^m)]
  rw [ENNReal.tsum_mul_left]
  have H : HasSum (fun k : ℕ => (1/2:ℝ)^k*(1/2)) 1 := by
    convert! (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2) using 1 <;> norm_num
  have H' := ENNReal.ofReal_tsum_of_nonneg ((fun k => by positivity) : ∀ k : ℕ, 0 ≤ (1/2:ℝ)^k*(1/2)) H.summable
  rw [← H',H.tsum_eq]; simp

theorem solution (t : ℕ) :
    (law model 0).map (fun ω => ⌊Yt ω 0⌋₊) = geom ∧
    (∫⁻ ω, ENNReal.ofReal (1 + (if 2*t ≤ ⌊Yt ω 0⌋₊ then (4:ℝ)^t else 0)) ∂law model 0) = 2 := by
  refine ⟨label_map,?_⟩
  have ht : Measurable (fun j : ℕ => ENNReal.ofReal (1 + if 2*t ≤ j then (4:ℝ)^t else 0)) := Measurable.of_discrete
  rw [← lintegral_map ht mY.nat_floor,label_map]
  have he (j : ℕ) : ENNReal.ofReal (1 + if 2*t ≤ j then (4:ℝ)^t else 0) =
      1 + (Ici (2*t)).indicator (fun _ => ENNReal.ofReal ((4:ℝ)^t)) j := by
    by_cases hj : 2*t ≤ j <;> simp [hj,Set.indicator,ENNReal.ofReal_add]
  simp_rw [he]
  rw [lintegral_add_left measurable_const,lintegral_indicator measurableSet_Ici,lintegral_const,
    lintegral_const,measure_univ,Measure.restrict_apply_univ,geom_tail,← ENNReal.ofReal_mul (by positivity)]
  rw [pow_mul,← mul_pow]
  norm_num

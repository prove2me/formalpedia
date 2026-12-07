-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.encoded_killed_path_law_from_surviving_increment_measures
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:47:51.846487+00:00
-- url     : https://prove2.me/submissions/9eae68e3-8fed-441b-bde1-f8600078b3be

import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max
import Theorems.hex_45.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_joint_live_prefix_and_next_increment_have_product_law
import Theorems.hex_44.hex_91.Thm_Kyprianou_Ch10_LampertiRepair_equal_live_joint_law_and_prefix_complete_cemetery
import Theorems.hex_c9.hex_11.Thm_Kyprianou_Ch10_LampertiRepair_live_prefix_increment_product_recovers_next_joint_law
import Theorems.hex_a1.hex_14.Thm_Kyprianou_Ch10_LampertiRepair_whole_path_law_from_chronological_prefix_extensions
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false
theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U : ℝ≥0 → Ω → ℝ × ℝ) (V : ℝ≥0 → ξ → ℝ × ℝ)
    (hU : ∀ t, Measurable (U t)) (hV : ∀ t, Measurable (V t))
    (hUMark : ∀ t w, (U t w).2 = 0 ∨ U t w = (0,1))
    (hVMark : ∀ t w, (V t w).2 = 0 ∨ V t w = (0,1))
    (hStart : P.map (U 0) = Q.map (V 0))
    (μ : ℝ≥0 → Measure ℝ) (hμ : ∀ d, IsFiniteMeasure (μ d))
    (hUL : ∀ (s t : ℝ≥0), s ≤ t → ∀ (S : Finset ℝ≥0), (∀ r ∈ S, r ≤ s) →
      ∀ (B : Set (S → ℝ × ℝ)), MeasurableSet B →
      let X (w : Ω) (r : S) := U r.1 w
      let D (w : Ω) := (U t w).1 - (U s w).1
      Measure.map D (P.restrict ((X ⁻¹' B) ∩ {w | (U t w).2 = 0})) =
        P ((X ⁻¹' B) ∩ {w | (U s w).2 = 0}) • μ (t-s))
    (hVL : ∀ (s t : ℝ≥0), s ≤ t → ∀ (S : Finset ℝ≥0), (∀ r ∈ S, r ≤ s) →
      ∀ (B : Set (S → ℝ × ℝ)), MeasurableSet B →
      let X (w : ξ) (r : S) := V r.1 w
      let D (w : ξ) := (V t w).1 - (V s w).1
      Measure.map D (Q.restrict ((X ⁻¹' B) ∩ {w | (V t w).2 = 0})) =
        Q ((X ⁻¹' B) ∩ {w | (V s w).2 = 0}) • μ (t-s)) :
    P.map (fun w t => U t w) = Q.map (fun w t => V t w) := by
  classical
  have extend (s t : ℝ≥0) (hst : s ≤ t) (S : Finset ℝ≥0) (hs : s ∈ S)
      (hS : ∀ r ∈ S, r ≤ s)
      (hPrefix : P.map (fun w (r : S) => U r.1 w) = Q.map (fun w (r : S) => V r.1 w)) :
      P.map (fun w => ((fun r : S => U r.1 w),U t w)) =
        Q.map (fun w => ((fun r : S => V r.1 w),V t w)) := by
    let B : Set (S → ℝ × ℝ) := {v | (v ⟨s,hs⟩).2 = 0}
    let decode (a : (S → ℝ × ℝ) × ℝ) : ℝ × ℝ := ((a.1 ⟨s,hs⟩).1 + a.2,0)
    let X (w : Ω) (r : S) := U r.1 w
    let X' (w : ξ) (r : S) := V r.1 w
    let D (w : Ω) := (U t w).1 - (U s w).1
    let D' (w : ξ) := (V t w).1 - (V s w).1
    let R : Set Ω := {w | (U t w).2 = 0}
    let R' : Set ξ := {w | (V t w).2 = 0}
    letI := hμ (t-s)
    have hX : Measurable X := measurable_pi_lambda _ (fun r => hU r.1)
    have hX' : Measurable X' := measurable_pi_lambda _ (fun r => hV r.1)
    have hD : Measurable D := (measurable_fst.comp (hU t)).sub (measurable_fst.comp (hU s))
    have hD' : Measurable D' := (measurable_fst.comp (hV t)).sub (measurable_fst.comp (hV s))
    have hB : MeasurableSet B := ((measurable_snd.comp (measurable_pi_apply (⟨s,hs⟩ : S))) :
      Measurable (fun v : S → ℝ × ℝ => (v ⟨s,hs⟩).2)) (measurableSet_singleton 0)
    have hd : Measurable decode := by fun_prop
    have hR : MeasurableSet R := (measurable_snd.comp (hU t)) (measurableSet_singleton 0)
    have hR' : MeasurableSet R' := (measurable_snd.comp (hV t)) (measurableSet_singleton 0)
    have hRead : ∀ᵐ w ∂(P.restrict R), decode (X w,D w) = U t w := by
      filter_upwards [ae_restrict_mem hR] with w hw
      exact Prod.ext (by dsimp [decode,X,D]; ring) (show 0 = (U t w).2 from hw.symm)
    have hRead' : ∀ᵐ w ∂(Q.restrict R'), decode (X' w,D' w) = V t w := by
      filter_upwards [ae_restrict_mem hR'] with w hw
      exact Prod.ext (by dsimp [decode,X',D']; ring) (show 0 = (V t w).2 from hw.symm)
    have rU : R = U t ⁻¹' {(0,1)}ᶜ := by
      ext w
      rcases hUMark t w with h | h
      · simp [R,h,Prod.ext_iff]
      · simp [R,h]
    have rV : R' = V t ⁻¹' {(0,1)}ᶜ := by
      ext w
      rcases hVMark t w with h | h
      · simp [R',h,Prod.ext_iff]
      · simp [R',h]
    have hL := Kyprianou.Ch10.LampertiRepair.joint_live_prefix_and_next_increment_have_product_law P X hX D hD (X ⁻¹' B) R (μ (t-s)) (hUL s t hst S hS)
    have hL' := Kyprianou.Ch10.LampertiRepair.joint_live_prefix_and_next_increment_have_product_law Q X' hX' D' hD' (X' ⁻¹' B) R' (μ (t-s)) (hVL s t hst S hS)
    have hJoint := Kyprianou.Ch10.LampertiRepair.live_prefix_increment_product_recovers_next_joint_law P Q (μ (t-s)) X X' D D' hX hX' hD hD'
      (U t) (V t) R R' B hB decode hd hRead hRead' hPrefix hL hL'
    rw [rU,rV] at hJoint
    exact Kyprianou.Ch10.LampertiRepair.equal_live_joint_law_and_prefix_complete_cemetery P Q X X' (U t) (V t) hX hX' (hU t) (hV t) (0,1) hPrefix hJoint
  have hSingle (t : ℝ≥0) : P.map (U t) = Q.map (V t) := by
    let S : Finset ℝ≥0 := {0}
    let f (z : ℝ × ℝ) (_ : S) := z
    have hf : Measurable f := measurable_pi_lambda _ (fun _ => measurable_id)
    have hZ (r : S) : r.1 = 0 := Finset.mem_singleton.mp r.2
    have hP : P.map (fun w (r : S) => U r.1 w) = Q.map (fun w (r : S) => V r.1 w) := by
      have h := congrArg (Measure.map f) hStart
      rw [Measure.map_map hf (hU 0),Measure.map_map hf (hV 0)] at h
      simpa only [Function.comp_def,hZ] using h
    have h := congrArg (Measure.map Prod.snd)
      (extend 0 t bot_le S (Finset.mem_singleton_self _) (fun r hr => (Finset.mem_singleton.mp hr).le) hP)
    rw [Measure.map_map measurable_snd ((measurable_pi_lambda _ (fun r : S => hU r.1)).prodMk (hU t)),
        Measure.map_map measurable_snd ((measurable_pi_lambda _ (fun r : S => hV r.1)).prodMk (hV t))] at h
    exact h
  refine Kyprianou.Ch10.LampertiRepair.whole_path_law_from_chronological_prefix_extensions P Q U V hU hV hSingle ?_
  intro t S hne htop hrec
  let s := S.max' hne
  have hs : s ∈ S := Finset.max'_mem S hne
  exact extend s t (htop s hs).le S hs (fun r hr => Finset.le_max' S r hr) hrec

-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.joint_restart_at_observation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:59:38.458548+00:00
-- url     : https://prove2.me/submissions/3e25d401-2b70-4597-a1ff-07f3af0ec107

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import Theorems.hex_b3.hex_14.Thm_Noba2018_Periodic_Bridges_pair_coordinate_vector_restricted_law
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_29.hex_6e.Thm_Noba2018_Periodic_Bridges_bounded_stopping_path_law
import Theorems.hex_22.hex_e0.Thm_Noba2018_Periodic_Bridges_remove_path_stop_bound
import Theorems.hex_96.hex_af.Thm_Noba2018_Periodic_Bridges_read_clock_from_count_path
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (hRight : ∀ w t, (fun s => count T s w) =ᶠ[𝓝[Ici t] t] (fun _ => count T t w))
    (m : ℕ)
    (hS : IsStoppingTime 𝓕 (fun w => (T m w : WithTop ℝ≥0)))
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | T m w ≤ s})) :
    (P.restrict A).map (fun w => ((fun t => L.X (T m w+t) w-L.X (T m w) w),
      (fun n => T (m+1+n) w-T m w))) =
      P A • P.map (fun w => ((fun t => L.X t w),(fun n => T n w))) := by
  have hDet (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
      (P.restrict A).map (fun w u =>
        (L.X (s+u) w - L.X s w,count T (s+u) w - count T s w)) =
          P A • P.map (fun w u => (L.X u w,count T u w)) := by
    letI : IsProbabilityMeasure P := L.isProbability
    let X := L.X
    let N := count T
    let J (u : ℝ≥0) (w : Ω) (t : ℝ≥0) : ℝ × ℕ :=
      (X (u+t) w-X u w,N (u+t) w-N u w)
    let Y (w : Ω) (t : ℝ≥0) : ℝ × ℕ := (X t w,N t w)
    have hX (u : ℝ≥0) : Measurable (X u) := (L.adapted u).mono (𝓕.le u) le_rfl
    have hN (u : ℝ≥0) : Measurable (N u) := hT.2.2.2.2.1.measurable
    have hJ : Measurable (J s) := measurable_pi_lambda _ fun _ =>
      ((hX _).sub (hX _)).prodMk ((hN _).sub (hN _))
    have hY : Measurable Y := measurable_pi_lambda _ fun _ => (hX _).prodMk (hN _)
    let μ := (P.restrict A).map (J s)
    let ν := P A • P.map Y
    letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
    have hEq : μ univ = ν univ := by
      rw [show μ = (P.restrict A).map (J s) from rfl, Measure.map_apply hJ MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      simp [ν,Measure.smul_apply,smul_eq_mul,Measure.map_apply hY MeasurableSet.univ]
    change μ = ν
    apply ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders _ hEq
    intro C hC
    rcases (mem_measurableCylinders C).1 hC with ⟨I,B,hB,rfl⟩
    let S := insert (0:ℝ≥0) I
    let n := S.card
    have hnp : 0 < n := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
    let e : Fin n ≃o S := S.orderIsoOfFin rfl
    let t : ℕ → ℝ≥0
      | 0 => 0
      | j+1 => (e ⟨min j (n-1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩).val
    have ht0 : t 0 = 0 := rfl
    have ht : Monotone t := by
      intro i j hij
      cases i with
      | zero => change (0:ℝ≥0) ≤ _; simp
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          change (e _).val ≤ (e _).val
          apply e.monotone
          exact min_le_min_right _ (Nat.le_of_succ_le_succ hij)
    let ek (i : I) := e.symm ⟨i.val,Finset.mem_insert_of_mem i.property⟩
    have hCoord (i : I) : t ((ek i).val+1) = i.val := by
      change (e ⟨min (ek i).val (n-1),_⟩).val = _
      have h : min (ek i).val (n-1) = (ek i).val := min_eq_left (by omega)
      rw [show (⟨min (ek i).val (n-1),_⟩ : Fin n) = ek i from Fin.ext h]
      simp [ek]
    let f (z : Fin n → ℝ × ℕ) (i : I) := z (ek i)
    have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have h lawu : Measurable (fun w (i : Fin n) => J lawu w (t (i+1))) :=
      measurable_pi_lambda _ fun _ => ((hX _).sub (hX _)).prodMk ((hN _).sub (hN _))
    have h₀ : Measurable (fun w (i : Fin n) => Y w (t (i+1))) :=
      measurable_pi_lambda _ fun _ => (hX _).prodMk (hN _)
    have H := Noba2018.Periodic.Bridges.pair_coordinate_vector_restricted_law
      L r T hT hCount s t ht ht0 A hA n
    change (P.restrict A).map (fun w (i : Fin n) => J s w (t (i+1))) =
      P A • P.map (fun w (i : Fin n) => Y w (t (i+1))) at H
    have H' := congrArg (Measure.map f) H
    rw [Measure.map_map hf (h s),Measure.map_smul,Measure.map_map hf h₀] at H'
    have step {V : Ω → ℝ≥0 → ℝ × ℕ} (hV : Measurable V) (Q : Measure Ω) :
        Q.map V (cylinder I B) = Q.map (fun w (i : I) => V w i.val) B := by
      have hm : Measurable (fun w (i : I) => V w i.val) :=
        measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hV
      rw [Measure.map_apply hV (hB.cylinder I),Measure.map_apply hm hB]
      rfl
    change ((P.restrict A).map (J s)) (cylinder I B) = (P A • P.map Y) (cylinder I B)
    rw [Measure.smul_apply,step hJ,step hY]
    have equal := congrArg (fun Q : Measure (I → ℝ × ℕ) => Q B) H'
    simpa only [Function.comp_def,f,hCoord,Measure.smul_apply] using equal
  have hStop (S : Ω → ℝ≥0) (hmS : Measurable S)
      (hS : IsStoppingTime 𝓕 (fun w => (S w : WithTop ℝ≥0)))
      (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | S w ≤ s})) :
      Measurable (fun w u =>
        (L.X (S w+u) w - L.X (S w) w,count T (S w+u) w - count T (S w) w)) ∧
      (P.restrict A).map (fun w u =>
        (L.X (S w+u) w - L.X (S w) w,count T (S w+u) w - count T (S w) w)) =
          P A • P.map (fun w u => (L.X u w,count T u w)) := by
    letI : IsProbabilityMeasure P := L.isProbability
    let X := L.X
    let N := count T
    let Y (s : ℝ≥0) (w : Ω) (t : ℝ≥0) := (X (s+t) w-X s w,N (s+t) w-N s w)
    let Z (w : Ω) (t : ℝ≥0) := (X t w,N t w)
    let ν := P.map Z
    letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    have hmX (u : ℝ≥0) : Measurable (X u) := (L.adapted u).mono (𝓕.le u) le_rfl
    have hmN (u : ℝ≥0) : Measurable (N u) := hT.2.2.2.2.1.measurable
    have hXj : Measurable (fun z : ℝ≥0×Ω => X z.1 z.2) :=
      rightContinuous_measurable_sections_joint_evaluation X hmX (fun w u => L.rightCont w u)
    have hNj : Measurable (fun z : ℝ≥0×Ω => N z.1 z.2) := by
      refine measurable_of_Ioi fun n => ?_
      have he : (fun z : ℝ≥0×Ω => N z.1 z.2) ⁻¹' Ioi n = {z | T n z.2 ≤ z.1} := by
        ext z
        exact (hCount z.2 n z.1).symm
      rw [he]
      exact measurableSet_le ((hT.2.1 n).comp measurable_snd) measurable_fst
    have hm : Measurable (fun z : ℝ≥0×Ω => Y z.1 z.2) := by
      refine measurable_pi_lambda _ fun t => ?_
      have H : Measurable (fun z : ℝ≥0×Ω => (z.1+t,z.2)) :=
        (measurable_fst.add measurable_const).prodMk measurable_snd
      exact ((hXj.comp H).sub hXj).prodMk ((hNj.comp H).sub hNj)
    have hr (w : Ω) (t s : ℝ≥0) : ContinuousWithinAt (fun z => Y z w t) (Ici s) s := by
      have H : Tendsto (fun u : ℝ≥0 => u+t) (𝓝[Ici s] s) (𝓝[Ici (s+t)] (s+t)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
        · exact continuousWithinAt_id.add continuousWithinAt_const
        · have ht : ∀ᶠ u in 𝓝[Ici s] s, u ∈ Ici s := self_mem_nhdsWithin
          exact ht.mono (fun u hu => add_le_add_left (show s ≤ u from hu) t)
      have hX₁ := (L.rightCont w (s+t)).tendsto.comp H
      have hX₀ := (L.rightCont w s).tendsto
      have hE : (fun u => N (u+t) w - N u w) =ᶠ[𝓝[Ici s] s]
          (fun _ => N (s+t) w - N s w) := by
        filter_upwards [(hRight w (s+t)).comp_tendsto H,hRight w s] with u hu hv
        change N (u+t) w = N (s+t) w at hu
        change N u w = N s w at hv
        simp only [hu,hv]
      exact (hX₁.sub hX₀).prodMk_nhds ((tendsto_congr' hE).2 tendsto_const_nhds)
    have hLaw s B hB : (P.restrict B).map (Y s) = P B • ν :=
      hDet s B hB
    refine ⟨hm.comp (hmS.prodMk measurable_id),?_⟩
    exact Noba2018.Periodic.Bridges.remove_path_stop_bound P ν 𝓕 Y hm
      (Noba2018.Periodic.Bridges.bounded_stopping_path_law P ν 𝓕 Y hm hr hLaw)
      S hmS hS A hA
  let S := T m
  let N := count T
  let X := L.X
  let Z (w : Ω) (t : ℝ≥0) := (X t w,N t w)
  let Y (w : Ω) (t : ℝ≥0) := (X (S w+t) w-X (S w) w,N (S w+t) w-N (S w) w)
  have hZ : Measurable Z := measurable_pi_lambda _ fun t =>
    ((L.adapted t).mono (𝓕.le t) le_rfl).prodMk hT.2.2.2.2.1.measurable
  obtain ⟨hY,hLaw⟩ := hStop S (hT.2.1 m) hS A hA
  change (P.restrict A).map Y = P A • P.map Z at hLaw
  obtain ⟨D,hmD,hD⟩ := Noba2018.Periodic.Bridges.read_clock_from_count_path
  let G (z : ℝ≥0 → ℝ × ℕ) := ((fun t => (z t).1),D (fun t => (z t).2))
  have hmG : Measurable G :=
    (measurable_pi_lambda _ (fun t => measurable_fst.comp (measurable_pi_apply t))).prodMk
      (hmD.comp (measurable_pi_lambda _ fun t => measurable_snd.comp (measurable_pi_apply t)))
  have hRead (w : Ω) : D (fun t => N t w) = fun n => T n w := hD _ _ (hCount w)
  have hAt (w : Ω) : N (S w) w = m+1 := by
    have H₁ : m < N (S w) w := (hCount w m _).1 le_rfl
    have H₂ : ¬ m+1 < N (S w) w :=
      fun h => (not_le_of_gt ((hT.2.2.1 w).2.1 (Nat.lt_succ_self m) : S w < T (m+1) w))
        ((hCount w (m+1) _).2 h)
    omega
  have hRead' (w : Ω) : D (fun t => N (S w+t) w-N (S w) w) =
      fun n => T (m+1+n) w-S w := by
    apply hD
    intro n t
    rw [tsub_le_iff_right,add_comm t, hCount, hAt]
    change m+1+n < N (S w+t) w ↔ n < N (S w+t) w-(m+1)
    omega
  have h₁ : G ∘ Y = fun w => ((fun t => X (S w+t) w-X (S w) w),
        (fun n => T (m+1+n) w-S w)) := by
    funext w
    change ((fun t => (Y w t).1),D (fun t => N (S w+t) w-N (S w) w)) = _
    rw [hRead']
  have h₂ : G ∘ Z = fun w => ((fun t => X t w),(fun n => T n w)) := by
    funext w
    change ((fun t => (Z w t).1),D (fun t => N t w)) = _
    rw [hRead]
  have H := congrArg (Measure.map G) hLaw
  rw [Measure.map_map hmG hY,Measure.map_smul,Measure.map_map hmG hZ,h₁,h₂] at H
  exact H

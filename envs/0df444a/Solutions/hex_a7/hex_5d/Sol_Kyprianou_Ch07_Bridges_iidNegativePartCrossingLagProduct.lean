-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.iidNegativePartCrossingLagProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:00:00.210846+00:00
-- url     : https://prove2.me/submissions/b4746b1d-6fa1-4daa-98b4-8c4e1bd99c05

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (c : Real) (hc : 0<c) :
    let E (n : Nat) : Set Omega := {w | 0<X n w ∧
      (∑ k ∈ Finset.range n,max 0 (-X k w)) ≤ X n w/c}
    (∀ n, MeasurableSet (E n)) ∧
    (∀ i j : Nat,i < j → P (E i∩E j)≤P (E i)*P (E (j-i-1))) := by
  classical
  dsimp only
  let E (n : Nat) : Set Omega := {w | 0<X n w ∧
      (∑ k ∈ Finset.range n,max 0 (-X k w)) ≤ X n w/c}
  let V (n : Nat) : Set (Nat→Real) := {f | 0<f n ∧
      (∑ k ∈ Finset.range n,max 0 (-f k))≤f n/c}
  have hV (n : Nat) : MeasurableSet (V n) :=
    (measurableSet_lt measurable_const (measurable_pi_apply n)).inter
      (measurableSet_le (Finset.measurable_fun_sum _ fun k _ =>
        measurable_const.max (measurable_pi_apply k).neg) ((measurable_pi_apply n : Measurable (fun f : Nat→Real => f n)).div_const c))
  let m (i : Nat) := MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace Real)
  have hle (i : Nat) : m i≤m0 := (hm i).comap_le
  have hEm (n : Nat) : MeasurableSet[⨆ k ∈ Iic n,m k] (E n) := by
    have hX (k : Nat) (hk : k≤n) : Measurable[⨆ l ∈ Iic n,m l] (X k) :=
      Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le hk le_rfl))
    exact (measurableSet_lt measurable_const (hX n le_rfl)).inter
      (measurableSet_le (Finset.measurable_fun_sum _ fun k hk =>
        measurable_const.max (hX k (Finset.mem_range.mp hk).le).neg) ((hX n le_rfl).div_const c))
  refine ⟨fun n => (show (⨆ k ∈ Iic n,m k) ≤ m0 from iSup_le fun k => iSup_le fun _ => hle k) _ (hEm n),?_⟩
  intro i j hij
  let r := j-i-1
  let Y (k : Nat) (w : Omega) := X (i+1+k) w
  let B : Set Omega := {w | 0<Y r w ∧
    (∑ k ∈ Finset.range r,max 0 (-Y k w))≤Y r w/c}
  have hB : MeasurableSet[⨆ k ∈ Ioi i,m k] B := by
    have hY (k : Nat) : Measurable[⨆ l ∈ Ioi i,m l] (Y k) :=
      Measurable.of_comap_le (le_iSup_of_le (i+1+k)
        (le_iSup_of_le (show i < i+1+k by omega) le_rfl))
    exact (measurableSet_lt measurable_const (hY r)).inter
      (measurableSet_le (Finset.measurable_fun_sum _ fun k _ =>
        measurable_const.max (hY k).neg) ((hY r).div_const c))
  have hInd : Indep (⨆ k ∈ Iic i,m k) (⨆ k ∈ Ioi i,m k) P :=
    indep_iSup_of_disjoint hle hi.iIndep (by
      apply Set.disjoint_left.2
      intro k hk hk'
      exact (not_lt_of_ge (show k ≤ i from hk)) (show i < k from hk'))
  have hLaw : P B=P (E r) := by
    have hY : ∀ k, Measurable (Y k) := fun k => hm _
    have hI : iIndepFun Y P := hi.precomp (g:=fun k : Nat => i+1+k) (by
      intro a b he
      change i+1+a=i+1+b at he
      omega)
    have he : P.map (fun w k => Y k w)=P.map (fun w k => X k w) := by
      rw [hI.map_fun_eq_infinitePi_map hY,hi.map_fun_eq_infinitePi_map hm]
      congr 1
      funext k
      exact (hId (i+1+k)).trans (hId k).symm
    change P ((fun w k => Y k w) ⁻¹' V r)=P ((fun w k => X k w) ⁻¹' V r)
    rw [← Measure.map_apply (measurable_pi_lambda _ hY) (hV r),he,
      Measure.map_apply (measurable_pi_lambda _ hm) (hV r)]
  have hSub : E i∩E j⊆E i∩B := by
    intro w hw
    refine ⟨hw.1,?_⟩
    have hj := hw.2
    change 0<X j w ∧ (∑ k ∈ Finset.range j,max 0 (-X k w))≤X j w/c at hj
    have he : i+1+r=j := by dsimp [r]; omega
    change 0<X (i+1+r) w ∧
      (∑ k ∈ Finset.range r,max 0 (-X (i+1+k) w))≤X (i+1+r) w/c
    rw [he]
    refine ⟨hj.1,?_⟩
    apply le_trans _ hj.2
    have hinj : Set.InjOn (fun k : Nat => i+1+k) ↑(Finset.range r) := by
      intro a ha b hb h
      change i+1+a=i+1+b at h
      omega
    rw [← Finset.sum_image (f:=fun k => max 0 (-X k w)) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by have hh := Finset.mem_range.mp hl; omega)
    · intro k hk hk'
      exact le_max_left _ _
  calc
    P (E i∩E j)≤P (E i∩B) := measure_mono hSub
    _=P (E i)*P B := (hInd.indepSet_of_measurableSet (hEm i) hB).measure_inter_eq_mul
    _=P (E i)*P (E r) := by rw [hLaw]

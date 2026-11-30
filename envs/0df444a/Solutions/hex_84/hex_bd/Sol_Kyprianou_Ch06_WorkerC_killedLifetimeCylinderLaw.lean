-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.killedLifetimeCylinderLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:37:17.217791+00:00
-- url     : https://prove2.me/submissions/5a7b924a-101c-4c2b-9c76-4826f66557a2

import Theorems.hex_a5.hex_f1.Thm_Kyprianou_Ch06_WorkerC_jointSurvivalRectangle
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Mathlib.Probability.Process.FiniteDimensionalLaws
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Joint finite-dimensional killed-coordinate laws are obtained by
partitioning lifetimes according to exactly which queried levels survive. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hT0 : ∀ᵐ w ∂P, 0 < T w)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ {w | t < T w}) = P (D ∩ {w | s < T w}) * P {w | t-s < T w})
    (Y : NNReal → Omega → NNReal × NNReal)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (Q : Measure (NNReal → NNReal × NNReal)) [IsProbabilityMeasure Q]
    (hLaw : ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
      ((P {w | H < T w})⁻¹ • P.restrict {w | H < T w}).map (fun w t => Y (min t H) w))
    (k : Nat) (times : Fin k → NNReal)
    (A : Fin k → Set (WithTop NNReal × WithTop NNReal)) (hA : ∀ i, MeasurableSet (A i))
    (B : Set NNReal) (hB : MeasurableSet B) :
    P {w | T w ∈ B ∧ ∀ i, (if times i < T w then
      (((Y (times i) w).1 : WithTop NNReal),((Y (times i) w).2 : WithTop NNReal))
      else (⊤,⊤)) ∈ A i} =
    (Q.prod (P.map T)) {z | z.2 ∈ B ∧ ∀ i, (if times i < z.2 then
      (((z.1 (times i)).1 : WithTop NNReal),((z.1 (times i)).2 : WithTop NNReal))
      else (⊤,⊤)) ∈ A i} := by
  classical
  let Path := NNReal → NNReal × NNReal
  let V := P.map T
  letI : IsProbabilityMeasure V := Measure.isProbabilityMeasure_map hT.aemeasurable
  let e (x : NNReal × NNReal) : WithTop NNReal × WithTop NNReal := (↑x.1,↑x.2)
  have hem : Measurable e := (WithTop.measurable_coe.comp measurable_fst).prodMk
    (WithTop.measurable_coe.comp measurable_snd)
  let H (J : Fin k → Bool) := Finset.univ.sup (fun i => if J i then times i else 0)
  let E (J : Fin k → Bool) : Set NNReal :=
    {r | r ∈ B ∧ 0 < r ∧ ∀ i, (times i < r ↔ J i = true)}
  let C (J : Fin k → Bool) : Set Path :=
    {z | ∀ i, (if J i then e (z (times i)) else (⊤,⊤)) ∈ A i}
  have hH (J : Fin k → Bool) (i : Fin k) (hi : J i = true) : times i ≤ H J := by
    have h := Finset.le_sup (f := fun j : Fin k => if J j then times j else 0) (Finset.mem_univ i)
    simpa [H,hi] using h
  have hEH (J : Fin k → Bool) : E J ⊆ Ioi (H J) := by
    intro r hr
    change H J < r
    change r ∈ B ∧ 0 < r ∧ (∀ i, times i < r ↔ J i = true) at hr
    have hbound (I : Finset (Fin k)) :
        I.sup (fun i => if J i then times i else 0) < r := by
      induction I using Finset.induction_on with
      | empty => simpa using hr.2.1
      | @insert i I hi ih =>
        rw [Finset.sup_insert]
        apply sup_lt_iff.mpr
        refine ⟨?_,ih⟩
        by_cases hj : J i = true
        · simpa [hj] using (hr.2.2 i).mpr hj
        · simpa [hj] using hr.2.1
    exact hbound Finset.univ
  have hEm (J : Fin k → Bool) : MeasurableSet (E J) := by
    rw [show E J = B ∩ Ioi 0 ∩ ⋂ i : Fin k, (if J i then Ioi (times i) else Iic (times i)) from by
      ext r
      simp only [E,mem_setOf_eq,mem_inter_iff,mem_Ioi,mem_iInter]
      constructor
      · rintro ⟨hb,h0,hj⟩
        refine ⟨⟨hb,h0⟩,fun i => ?_⟩
        by_cases hi : J i = true
        · simpa [hi] using (hj i).mpr hi
        · simpa [hi] using le_of_not_gt (fun h => hi ((hj i).mp h))
      · rintro ⟨⟨hb,h0⟩,hj⟩
        refine ⟨hb,h0,fun i => ?_⟩
        by_cases hi : J i = true
        · simpa [hi] using hj i
        · have h : r ≤ times i := by simpa [hi] using hj i
          simp [hi,not_lt_of_ge h]]
    exact (hB.inter measurableSet_Ioi).inter (MeasurableSet.iInter fun i => by
      by_cases hi : J i = true <;> simp [hi,measurableSet_Ioi,measurableSet_Iic])
  have hCm (J : Fin k → Bool) : MeasurableSet (C J) := by
    rw [show C J = ⋂ i : Fin k, {z : Path | (if J i then e (z (times i)) else (⊤,⊤)) ∈ A i} from by
      ext z; simp [C]]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : J i = true
    · have hm : MeasurableSet {z : Path | e (z (times i)) ∈ A i} :=
        (hem.comp (show Measurable (fun z : Path => z (times i)) from measurable_pi_apply _)) (hA i)
      rw [show {z : Path | (if J i then e (z (times i)) else (⊤,⊤)) ∈ A i} =
        {z : Path | e (z (times i)) ∈ A i} from by ext z; simp [hi]]
      exact hm
    · simp [hi]
  have hclamp (J : Fin k → Bool) (z : Path) :
      (fun t => z (min t (H J))) ∈ C J ↔ z ∈ C J := by
    change (∀ i, (if J i then e (z (min (times i) (H J))) else (⊤,⊤)) ∈ A i) ↔ _
    simp only [C,mem_setOf_eq]
    constructor <;> intro h i <;> by_cases hi : J i = true
    · simpa [hi,min_eq_left (hH J i hi)] using h i
    · simpa [hi] using h i
    · simpa [hi,min_eq_left (hH J i hi)] using h i
    · simpa [hi] using h i
  have hpart (J : Fin k → Bool) :
      P {w | (fun t => Y (min t (H J)) w) ∈ C J ∧ T w ∈ E J} =
        (Q.prod V) (C J ×ˢ E J) := by
    let QH := Q.map (fun (z : Path) t => z (min t (H J)))
    have hm : @Measurable Omega Path (F (H J)) inferInstance
        (fun w t => Y (min t (H J)) w) := by
      letI : MeasurableSpace Omega := F (H J)
      apply measurable_pi_lambda
      intro t
      exact (hY _).mono (hF (min_le_right _ _)) le_rfl
    have heq := Kyprianou.Ch06.WorkerC.jointSurvivalRectangle P F hFm T hT hPos hTail
      (H J) (fun w t => Y (min t (H J)) w) hm QH (hLaw (H J))
      (C J) (hCm J) (E J) (hEm J) (hEH J)
    rw [Measure.prod_prod]
    have hmass : QH (C J) = Q (C J) := by
      change (Q.map (fun (z : Path) t => z (min t (H J)))) (C J) = Q (C J)
      rw [Measure.map_apply (measurable_pi_lambda _ fun t => measurable_pi_apply (min t (H J))) (hCm J)]
      congr 1
      ext z
      exact hclamp J z
    rwa [hmass] at heq
  let U (J : Fin k → Bool) : Set Omega :=
    {w | (fun t => Y (min t (H J)) w) ∈ C J ∧ T w ∈ E J}
  let W (J : Fin k → Bool) : Set (Path × NNReal) := C J ×ˢ E J
  have hUm (J : Fin k → Bool) : MeasurableSet (U J) := by
    have hm : Measurable (fun w t => Y (min t (H J)) w) :=
      measurable_pi_lambda _ fun t => (hY _).mono (hFm _) le_rfl
    exact (hm (hCm J)).inter (hT (hEm J))
  have hEdisj : Pairwise (fun J K => Disjoint (E J) (E K)) := by
    intro J K hne
    rw [Set.disjoint_left]
    intro r hj hk
    apply hne
    funext i
    have he := (hj.2.2 i).symm.trans (hk.2.2 i)
    cases hJ : J i <;> cases hK : K i <;> simp_all
  have hUdisj : Pairwise (fun J K => Disjoint (U J) (U K)) := by
    intro J K hne
    rw [Set.disjoint_left]
    intro w hj hk
    exact Set.disjoint_left.mp (hEdisj hne) hj.2 hk.2
  have hWdisj : Pairwise (fun J K => Disjoint (W J) (W K)) := by
    intro J K hne
    rw [Set.disjoint_left]
    intro z hj hk
    exact Set.disjoint_left.mp (hEdisj hne) hj.2 hk.2
  let D : Set Omega := {w | T w ∈ B ∧ ∀ i, (if times i < T w then
    e (Y (times i) w) else (⊤,⊤)) ∈ A i}
  let G : Set (Path × NNReal) := {z | z.2 ∈ B ∧ ∀ i, (if times i < z.2 then
    e (z.1 (times i)) else (⊤,⊤)) ∈ A i}
  have hD : D ∩ {w | 0 < T w} = ⋃ J, U J := by
    ext w
    simp only [mem_inter_iff,mem_iUnion]
    constructor
    · rintro ⟨hw,h0⟩
      let J : Fin k → Bool := fun i => decide (times i < T w)
      refine ⟨J,?_,hw.1,h0,fun i => by simp [J]⟩
      apply (hclamp J (fun t => Y t w)).mpr
      intro i
      by_cases hi : times i < T w <;> simpa [J,hi] using hw.2 i
    · rintro ⟨J,hc,he⟩
      refine ⟨⟨he.1,fun i => ?_⟩,he.2.1⟩
      have hh := (hclamp J (fun t => Y t w)).mp hc i
      by_cases hi : times i < T w
      · simpa [hi,(he.2.2 i).mp hi] using hh
      · have hj : ¬ J i = true := fun h => hi ((he.2.2 i).mpr h)
        simpa [hi,hj] using hh
  have hG : G ∩ {z | 0 < z.2} = ⋃ J, W J := by
    ext z
    simp only [mem_inter_iff,mem_iUnion]
    constructor
    · rintro ⟨hz,h0⟩
      let J : Fin k → Bool := fun i => decide (times i < z.2)
      refine ⟨J,?_,hz.1,h0,fun i => by simp [J]⟩
      intro i
      by_cases hi : times i < z.2 <;> simpa [J,hi] using hz.2 i
    · rintro ⟨J,hc,he⟩
      refine ⟨⟨he.1,fun i => ?_⟩,he.2.1⟩
      have hh := hc i
      by_cases hi : times i < z.2
      · simpa [hi,(he.2.2 i).mp hi] using hh
      · have hj : ¬ J i = true := fun h => hi ((he.2.2 i).mpr h)
        simpa [hi,hj] using hh
  have hV0 : ∀ᵐ r ∂V, 0 < r :=
    (ae_map_iff hT.aemeasurable measurableSet_Ioi).mpr hT0
  have hQ0 : ∀ᵐ z ∂Q.prod V, 0 < z.2 := by
    apply (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact hV0
  change P D = (Q.prod V) G
  calc
    P D = P (D ∩ {w | 0 < T w}) := by
      apply measure_congr
      filter_upwards [hT0] with w hw
      apply propext
      change w ∈ D ↔ w ∈ D ∩ {w | 0 < T w}
      simp [hw]
    _ = ∑' J, P (U J) := by rw [hD,measure_iUnion hUdisj hUm]
    _ = ∑' J, (Q.prod V) (W J) := tsum_congr hpart
    _ = (Q.prod V) (G ∩ {z | 0 < z.2}) := by
      rw [hG,measure_iUnion hWdisj (fun J => (hCm J).prod (hEm J))]
    _ = (Q.prod V) G := by
      apply measure_congr
      filter_upwards [hQ0] with z hz
      apply propext
      change z ∈ G ∩ {z | 0 < z.2} ↔ z ∈ G
      exact ⟨fun h => h.1,fun h => ⟨h,hz⟩⟩

-- Prove2me | solution 1 for jointPrefixLawSelectedByFiniteClockChoiceV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:59:45.771426+00:00
-- url     : https://prove2.me/submissions/71a8c7e9-ae34-4d13-b643-0b7f96a68da1

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function
set_option autoImplicit false

private theorem jointLawTransfersThroughCountableObservableSectionChoiceV9
    {Ω Ω' Z V I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [MeasurableSpace V] [Countable I]
    (P : Measure Ω) (Q : Measure Ω')
    (X : Ω → Z) (Y : Ω' → Z) (hX : Measurable X) (hY : Measurable Y)
    (A : I → Ω → V) (B : I → Ω' → V) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i))
    (r : Z → I) (hr : ∀ i, MeasurableSet {z | r z = i})
    (S : I → Set Z)
    (hPosP : ∀ᵐ w ∂P, X w ∈ S (r (X w)))
    (hPosQ : ∀ᵐ w ∂Q, Y w ∈ S (r (Y w)))
    (hLaw : ∀ i, Measure.map (fun w => (X w,A i w)) (P.restrict (X ⁻¹' S i)) =
      Measure.map (fun w => (Y w,B i w)) (Q.restrict (Y ⁻¹' S i))) :
    Measure.map (fun w => (X w,A (r (X w)) w)) P =
      Measure.map (fun w => (Y w,B (r (Y w)) w)) Q := by
  classical
  let D {W : Type} (F : W → Z) (K : I → W → V) (T : Set (Z × V)) (i : I) : Set W :=
    (fun w => (F w,K i w)) ⁻¹' (T ∩ {z | r z.1 = i})
  have hDeq {W : Type} (F : W → Z) (K : I → W → V) (T : Set (Z × V)) :
      (fun w => (F w,K (r (F w)) w)) ⁻¹' T = ⋃ i, D F K T i := by
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨r (F w),hw,rfl⟩
    · intro hw
      obtain ⟨i,hT,hi⟩ := Set.mem_iUnion.mp hw
      change r (F w) = i at hi
      change (F w,K (r (F w)) w) ∈ T
      rwa [hi]
  have hmD {W : Type} [MeasurableSpace W] (F : W → Z) (K : I → W → V)
      (hF : Measurable F) (hK : ∀ i, Measurable (K i))
      (T : Set (Z × V)) (hT : MeasurableSet T) (i : I) : MeasurableSet (D F K T i) :=
    (hF.prodMk (hK i)) (hT.inter (measurable_fst (hr i)))
  have hm {W : Type} [MeasurableSpace W] (F : W → Z) (K : I → W → V)
      (hF : Measurable F) (hK : ∀ i, Measurable (K i)) :
      Measurable (fun w => (F w,K (r (F w)) w)) := by
    intro T hT
    rw [hDeq]
    exact MeasurableSet.iUnion (hmD F K hF hK T hT)
  have hd {W : Type} (F : W → Z) (K : I → W → V) (T : Set (Z × V)) :
      Pairwise (fun i j => Disjoint (D F K T i) (D F K T j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro w ⟨_,hi⟩ ⟨_,hj⟩
    exact hij (hi.symm.trans hj)
  ext T hT
  rw [Measure.map_apply (hm X A hX hA) hT,Measure.map_apply (hm Y B hY hB) hT,
    hDeq X A T,hDeq Y B T,measure_iUnion (hd X A T) (hmD X A hX hA T hT),
    measure_iUnion (hd Y B T) (hmD Y B hY hB T hT)]
  apply tsum_congr
  intro i
  have hh := congrArg (fun μ : Measure (Z × V) => μ (T ∩ {z | r z.1 = i})) (hLaw i)
  have hT' : MeasurableSet (T ∩ {z | r z.1 = i}) := hT.inter (measurable_fst (hr i))
  change (Measure.map (fun w => (X w,A i w)) (P.restrict (X ⁻¹' S i))) (T ∩ {z | r z.1 = i}) =
    (Measure.map (fun w => (Y w,B i w)) (Q.restrict (Y ⁻¹' S i))) (T ∩ {z | r z.1 = i}) at hh
  rw [Measure.map_apply (hX.prodMk (hA i)) hT',Measure.map_apply (hY.prodMk (hB i)) hT',
    Measure.restrict_apply ((hX.prodMk (hA i)) hT'),Measure.restrict_apply ((hY.prodMk (hB i)) hT')] at hh
  change P (D X A T i ∩ X ⁻¹' S i) = Q (D Y B T i ∩ Y ⁻¹' S i) at hh
  have h1 : P (D X A T i ∩ X ⁻¹' S i) = P (D X A T i) := by
    apply measure_congr
    filter_upwards [hPosP] with w hw
    apply propext
    refine ⟨And.left,fun hD => ⟨hD,?_⟩⟩
    have hi : r (X w) = i := hD.2
    exact hi ▸ hw
  have h2 : Q (D Y B T i ∩ Y ⁻¹' S i) = Q (D Y B T i) := by
    apply measure_congr
    filter_upwards [hPosQ] with w hw
    apply propext
    refine ⟨And.left,fun hD => ⟨hD,?_⟩⟩
    have hi : r (Y w) = i := hD.2
    exact hi ▸ hw
  rwa [h1,h2] at hh
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' E Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace Z]
    (P : Measure Ω) (Q : Measure Ω')
    (L : Ω → WithTop NNReal) (L' : Ω' → WithTop NNReal)
    (X : Ω → Z) (X' : Ω' → Z)
    (N : Ω → Measure (NNReal × E)) (N' : Ω' → Measure (NNReal × E))
    (hL : Measurable L) (hL' : Measurable L') (hX : Measurable X) (hX' : Measurable X')
    (hN : Measurable N) (hN' : Measurable N')
    (hPpos : ∀ᵐ w ∂P, 0 < L w) (hQpos : ∀ᵐ w ∂Q, 0 < L' w)
    (r : WithTop NNReal → NNReal) (hr : Measurable r) (hFin : (Set.range r).Finite)
    (hBelow : ∀ l, 0 < l → (r l : WithTop NNReal) < l)
    (hPrefix : ∀ s : NNReal,
      Measure.map (fun w => ((L w,X w),(N w).restrict {a | a.1 ≤ s}))
        (P.restrict {w | (s : WithTop NNReal) < L w}) =
      Measure.map (fun w => ((L' w,X' w),(N' w).restrict {a | a.1 ≤ s}))
        (Q.restrict {w | (s : WithTop NNReal) < L' w})) :
    Measure.map (fun w => ((L w,X w),(N w).restrict {a | a.1 ≤ r (L w)})) P =
      Measure.map (fun w => ((L' w,X' w),(N' w).restrict {a | a.1 ≤ r (L' w)})) Q := by
  classical
  let T := Set.range r
  letI : Fintype T := hFin.fintype
  let E' := NNReal × E
  let Z' := WithTop NNReal × Z
  let F : Ω → Z' := fun w => (L w,X w)
  let G : Ω' → Z' := fun w => (L' w,X' w)
  have hF : Measurable F := hL.prodMk hX
  have hG : Measurable G := hL'.prodMk hX'
  let idx (z : Z') : T := ⟨r z.1,Set.mem_range_self z.1⟩
  have hidx (j : T) : MeasurableSet {z | idx z = j} := by
    have he : {z | idx z = j} = {z : Z' | r z.1 = j.val} := by
      ext z
      change idx z = j ↔ r z.1 = j.val
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [he]
    exact measurableSet_eq_fun (hr.comp measurable_fst) measurable_const
  let S (a : T) : Set Z' := {z | (a.val : WithTop NNReal) < z.1}
  have hPos : ∀ᵐ w ∂P, F w ∈ S (idx (F w)) := by
    filter_upwards [hPpos] with w hw
    exact hBelow (L w) hw
  have hPos' : ∀ᵐ w ∂Q, G w ∈ S (idx (G w)) := by
    filter_upwards [hQpos] with w hw
    exact hBelow (L' w) hw
  let pre {W : Type} (M : W → Measure E') (s : T) (w : W) := (M w).restrict {a | a.1 ≤ s.val}
  have hPre {W : Type} [MeasurableSpace W] (M : W → Measure E') (hM : Measurable M) (s : T) :
      Measurable (pre M s) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simpa only [pre,Measure.restrict_apply hB,Function.comp_def] using
      (Measure.measurable_coe (hB.inter (measurableSet_le measurable_fst measurable_const))).comp hM
  have h := jointLawTransfersThroughCountableObservableSectionChoiceV9 P Q F G hF hG
    (pre N) (pre N') (hPre N hN) (hPre N' hN') idx hidx S hPos hPos'
    (fun s => hPrefix s.val)
  exact h

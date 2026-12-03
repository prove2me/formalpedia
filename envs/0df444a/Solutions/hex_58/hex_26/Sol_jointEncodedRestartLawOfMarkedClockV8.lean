-- Prove2me | solution 1 for jointEncodedRestartLawOfMarkedClockV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:49:57.180158+00:00
-- url     : https://prove2.me/submissions/0ba0adea-1aa7-4f96-885b-df54291d6d45

import Mathlib.Probability.Independence.Process.Basic
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Mathlib.Probability.Independence.InfinitePi
import Theorems.hex_8e.hex_99.Thm_markedCrossingResidualFactorsFromRestartDataV8
import Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
private theorem measurableIndexForDisjointCrossingEventsV8
    {Ω : Type} [MeasurableSpace Ω]
    (D : Nat → Set Ω) (hD : ∀ n, MeasurableSet (D n))
    (hDisj : Pairwise (fun n m => Disjoint (D n) (D m))) :
    ∃ N : Ω → Nat, Measurable N ∧ ∀ n w, w ∈ D n → N w = n := by
  classical
  let N (w : Ω) : Nat := if h : ∃ n, w ∈ D n then Nat.find h else 0
  have hEq (n : Nat) (w : Ω) (hw : w ∈ D n) : N w = n := by
    have he : ∃ n, w ∈ D n := ⟨n,hw⟩
    change (if h : ∃ n, w ∈ D n then Nat.find h else 0) = n
    rw [dif_pos he]
    by_contra hn
    exact Set.disjoint_left.mp (hDisj hn) (Nat.find_spec he) hw
  refine ⟨N,?_ ,hEq⟩
  apply measurable_to_countable'
  intro n
  by_cases hzero : n = 0
  · subst n
    have hu : N ⁻¹' {0} = D 0 ∪ (⋃ i, D i)ᶜ := by
      ext w
      change N w = 0 ↔ (w ∈ D 0 ∨ w ∉ ⋃ i, D i)
      constructor
      · intro hn
        by_cases he : ∃ i, w ∈ D i
        · obtain ⟨i,hi⟩ := he
          left
          rwa [show i = 0 from (hEq i w hi).symm.trans hn] at hi
        · exact Or.inr (fun hw => he (Set.mem_iUnion.mp hw))
      · rintro (hw|hw)
        · exact hEq 0 w hw
        · have he : ¬ ∃ i, w ∈ D i := fun hi => hw (Set.mem_iUnion.mpr hi)
          simp [N,he]
    rw [hu]
    exact (hD 0).union (MeasurableSet.iUnion hD).compl
  · have he : N ⁻¹' {n} = D n := by
      ext w
      change N w = n ↔ w ∈ D n
      constructor
      · intro hn
        by_cases hw : ∃ i, w ∈ D i
        · have heq := hEq (Nat.find hw) w (Nat.find_spec hw)
          exact (heq.symm.trans hn) ▸ Nat.find_spec hw
        · exact False.elim (hzero (hn.symm.trans (dif_neg hw)))
      · exact hEq n w
    rw [he]
    exact hD n


private theorem iidPrefixIndependentOfRemainingStreamV8
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → A) (hM : ∀ j, Measurable (M j)) (hi : iIndepFun M P)
    (n : Nat) :
    IndepFun (fun w (j : Fin n) => M j.val w) (fun w (j : Nat) => M (n+j) w) P := by
  classical
  let a (w : Ω) (j : Fin n) := M j.val w
  have ha : Measurable a := measurable_pi_lambda _ (fun j => hM j.val)
  apply IndepFun.indepFun_process ha (fun j : Nat => hM (n+j))
  intro I
  let S := Finset.range n
  let T : Finset Nat := I.image (fun j => n+j)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hiT
    exact (Finset.mem_range.mp hiS).not_ge (by omega)
  have h := iIndepFun.indepFun_finset S T hST hi hM
  let proj (f : S → A) (i : Fin n) := f ⟨i.val,Finset.mem_range.mpr i.isLt⟩
  let inc (i : I) : T := ⟨n+i.val,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  let tail (f : T → A) (i : I) := f (inc i)
  exact h.comp (measurable_pi_lambda _ (fun i : Fin n => measurable_pi_apply
    (⟨i.val,Finset.mem_range.mpr i.isLt⟩ : S))) (measurable_pi_lambda _ (fun i : I => measurable_pi_apply (inc i)))

private theorem iidPrefixAndRemainingCommonLawV8
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → A) (hM : ∀ j, Measurable (M j)) (hi : iIndepFun M P)
    (ν : Measure A) (hν : ∀ j, Measure.map (M j) P = ν) :
    ∀ n : Nat, IndepFun (fun w (j : Fin n) => M j.val w) (fun w (j : Nat) => M (n+j) w) P ∧
      Measure.map (fun w (j : Nat) => M (n+j) w) P = Measure.map (fun w (j : Nat) => M j w) P := by
  intro n
  refine ⟨iidPrefixIndependentOfRemainingStreamV8 P M hM hi n,?_⟩
  have hshift : iIndepFun (fun j => M (n+j)) P :=
    hi.precomp (show Function.Injective (fun j : Nat => n+j) from fun _ _ h => Nat.add_left_cancel h)
  rw [hshift.map_fun_eq_infinitePi_map (fun j => hM (n+j)),hi.map_fun_eq_infinitePi_map hM]
  simp only [hν]

private theorem iidPrefixTailWithCommonPackedLawV8
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → A) (hM : ∀ j, Measurable (M j)) (hi : iIndepFun M P)
    (ν : Measure A) (hν : ∀ j, Measure.map (M j) P = ν) (a₀ : A) :
    ∀ n : Nat, IndepFun (fun w (j : Nat) => if j < n then M j w else a₀) (fun w (j : Nat) => M (n+j) w) P ∧
      Measure.map (fun w (j : Nat) => M (n+j) w) P = Measure.map (fun w (j : Nat) => M j w) P := by
  intro n
  obtain ⟨hp,ht⟩ := iidPrefixAndRemainingCommonLawV8 P M hM hi ν hν n
  let extend (a : Fin n → A) (j : Nat) := if hj : j < n then a ⟨j,hj⟩ else a₀
  have he : Measurable extend := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j < n
    · simpa only [extend,dif_pos hj] using (measurable_pi_apply (⟨j,hj⟩ : Fin n))
    · simpa only [extend,dif_neg hj] using (measurable_const : Measurable (fun _ : Fin n → A => a₀))
  refine ⟨?_,ht⟩
  have h := hp.comp he measurable_id
  convert h using 1
  · funext w j
    by_cases hj : j < n <;> simp [hj,extend,Function.comp_def]
  · rfl


theorem solution
    {Ω I E Y : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < M n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (live : Nat → Set (I → E)) (hLive : ∀ n, MeasurableSet (live n))
    (shift : Nat → (I → E) → Y) (hShift : ∀ n, Measurable (shift n))
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (hLaw : ∀ n, Measure.map (shift n ∘ fun w t => X t w)
        (P.restrict ((fun w t => X t w) ⁻¹' live n)) =
      (P ((fun w t => X t w) ⁻¹' live n)) • μ)
    (s : NNReal) :
    let D (n : Nat) : Set Ω := {w | (fun t => X t w) ∈ live n ∧
      (∑ j ∈ Finset.range n, M j w) ≤ s ∧ s < (∑ j ∈ Finset.range (n+1), M j w)}
    ∃ encode : Ω → NNReal × (Y × (Nat → NNReal)), Measurable encode ∧
      (∀ n w, w ∈ D n → encode w =
        ((∑ j ∈ Finset.range (n+1), M j w)-s,shift n (fun t => X t w),fun j => M (n+1+j) w)) ∧
      Measure.map encode (P.restrict (⋃ n, D n)) =
        (P (⋃ n, D n)) • (ν.prod (μ.prod (Measure.map (fun w j => M j w) P))) := by
  dsimp only
  let path (w : Ω) := fun t => X t w
  let cum (n : Nat) (w : Ω) := ∑ j ∈ Finset.range n, M j w
  let D (n : Nat) : Set Ω := {w | path w ∈ live n ∧ cum n w ≤ s ∧ s < cum (n+1) w}
  let mask (n : Nat) (w : Ω) := fun j => if j < n+1 then M j w else (0 : NNReal)
  let tail (n : Nat) (w : Ω) := fun j => M (n+1+j) w
  have hp : Measurable path := measurable_pi_lambda _ hX
  have hc (n : Nat) : Measurable (cum n) := Finset.measurable_sum _ (fun j _ => hM j)
  have hD (n : Nat) : MeasurableSet (D n) := (hp (hLive n)).inter
    ((measurableSet_le (hc n) measurable_const).inter (measurableSet_lt (α := NNReal) measurable_const (hc _) ))
  have hCum (w : Ω) : Monotone (fun n => cum n w) := by
    apply monotone_nat_of_le_succ
    intro n
    change (∑ j ∈ Finset.range n, M j w) ≤ ∑ j ∈ Finset.range (n+1), M j w
    rw [Finset.sum_range_succ]
    exact le_self_add
  have hDisj : Pairwise (fun n m => Disjoint (D n) (D m)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hi hj
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (hi.2.2.trans_le ((hCum w (Nat.succ_le_of_lt hij)).trans hj.2.1)).false
    · exact (hj.2.2.trans_le ((hCum w (Nat.succ_le_of_lt hji)).trans hi.2.1)).false
  obtain ⟨N,hN,hEq⟩ := measurableIndexForDisjointCrossingEventsV8 D hD hDisj
  let r (n : Nat) (w : Ω) := cum (n+1) w-s
  let rest (n : Nat) (w : Ω) := (shift n (path w),tail n w)
  let res (w : Ω) := r (N w) w
  let next (w : Ω) := rest (N w) w
  have hr (n : Nat) : Measurable (r n) := (hc _).sub_const s
  have htail (n : Nat) : Measurable (tail n) := measurable_pi_lambda _ (fun j => hM (n+1+j))
  have hrest (n : Nat) : Measurable (rest n) := ((hShift n).comp hp).prodMk (htail n)
  have hres : Measurable res :=
    Kyprianou.Ch03.strongMarkovCountableFibreMeasurableV1 N (Set.to_countable _)
      (fun n => hN (measurableSet_singleton n)) r hr
  have hnext : Measurable next :=
    Kyprianou.Ch03.strongMarkovCountableFibreMeasurableV1 N (Set.to_countable _)
      (fun n => hN (measurableSet_singleton n)) rest hrest
  refine ⟨fun w => (res w,next w),hres.prodMk hnext,?_,?_⟩
  · intro n w hw
    have h := hEq n w hw
    simp only [res,next,h,r,rest,cum,path,tail]
  · let S₁ (n : Nat) : Set ((Nat → NNReal) × (I → E)) := Prod.snd ⁻¹' live n
    have hS₁ (n : Nat) : MeasurableSet (S₁ n) := measurable_snd (hLive n)
    let decode (n : Nat) (z : (Nat → NNReal) × (I → E)) :=
      (shift n z.2,fun j => z.1 (n+1+j))
    have hDecode (n : Nat) : Measurable (decode n) := ((hShift n).comp measurable_snd).prodMk
      (measurable_pi_lambda _ (fun j => (measurable_pi_apply (n+1+j)).comp measurable_fst))
    have hResLaw := markedCrossingResidualFactorsFromRestartDataV8 P M X hM hX hIID hPath ν hν rate hExp
      S₁ hS₁ s res hres next hnext decode hDecode
      (fun n w h₁ h₂ h₃ => by
        change path w ∈ live n at h₁
        have he := hEq n w (show w ∈ D n from ⟨h₁,h₂,h₃⟩)
        simp only [res,he,r,cum])
      (fun n w h₁ h₂ h₃ => by
        change path w ∈ live n at h₁
        have he := hEq n w (show w ∈ D n from ⟨h₁,h₂,h₃⟩)
        change rest (N w) w = _
        rw [he]
        change (shift n (path w), tail n w) =
          (shift n (path w), fun j => if n+1+j = n then 0 else M (n+1+j) w)
        have heq : tail n w = (fun j => if n+1+j = n then 0 else M (n+1+j) w) := by
          funext j
          have hne : n+1+j ≠ n := by omega
          simp only [tail,if_neg hne]
        rw [heq])
    change Measure.map (fun w => (res w,next w)) (P.restrict (⋃ n, D n)) =
      ν.prod (Measure.map next (P.restrict (⋃ n, D n))) at hResLaw
    let pre (n : Nat) (m : Nat → NNReal) := ∑ j ∈ Finset.range n, m j
    have hpre (n : Nat) : Measurable (pre n) := Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
    let S₂ (n : Nat) : Set (Nat → NNReal) := {m | pre n m ≤ s ∧ s < pre (n+1) m}
    have hS₂ (n : Nat) : MeasurableSet (S₂ n) :=
      (measurableSet_le (hpre n) measurable_const).inter (measurableSet_lt (α := NNReal) measurable_const (hpre _))
    have hmask (n : Nat) : Measurable (mask n) := by
      apply measurable_pi_lambda
      intro j
      by_cases hj : j < n+1
      · simpa only [mask,if_pos hj] using hM j
      · simpa only [mask,if_neg hj] using (measurable_const : Measurable (fun _ : Ω => (0 : NNReal)))
    have hMasks (n k : Nat) (hk : k ≤ n+1) (w : Ω) : pre k (mask n w) = cum k w := by
      apply Finset.sum_congr rfl
      intro j hj
      change (if j < n+1 then M j w else 0) = M j w
      exact if_pos ((Finset.mem_range.mp hj).trans_le hk)
    have hDeq (n : Nat) : mask n ⁻¹' S₂ n ∩ path ⁻¹' live n = D n := by
      ext w
      change (pre n (mask n w) ≤ s ∧ s < pre (n+1) (mask n w)) ∧ path w ∈ live n ↔
        path w ∈ live n ∧ cum n w ≤ s ∧ s < cum (n+1) w
      rw [hMasks n n (Nat.le_succ n),hMasks n (n+1) le_rfl]
      exact and_comm
    let νstream := Measure.map (fun w j => M j w) P
    letI : IsProbabilityMeasure νstream := Measure.isProbabilityMeasure_map
      (measurable_pi_lambda _ hM).aemeasurable
    have hIIDtail (n : Nat) := iidPrefixTailWithCommonPackedLawV8 P M hM hIID ν hν 0 (n+1)
    have hJoint (n : Nat) : IndepFun (fun w => (mask n w,tail n w)) path P := by
      let f (m : Nat → NNReal) := ((fun j => if j < n+1 then m j else (0 : NNReal)),fun j => m (n+1+j))
      have hf : Measurable f := by
        apply Measurable.prodMk _ (measurable_pi_lambda _ (fun j => measurable_pi_apply _))
        apply measurable_pi_lambda
        intro j
        by_cases hj : j < n+1
        · simpa only [hj,if_true] using (measurable_pi_apply j : Measurable (fun m : Nat → NNReal => m j))
        · simpa only [hj,if_false] using (measurable_const : Measurable (fun _ : Nat → NNReal => (0 : NNReal)))
      exact hPath.comp hf measurable_id
    have hNextLaw := commonJointRestartLawOnMarkedCrossingsV8 P mask tail path shift hmask htail hp hShift
      (fun n => (hIIDtail n).1) hJoint S₂ hS₂ live hLive μ νstream
      (fun n => (hIIDtail n).2) hLaw
      (fun n m hnm => by simpa only [hDeq] using hDisj hnm)
      next hnext (fun n w h₁ h₂ => by
        have hw : w ∈ mask n ⁻¹' S₂ n ∩ path ⁻¹' live n := ⟨h₁,h₂⟩
        have he := hEq n w ((hDeq n).le hw)
        exact congrArg (fun i : Nat => rest i w) he)
    dsimp only at hNextLaw
    rw [show (⋃ n, mask n ⁻¹' S₂ n ∩ path ⁻¹' live n) = ⋃ n, D n by simp only [hDeq]] at hNextLaw
    rw [hResLaw,hNextLaw,Measure.prod_smul_right]


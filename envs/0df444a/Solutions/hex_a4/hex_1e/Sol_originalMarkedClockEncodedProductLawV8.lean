-- Prove2me | solution 1 for originalMarkedClockEncodedProductLawV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:49:46.500889+00:00
-- url     : https://prove2.me/submissions/821df22e-db86-44de-89f8-d0ab9a81d962

import Theorems.hex_75.hex_35.Thm_freshMarkIndependentOfAllOtherMarksAndPathV8
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
open scoped NNReal ENNReal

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
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν) :
    Measure.map (fun w => (M 0 w,(fun t => X t w),fun j => M (1+j) w)) P =
      ν.prod ((Measure.map (fun w t => X t w) P).prod (Measure.map (fun w j => M j w) P)) := by
  let path (w : Ω) := fun t => X t w
  let tail (w : Ω) := fun j => M (1+j) w
  have hp : Measurable path := measurable_pi_lambda _ hX
  have ht : Measurable tail := measurable_pi_lambda _ (fun j => hM (1+j))
  have hunused : IndepFun path tail P :=
    hPath.symm.comp measurable_id (measurable_pi_lambda _ (fun j => measurable_pi_apply (1+j)))
  have h₁ : Measure.map (fun w => (path w,tail w)) P =
      (Measure.map path P).prod (Measure.map tail P) :=
    hunused.map_prod_eq_prod_map_map hp.aemeasurable ht.aemeasurable
  let K := {j : Nat // j ≠ 0}
  let re (z : (K → NNReal) × (I → E)) := (z.2,fun j => z.1 ⟨1+j,by omega⟩)
  have hre : Measurable re := measurable_snd.prodMk (measurable_pi_lambda _
    (fun j => (measurable_pi_apply (⟨1+j,by omega⟩ : K)).comp measurable_fst))
  have hzero : IndepFun (M 0) (fun w => (path w,tail w)) P :=
    ((freshMarkIndependentOfAllOtherMarksAndPathV8 P M X hM hX hIID hPath 0).comp
      hre measurable_id).symm
  have h₀ := hzero.map_prod_eq_prod_map_map (hM 0).aemeasurable (hp.prodMk ht).aemeasurable
  rw [h₁,hν 0,(iidPrefixAndRemainingCommonLawV8 P M hM hIID ν hν 1).2] at h₀
  exact h₀


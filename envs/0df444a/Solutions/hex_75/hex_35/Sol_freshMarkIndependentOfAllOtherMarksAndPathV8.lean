-- Prove2me | solution 1 for freshMarkIndependentOfAllOtherMarksAndPathV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:16:45.068299+00:00
-- url     : https://prove2.me/submissions/6fa0aa19-62e7-4d71-b2c8-c654f6a76d63

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory MeasurableSpace Set
set_option autoImplicit false
open scoped NNReal ENNReal

private theorem independentMarkRegroupWithIndependentPathV8
    {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → A) (b : Ω → B) (c : Ω → C)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hab : a ⟂ᵢ[P] b) (hjoint : (fun w => (a w,b w)) ⟂ᵢ[P] c) :
    (fun w => (a w,c w)) ⟂ᵢ[P] b := by
  let U (w : Ω) := (a w,c w)
  let H : Set (Set (A × C)) := Set.image2 (fun s t => s ×ˢ t)
    {s : Set A | MeasurableSet s} {t : Set C | MeasurableSet t}
  let J : Set (Set B) := {s | MeasurableSet s}
  let H' : Set (Set Ω) := Set.preimage U '' H
  let J' : Set (Set Ω) := Set.preimage b '' J
  have hU : Measurable U := ha.prodMk hc
  have hH : IsPiSystem H' := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ huv
    refine ⟨u ∩ v, (show IsPiSystem H from isPiSystem_prod) _ hu _ hv ?_,rfl⟩
    obtain ⟨w,hw⟩ := huv
    exact ⟨U w,hw⟩
  have hJ : IsPiSystem J' := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ _
    exact ⟨u ∩ v, MeasurableSet.inter hu hv,rfl⟩
  have hGenH : (inferInstance : MeasurableSpace (A × C)).comap U = generateFrom H' := by
    rw [← comap_generateFrom]
    congr 1
    exact generateFrom_prod.symm
  have hGenJ : (inferInstance : MeasurableSpace B).comap b = generateFrom J' := by
    rw [← comap_generateFrom]
    congr 1
    exact generateFrom_measurableSet.symm
  have hI : IndepSets H' J' P := by
    simp only [IndepSets,Kernel.IndepSets,ae_dirac_eq,Filter.eventually_pure,Kernel.const_apply]
    rintro _ _ ⟨_,⟨S,hS,T,hT,rfl⟩,rfl⟩ ⟨V,hV,rfl⟩
    have he : U ⁻¹' (S ×ˢ T) ∩ b ⁻¹' V =
        ((fun w => (a w,b w)) ⁻¹' (S ×ˢ V)) ∩ c ⁻¹' T := by
      ext w
      change (a w ∈ S ∧ c w ∈ T) ∧ b w ∈ V ↔ (a w ∈ S ∧ b w ∈ V) ∧ c w ∈ T
      tauto
    rw [he,hjoint.measure_inter_preimage_eq_mul (S ×ˢ V) T (hS.prod hV) hT]
    have hag := (hjoint.comp measurable_fst measurable_id).measure_inter_preimage_eq_mul S T hS hT
    have hU' : P (U ⁻¹' (S ×ˢ T)) = P (a ⁻¹' S) * P (c ⁻¹' T) := hag
    have hab' : P ((fun w => (a w,b w)) ⁻¹' (S ×ˢ V)) = P (a ⁻¹' S) * P (b ⁻¹' V) :=
      hab.measure_inter_preimage_eq_mul S V hS hV
    rw [hU',hab']
    ac_rfl
  exact hI.indep hU.comap_le hb.comap_le hH hJ hGenH hGenJ

private theorem freshMarkIndependentOfSelectedMarksAndPathV8
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (J : Finset Nat) (n : Nat) (hn : n ∉ J) :
    IndepFun (fun w => ((fun j : J => M j.val w), (fun t => X t w))) (M n) P := by
  classical
  let a (w : Ω) := fun j : J => M j.val w
  let c (w : Ω) := fun t => X t w
  have ha : Measurable a := measurable_pi_lambda _ (fun j => hM j.val)
  have hc : Measurable c := measurable_pi_lambda _ hX
  have hj : Disjoint J ({n} : Finset Nat) := by
    simpa [Finset.disjoint_singleton_right] using hn
  have hh := iIndepFun.indepFun_finset J ({n} : Finset Nat) hj hIID hM
  have hnEval : Measurable (fun f : ({n} : Finset Nat) → NNReal => f ⟨n,Finset.mem_singleton_self n⟩) :=
    measurable_pi_apply _
  have hi : IndepFun a (M n) P := hh.comp measurable_id hnEval
  let proj (f : Nat → NNReal) := ((fun j : J => f j.val), f n)
  have hm : Measurable proj :=
    (measurable_pi_lambda _ (fun j : J => measurable_pi_apply j.val)).prodMk (measurable_pi_apply n)
  have hJoint : IndepFun (fun w => (a w,M n w)) c P := hPath.comp hm measurable_id
  exact independentMarkRegroupWithIndependentPathV8 P a (M n) c ha (hM n) hc hi hJoint

theorem solution
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (n : Nat) :
    IndepFun (fun w => ((fun j : {j : Nat // j ≠ n} => M j.val w), (fun t => X t w))) (M n) P := by
  classical
  let K := {j : Nat // j ≠ n}
  let a (w : Ω) := fun j : K => M j.val w
  let c (w : Ω) := fun t => X t w
  have ha : Measurable a := measurable_pi_lambda _ (fun j => hM j.val)
  have hc : Measurable c := measurable_pi_lambda _ hX
  have hi : IndepFun a (M n) P := by
    apply IndepFun.process_indepFun (fun j : K => hM j.val) (hM n)
    intro S
    let J : Finset Nat := S.image (fun j : K => j.val)
    have hn : n ∉ J := by
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact j.property hj
    let incl (j : S) : J := ⟨j.val.val,Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩⟩
    let f (g : (J → NNReal) × (I → E)) (j : S) : NNReal := g.1 (incl j)
    have hf : Measurable f := measurable_pi_lambda _ (fun j =>
      (measurable_pi_apply (incl j)).comp measurable_fst)
    exact (freshMarkIndependentOfSelectedMarksAndPathV8 P M X hM hX hIID hPath J n hn).comp hf measurable_id
  let proj (f : Nat → NNReal) := ((fun j : K => f j.val), f n)
  have hm : Measurable proj :=
    (measurable_pi_lambda _ (fun j : K => measurable_pi_apply j.val)).prodMk (measurable_pi_apply n)
  have hJoint : IndepFun (fun w => (a w,M n w)) c P := hPath.comp hm measurable_id
  exact independentMarkRegroupWithIndependentPathV8 P a (M n) c ha (hM n) hc hi hJoint


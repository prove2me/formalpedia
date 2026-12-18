-- Prove2me | solution 1 for CalibMechDesign.liftAtPrior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:52:53.801556+00:00
-- url     : https://prove2.me/submissions/a5022d8e-132e-4a91-b317-348c595b056f

import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private theorem playMass {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (r : Rec Θ M A) :
    playLaw ρ f a0 φ st (t+1) {(s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} =
      playLaw ρ f a0 φ st t {(s,h)} * stepLaw f a0 φ st t (s,h) {r} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype]
  rw [sum_eq_single (s,h)]
  · rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = {r} := by
      ext r'; simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,true_and]
      constructor
      · intro eq; simpa using congrFun eq (Fin.last t)
      · rintro rfl; rfl
    rw [he,mul_comm]
  · rintro ⟨s',h'⟩ _ hn
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s',Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r' hr
      change (s', Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r') = (s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r) at hr
      have he := congrArg (fun x : S × (Fin (t+1) → Rec Θ M A) => (x.1,Fin.init x.2)) hr
      exact hn (by simpa using he)
    simp [he]
  · simp

open Filter Topology
private theorem fiberSum {S H : Type*} [Fintype S] [Fintype H] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace H] [DiscreteMeasurableSpace H] (P : Measure (S × H)) (s : S) (B : H → Prop) [DecidablePred B] :
    P {x | x.1 = s ∧ B x.2} = ∑ h ∈ univ.filter B, P {(s,h)} := by
  classical
  let F := univ.filter B
  have he : {x : S × H | x.1 = s ∧ B x.2} = ((F.image (fun h => (s,h)) : Finset _) : Set _) := by
    ext x; rcases x with ⟨j,h⟩
    simp [F,eq_comm,and_comm]
  rw [he,← sum_measure_singleton,sum_image]
  exact fun _ _ _ _ e => congrArg Prod.snd e

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → ℝ)
    (h : ∃ φ : DynMech Unit Θ A, DynImplements (Measure.dirac ()) f (fun a t _ => payoffAt u p a t)
      a0 φ (fun a t _ => v a t)) :
    ∃ ψ : DynMech Ω Θ A, DynImplements (priorMeasure p) f u a0 ψ (fun a t ω => p ω * v a t) := by
  classical
  obtain ⟨φ,hφ,st,hbr,hl⟩ := h
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let ρ := priorMeasure p
  have hρ : IsProbabilityMeasure ρ := by constructor; simp [ρ,priorMeasure,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hp.1 ω),hp.2]
  have hmass (ω) : ρ {ω} = ENNReal.ofReal (p ω) := by
    simp [ρ,priorMeasure,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite]
  let ψ : DynMech Ω Θ A := ⟨fun t => (φ.κ t).comap (fun x => ((),x.2)) Measurable.of_discrete⟩
  have hψ : ψ.IsMarkov := by intro t; have := hφ t; dsimp [ψ]; infer_instance
  let P (σ) := playLaw ρ f a0 ψ σ
  let Q (σ) := playLaw (Measure.dirac ()) f a0 φ σ
  have hpoint (σ) (T) (ω) (h : Fin T → Rec Θ Θ A) :
      P σ T {(ω,h)} = ENNReal.ofReal (p ω) * Q σ T {((),h)} := by
    induction T with
    | zero =>
      simp [P,Q,playLaw,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        Set.preimage,funext_iff,hmass,Set.setOf_eq_eq_singleton]
    | succ T ih =>
      have e := (Fin.snoc_init_self h).symm
      rw [e,show P σ (T+1) _ = _ from playMass ρ f a0 ψ σ T ω (Fin.init h) (h (Fin.last T)),
        show Q σ (T+1) _ = _ from playMass (Measure.dirac ()) f a0 φ σ T () (Fin.init h) (h (Fin.last T)),ih,mul_assoc]
      rfl
  have hocc (σ) (T) (a t ω) : occupation ρ f a0 ψ σ T a t ω = p ω * occupation (Measure.dirac ()) f a0 φ σ T a t () := by
    unfold occupation
    have he (i : Fin T) : P σ T {x | x.1 = ω ∧ (x.2 i).1 = t ∧ (x.2 i).2.2 = a} =
        ENNReal.ofReal (p ω) * Q σ T {x | x.1 = () ∧ (x.2 i).1 = t ∧ (x.2 i).2.2 = a} := by
      rw [fiberSum (P σ T) ω (fun h => (h i).1 = t ∧ (h i).2.2 = a),
        fiberSum (Q σ T) () (fun h => (h i).1 = t ∧ (h i).2.2 = a),mul_sum]
      exact sum_congr rfl fun h _ => hpoint σ T ω h
    change 1 / (T:ℝ) * (∑ i, (P σ T _).toReal) = _
    simp only [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp.1 ω),← mul_sum]; ring
  have hpay (σ) (hs : σ.IsValid) (T) : avgPayoff ρ f a0 u ψ σ T =
      avgPayoff (Measure.dirac ()) f a0 (fun a t _ => payoffAt u p a t) φ σ T := by
    rw [payoffOccupationIdentity ρ f hf a0 u ψ hψ σ hs,payoffOccupationIdentity (Measure.dirac ()) f hf a0 _ φ hφ σ hs]
    simp only [Fintype.sum_unique,hocc,payoffAt,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro t _; rw [sum_comm]; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro ω _; ring
  refine ⟨ψ,hψ,st,⟨hbr.1,?_⟩,fun a t ω => ?_⟩
  · intro σ hs
    change limsup (fun T => avgPayoff ρ f a0 u ψ σ T) atTop ≤ liminf (fun T => avgPayoff ρ f a0 u ψ st T) atTop
    simp only [hpay σ hs,hpay st hbr.1]; exact hbr.2 σ hs
  · exact ((hl a t ()).const_mul (p ω)).congr fun T => (hocc st T a t ω).symm

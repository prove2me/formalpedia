-- Prove2me | solution 1 for Kyprianou.Ch06.weightedIncrementReversalLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:12:32.745059+00:00
-- url     : https://prove2.me/submissions/8c074c62-b325-41f9-bd41-92103df68541

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.Fin.Rev
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- The finite iid increment law on a count atom is invariant under reversal. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (n : Nat) (W : Omega → Fin n → Real) (hW : Measurable W)
    (h : ∀ B : Fin n → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i, W w i ∈ B i}) = P A * ∏ i, mu (B i))
    (U : Set (Fin n → Real)) (hU : MeasurableSet U) :
    P (A ∩ W ⁻¹' U) = P (A ∩ {w | (fun i => W w i.rev) ∈ U}) := by
  let M := Measure.pi (fun _ : Fin n => mu)
  have hmap : (P.restrict A).map W = P A • M := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set Real | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hm (i : Fin n) : MeasurableSet (B i) := hB i (mem_univ i)
      have hb : MeasurableSet (Set.pi univ B) :=
        MeasurableSet.pi (to_countable univ) fun i _ => hm i
      rw [Measure.map_apply hW hb,Measure.restrict_apply (hW hb),
        Measure.smul_apply,smul_eq_mul]
      change _ = P A * Measure.pi (fun _ : Fin n => mu) (Set.pi univ B)
      rw [Measure.pi_pi]
      simpa [Set.inter_comm,Set.preimage,Set.mem_univ_pi] using h B hm
    · rw [Measure.map_apply hW MeasurableSet.univ,Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ,Measure.smul_apply]
      simp [M]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Real) (@Fin.revPerm n)
  have hE : MeasurePreserving e M M :=
    measurePreserving_piCongrLeft (α := fun _ : Fin n => Real) (fun _ => mu) Fin.revPerm
  have he (x : Fin n → Real) (i : Fin n) : e x i = x i.rev := by
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (@Fin.revPerm n)
      (β := fun _ : Fin n => Real) x i.rev
    simpa [e, Fin.revPerm] using hh
  have htest : MeasurableSet (e ⁻¹' U) := e.measurable hU
  have hright : {w | (fun i => W w i.rev) ∈ U} = W ⁻¹' (e ⁻¹' U) := by
    ext w
    change (fun i => W w i.rev) ∈ U ↔ e (W w) ∈ U
    rw [show e (W w) = fun i => W w i.rev from funext (he (W w))]
  rw [hright,Set.inter_comm A,Set.inter_comm A,
    ← Measure.restrict_apply (hW hU),← Measure.restrict_apply (hW htest),
    ← Measure.map_apply hW hU,← Measure.map_apply hW htest,hmap,
    Measure.smul_apply,Measure.smul_apply,
    ← Measure.map_apply e.measurable hU,hE.map_eq]

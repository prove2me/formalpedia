-- Prove2me | solution 1 for Kyprianou.Ch06.levyUniformMeshIIDIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:35:15.317099+00:00
-- url     : https://prove2.me/submissions/3cf1bd76-3e2c-4def-8126-045479759ae9

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Uniformly sampled real Levy increments have the iid rectangles of the discrete factor theorem. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (h : NNReal) (hh : 0<h) :
    let S (n : Nat) := X ((n:NNReal)*h)
    (∀ n, Measurable (S n)) ∧ (∀ᵐ w ∂P, S 0 w=0) ∧
      (∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i} =
          ∏ i : Fin k, P {w | S 1 w∈A i}) := by
  obtain ⟨hm,h0,hstat,hind,_⟩ := hX
  dsimp only
  refine ⟨fun n => hm _,by simpa using h0,?_⟩
  intro k A hA
  let T (i : Fin (k+1)) : NNReal := (i.val:NNReal)*h
  have hT : StrictMono T := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show i.val<j.val from hij)) hh
  have he := hind k T hT A hA
  change P {w | ∀ i : Fin k, X (((i.val+1:Nat):NNReal)*h) w-X ((i.val:NNReal)*h) w∈A i} = _ at he
  rw [he]
  apply Finset.prod_congr rfl
  intro i _
  have hLaw := hstat ((i.val:NNReal)*h) h
  have htime : ((i.val:NNReal)*h)+h=((i.val+1:Nat):NNReal)*h := by push_cast; ring
  rw [htime] at hLaw
  have hmap := congrArg (fun m : Measure Real => m (A i)) hLaw
  have hmeas : Measurable (fun w => X (((i.val+1:Nat):NNReal)*h) w-X ((i.val:NNReal)*h) w) := (hm _).sub (hm _)
  rw [Measure.map_apply hmeas (hA i),Measure.map_apply (hm h) (hA i)] at hmap
  simpa [T,Set.preimage] using hmap

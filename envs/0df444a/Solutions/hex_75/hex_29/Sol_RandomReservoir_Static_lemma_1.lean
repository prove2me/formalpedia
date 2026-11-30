-- Prove2me | solution 1 for RandomReservoir.Static.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:53:19.688581+00:00
-- url     : https://prove2.me/submissions/c4d9b035-e56f-4cee-bf97-e5dbd7f45cf0

import Definitions.hex_e2.hex_29.Def_RandomReservoir_Static_Setting
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace RandomReservoir.Static

open MeasureTheory

/-- Lemma 1, Gonon–Grigoryeva–Ortega, Ann. Appl. Probab. 33 (2023), p. 37: for random inner weights
`A = (A_1, …, A_N)`, `ζ` and a random readout `W` on a measurable space `Ω`, the map
`(ω, z) ↦ H_{W(ω)}^{A(ω), ζ(ω)}(z)` is `𝓕 ⊗ 𝓑(𝒳)`-measurable. -/
theorem _root_.solution
    {𝒳 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳] [CompleteSpace 𝒳]
    [TopologicalSpace.SeparableSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω] (m N : ℕ)
    (A : Ω → Fin N → 𝒳) (hA : Measurable A) (ζ : Ω → Fin N → ℝ) (hζ : Measurable ζ)
    (W : Ω → Fin m → Fin N → ℝ) (hW : Measurable W) :
    Measurable (fun p : Ω × 𝒳 => network (Matrix.of (W p.1)) (fun i => (A p.1 i, ζ p.1 i)) p.2)  := by
  delta RandomReservoir.Static.network RandomReservoir.Static.relu
  intros
  (simp (config := {failIfUnchanged := false}) only [Matrix.mul_apply, Matrix.det_apply', Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]; fun_prop)


end RandomReservoir.Static


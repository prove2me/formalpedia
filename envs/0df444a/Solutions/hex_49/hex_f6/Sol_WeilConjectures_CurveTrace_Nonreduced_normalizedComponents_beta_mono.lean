-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_mono
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:19.0676+00:00
-- url     : https://prove2.me/submissions/d5081f36-c136-4727-bca4-db76947fd3af

import Mathlib
import Theorems.hex_a7.hex_83.Thm_WeilConjectures_Etale_B7_mono_of_fibers
import Theorems.hex_fc.hex_01.Thm_WeilConjectures_Etale_TraceFlat_unit_traceComponent
import Theorems.hex_1b.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_unit
import Theorems.hex_d4.hex_f4.Thm_WeilConjectures_CurveTrace_Nonreduced_finite_lift_geometric_point
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Theorems.hex_54.hex_c5.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_jointly_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_mono`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The comparison of $\mu_n$ with the pushforwards from the normalized components is a monomorphism -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    Mono (biproduct.lift (fun i => betaMu (N.map i) n)) := by
  classical
  let Y := reduction P
  let F := mu Y n
  let β := fun i => betaMu (N.map i) n
  refine B7.mono_of_fibers (biproduct.lift β) fun Ω _ _ s => ?_
  obtain ⟨i, z, hz⟩ := normalizedComponents_jointly_surjective N hDense (s default)
  let a := N.map i
  have : IsFinite a := N.finite i
  obtain ⟨t, rfl⟩ := finite_lift_geometric_point a s ⟨z, hz⟩
  let A := (Scheme.pointSmallEtale (t ≫ a)).sheafFiber (A := Ab.{1})
  let η := (adjG a).unit.app F
  let v := flat a (β i)
  have hv : IsIso v := muRestriction_isIso a (reductionInclusion P ≫ p) n hn
  have huv : η ≫ (smallEtalePushforward a).map v = β i :=
    WeilConjectures.PoincareDuality.TraceFK.chartMuFlat_unit a n
  have hu : Mono (A.map η) :=
    mono_of_mono_fac (TraceFlat.unit_traceComponent a (t ≫ a) F ⟨t, rfl⟩)
  have hβ : Mono (A.map (β i)) := by
    rw [← huv, Functor.map_comp]
    infer_instance
  have h : A.map (biproduct.lift β) ≫ A.map (biproduct.π _ i) = A.map (β i) := by
    rw [← Functor.map_comp, biproduct.lift_π]
  exact mono_of_mono_fac h

end WeilConjectures.CurveTrace.Nonreduced
end

end

-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_mono
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:26.892806+00:00
-- url     : https://prove2.me/submissions/54ac2991-9399-4030-91be-c59f1d2bfd46

import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap
import Theorems.hex_c9.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_shriekCounit_mono
import Theorems.hex_5b.hex_81.Thm_WeilConjectures_CurveTrace_Nonreduced_component_opens_disjoint_dense
import Theorems.hex_e8.hex_aa.Thm_WeilConjectures_CurveTrace_Nonreduced_disjoint_shriek_biproduct_desc_mono

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_mono`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (shriekCounit_mono)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem q2OpenSheafMap_mono {U X P : Scheme.{0}}
    (u : U ⟶ X) [IsOpenImmersion u] (j : X ⟶ P) [IsOpenImmersion j] (n : ℕ)
    [IsIso (muRestriction u n)] : Mono (q2OpenSheafMap u j n) := by
  have := RfShriek.preservesFiniteLimits_shriek j
  have := shriekCounit_mono u (mu X n)
  unfold q2OpenSheafMap
  infer_instance

/-- The sum of the component inclusions is a monomorphism -/
theorem _root_.solution {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    [Fintype (irreducibleComponents X)] (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X))
    (n : ℕ) [∀ i, IsIso (muRestriction (U i).ι n)] :
    Mono (biproduct.desc (fun i => q2OpenSheafMap (U i).ι j n)) := by
  have hDisj := (component_opens_disjoint_dense U hU hSub).1
  apply disjoint_shriek_biproduct_desc_mono
    (fun i => (U i).toScheme) (fun i => (U i).ι ≫ j)
    (fun i => mu (U i).toScheme n) ((shriek j).obj (mu X n)) _
    (fun i => q2OpenSheafMap_mono (U i).ι j n)
  intro i k hik
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have hEq : (U i).ι a = (U k).ι b :=
    j.isOpenEmbedding.injective ((show j ((U i).ι a) = x from ha).trans
      (show j ((U k).ι b) = x from hb).symm)
  change a.val = b.val at hEq
  exact Set.disjoint_left.mp (hDisj hik) a.property (hEq.symm ▸ b.property)

end WeilConjectures.CurveTrace.Nonreduced
end

end

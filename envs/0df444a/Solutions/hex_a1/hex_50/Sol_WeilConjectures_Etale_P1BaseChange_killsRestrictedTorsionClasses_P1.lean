-- Prove2me | solution 1 for WeilConjectures.Etale.P1BaseChange.killsRestrictedTorsionClasses_P1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:20.203339+00:00
-- url     : https://prove2.me/submissions/4635d3f9-28ca-47a8-8de8-45d4e831d40b

import Mathlib
import Definitions.hex_98.hex_d6.Def_WeilConjectures_Etale_P1BaseChange
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_Etale_LambdaInjKillHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.P1BaseChange.killsRestrictedTorsionClasses_P1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable (A : Type u) [CommRing A] (I : Ideal A)

variable {A I}

/-- Torsion classes on the closed fibre of $\mathbb P^1$ are killed by torsion embeddings -/
theorem _root_.solution (hV : ClosedFibreVanishing A I) : GabberAffine.KillsRestrictedTorsionClasses (iP1 I) := by
  intro q F hF ξ
  let i := iP1 I
  let L := smallEtalePullback i
  obtain ⟨hc⟩ := isColimit_torsCocone hF
  have : PreservesColimitsOfSize.{u + 1, u + 1} L :=
    (smallEtalePullbackPushforwardAdjunction i).leftAdjoint_preservesColimits
  have hc' : IsColimit (L.mapCocone (torsCocone F)) := isColimitOfPreserves L hc
  obtain ⟨k, x, hx⟩ := (CohColim.extCommutes_topL (q + 1) hc').surj ξ
  let N := k.down.factorial
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  let G : SmallEtaleAbelianSheaf (P1 A) := tors F N
  let ι : G ⟶ F := kernel.ι (N • 𝟙 F)
  let j := torsEmb G N (nsmul_id_tors F N)
  have hJ : IsTorsionSheaf (tors (Injective.under G) N) :=
    isTorsionSheaf_of_nsmul_id (Nat.pos_of_ne_zero hN) (nsmul_id_tors _ N)
  refine ⟨pushout ι j, pushout.inl ι j, inferInstance, isTorsionSheaf_pushout ι j hF hJ, ?_⟩
  have hsub := hV (Injective.under G) inferInstance N hN q
  have hx' : CohColim.push (L.map ι) x = ξ := hx
  have hw : L.map ι ≫ L.map (pushout.inl ι j) = L.map j ≫ L.map (pushout.inr ι j) := by
    rw [← L.map_comp, ← L.map_comp, pushout.condition]
  rw [← CohColim.push_apply, ← hx', CohColim.push_push, hw, ← CohColim.push_push,
    Subsingleton.elim (CohColim.push (L.map j) x) 0, map_zero]

end WeilConjectures.Etale.P1BaseChange
end

end

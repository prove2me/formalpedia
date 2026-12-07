-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.fibreWeight_specTensor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:23.305021+00:00
-- url     : https://prove2.me/submissions/bc8adf4f-067b-4862-a2b5-b916ebc32dea

import Mathlib
import Definitions.hex_6a.hex_0e.Def_WeilConjectures_Etale_TraceFlatFibreWeightTensor
import Theorems.hex_77.hex_f4.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_eq_finrank_of_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.fibreWeight_specTensor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.TraceFlat.weightOfAlgebra from Definitions.hex_6a.hex_0e.Def_WeilConjectures_Etale_TraceFlatFibreWeightTensor

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat
open private weightOfAlgebra from Definitions.hex_6a.hex_0e.Def_WeilConjectures_Etale_TraceFlatFibreWeightTensor

variable (R S K : Type) [CommRing R] [CommRing S] [Field K]
  [Algebra R S] [Algebra R K]

local notation "φ" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R K))

variable [IsAlgClosed K] [Module.Finite R S]

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre weights of $\operatorname{Spec}S\to\operatorname{Spec}R$ via $K\otimes_RS$ -/
theorem _root_.solution (t : FibPt φ b) :
    letI : IsFinite φ := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    let e := (isPullback_fibreTensor R S K).isoPullback.symm
    Module.finrank K (Localization.AtPrime ((geometricLift φ b t ≫ e.hom) default).asIdeal) =
      fibreWeight φ b t := by
  let : IsFinite φ := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  change Module.finrank K (Localization.AtPrime
    ((geometricLift φ b t ≫ (isPullback_fibreTensor R S K).isoPullback.inv) default).asIdeal) =
      fibreWeight φ b t
  let h := isPullback_fibreTensor R S K
  let ψ := CommRingCat.ofHom (algebraMap K (K ⊗[R] S))
  have hfin : ψ.hom.Finite := (RingHom.finite_algebraMap).2 inferInstance
  have he : h.isoPullback.inv ≫ Spec.map ψ = pullback.fst b φ :=
    h.isoPullback_inv_fst
  let q := (geometricLift φ b t ≫ h.isoPullback.inv) default
  have ha : ψ.hom.toAlgebra = (inferInstance : Algebra K (K ⊗[R] S)) :=
    toAlgebra_algebraMap
  exact (congrArg (fun a ↦ weightOfAlgebra a q) ha).symm.trans
    (fibreWeight_eq_finrank_of_spec φ b t ψ hfin h.isoPullback.symm he)

end WeilConjectures.Etale.TraceFlat
end

end

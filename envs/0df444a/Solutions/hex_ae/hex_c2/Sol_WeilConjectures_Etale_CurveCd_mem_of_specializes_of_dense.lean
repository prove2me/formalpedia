-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.mem_of_specializes_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:49.731068+00:00
-- url     : https://prove2.me/submissions/64552e85-0674-4f88-99db-9f9a664b9c8d

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.mem_of_specializes_of_dense`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

attribute [local instance] specializationOrder in

/-- In a noetherian scheme of dimension at most one, a dense open contains every proper generization -/
theorem _root_.solution {X : Scheme.{0}} [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) {U : Set X} (hU : IsOpen U) (hd : Dense U) {x y : X}
    (hxy : y ⤳ x) (hne : x ≠ y) : y ∈ U := by

  have hmax : ∀ z : X, z ⤳ y → z = y := by
    intro z hz
    by_contra hzy
    have h1 : x < y := lt_of_le_of_ne (show x ≤ y from hxy) hne
    have h2 : y < z := lt_of_le_of_ne (show y ≤ z from hz) (Ne.symm hzy)
    let p : LTSeries X :=
      ((RelSeries.singleton _ x).snoc y (by simpa using h1)).snoc z (by simpa using h2)
    have hp : ((2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim X := Order.LTSeries.length_le_krullDim p
    have hk : Order.krullDim X = topologicalKrullDim X := by
      unfold topologicalKrullDim
      exact (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm
    rw [hk] at hp
    have h21 : ((2 : ℕ) : WithBot ℕ∞) ≤ 1 := hp.trans hdim
    exact absurd h21 (by decide)

  let C : Set X := closure {y}
  have hC : C ∈ irreducibleComponents X := by
    refine ⟨isIrreducible_singleton.closure, fun T hT hCT ↦ ?_⟩
    have hz := hT.isGenericPoint_genericPoint_closure
    have hyT : y ∈ closure T := subset_closure (hCT (subset_closure rfl))
    rw [← hz.def] at hyT
    have hzy : hT.genericPoint ⤳ y := specializes_iff_mem_closure.mpr hyT
    rw [hmax _ hzy] at hz
    exact subset_closure.trans hz.def.symm.le

  let D : Set X := ⋃ T ∈ irreducibleComponents X \ {C}, T
  have hD : IsClosed D := ((TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    (α := X)).subset Set.sdiff_subset).isClosed_biUnion
    fun T hT ↦ isClosed_of_mem_irreducibleComponents T hT.1
  have hyD : y ∉ D := by
    simp only [D, Set.mem_iUnion]
    rintro ⟨T, ⟨hT, hTC⟩, hyT⟩
    have hCT : C ⊆ T := closure_minimal (Set.singleton_subset_iff.mpr hyT)
      (isClosed_of_mem_irreducibleComponents T hT)
    exact hTC (le_antisymm (hC.2 hT.1 hCT) hCT)
  obtain ⟨u, huD, huU⟩ := dense_iff_inter_open.mp hd Dᶜ hD.isOpen_compl ⟨y, hyD⟩
  obtain ⟨T, hT, huT⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {u} isIrreducible_singleton
  have hTC : T = C := by
    by_contra hTC
    exact huD (Set.mem_biUnion (x := T) ⟨hT, hTC⟩ (huT rfl))
  have huC : u ∈ C := hTC ▸ huT rfl
  have hyu : y ⤳ u := specializes_iff_mem_closure.mpr huC
  exact hyu.mem_open hU huU

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end

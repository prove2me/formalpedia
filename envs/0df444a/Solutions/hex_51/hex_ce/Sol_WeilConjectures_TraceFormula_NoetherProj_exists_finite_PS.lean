-- Prove2me | solution 1 for WeilConjectures.TraceFormula.NoetherProj.exists_finite_PS
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:40:51.689492+00:00
-- url     : https://prove2.me/submissions/cbcac3c7-5f33-4619-9451-a009dd25a77e

import Mathlib
import Definitions.hex_65.hex_eb.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjPts
import Theorems.hex_ba.hex_5e.Thm_WeilConjectures_TraceFormula_NoetherProj_exists_cover_of_dimLT

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.NoetherProj.exists_finite_PS`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.NoetherProj

open WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] {N : ℕ}

/-- Noether normalization over an infinite field: a finite map to projective space -/
theorem _root_.solution [Infinite K] {n : ℕ} {Y : Scheme.{0}} (a : Y ⟶ PS K N) [IsFinite a]
    (hdim : topologicalKrullDim Y ≤ n) :
    ∃ π : Y ⟶ PS K n, IsFinite π ∧ π ≫ ProjSpace.π K n = a ≫ ProjSpace.π K N := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (a ≫ ProjSpace.π K N)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian Y := {}
  let U : K → Set Y := fun t ↦ (a ⁻¹ᵁ DL (evW N t) : Set Y)
  have hU : ∀ t, IsOpen (U t) := fun t ↦ (a ⁻¹ᵁ DL (evW N t)).isOpen
  have hfin : ∀ P : Set Y, P.Finite → ∃ t, P ⊆ U t := by
    intro P hP
    have hB : (⋃ y ∈ P, {t : K | a y ∉ DL (evW N t)}).Finite :=
      hP.biUnion fun y _ ↦ finite_bad (a y)
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hB).nonempty
    refine ⟨t, fun y hy ↦ ?_⟩
    by_contra h
    exact ht.2 (Set.mem_biUnion hy h)
  obtain ⟨ts, hts⟩ := exists_cover_of_dimLT U hU hfin (n + 1) Set.univ isClosed_univ
    (dimLT_univ_of_le hdim)
  have hw : ⨆ i, a ⁻¹ᵁ DL (evW N (ts i)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hts (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hk⟩
  exact ⟨projLin a (w := fun i ↦ evW N (ts i)) hw, isFinite_projLin a hw, projLin_π a hw⟩

end WeilConjectures.TraceFormula.NoetherProj
end

end

-- Prove2me | solution 1 for WeilConjectures.CurveTrace.mappingCone_isBounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.301082+00:00
-- url     : https://prove2.me/submissions/b78ef3bc-302d-4171-ba4a-7c4b70555e2c

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_2b.hex_af.Def_WeilConjectures_CurveTrace_PerfectMappingConeTerms
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ} (f : K ⟶ L)

theorem _root_.solution (hK : WeilConjectures.CurveTrace.IsBounded K) (hL : WeilConjectures.CurveTrace.IsBounded L) : WeilConjectures.CurveTrace.IsBounded (mappingCone f) := by
  classical
  obtain ⟨S, hS⟩ := hK
  obtain ⟨T, hT⟩ := hL
  refine ⟨S.image (fun q => q - 1) ∪ T, fun q hq => ?_⟩
  have ht : q ∉ T := fun h => hq (Finset.mem_union_right _ h)
  have hs : q + 1 ∉ S := by
    intro h
    apply hq
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨q + 1, h, by omega⟩
  let : Subsingleton (K.X (q + 1)) := hS (q + 1) hs
  let : Subsingleton (L.X q) := hT q ht
  exact (WeilConjectures.CurveTrace.mappingConeTermEquiv f q).toEquiv.subsingleton

end WeilConjectures.CurveTrace

end

end

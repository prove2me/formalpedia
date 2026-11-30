-- Prove2me | solution 1 for GlobalTheory.residueField_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:52.025553+00:00
-- url     : https://prove2.me/submissions/a232c1a7-f1e7-4e46-b0fd-ea5b0db19016

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_e8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpec
import Theorems.hex_e0.hex_51.Thm_GlobalTheory_closure_range_algebraMap_residueField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] (x : Sp A) :
    ∃ φ : A →+* (Sp A).residueField x,
      spMap φ = (Sp A).fromSpecResidueField x ∧ Subfield.closure (Set.range φ) = ⊤ := by
  haveI : x.asIdeal.IsPrime := x.isPrime
  let e : x.asIdeal.ResidueField ≃+* (Sp A).residueField x :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).symm.commRingCatIsoToRingEquiv
  refine ⟨(e : x.asIdeal.ResidueField →+* (Sp A).residueField x).comp
    (algebraMap A x.asIdeal.ResidueField), ?_, ?_⟩
  · rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp]
    rfl
  · rw [RingHom.coe_comp, Set.range_comp, ← RingHom.map_field_closure, closure_range_algebraMap_residueField]
    exact eq_top_iff.mpr fun y _ => ⟨e.symm y, trivial, by simp⟩
end GlobalTheory

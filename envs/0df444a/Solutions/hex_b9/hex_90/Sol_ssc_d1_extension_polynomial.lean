-- Prove2me | solution 1 for ssc_d1_extension_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.915525+00:00
-- url     : https://prove2.me/submissions/f8d390b9-b201-403b-9694-89605bfcf8a1

import Definitions.hex_71.hex_ca.Def_SscExtension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
private theorem liftCoeff {R : Type} [CommRing R] (f : Polynomial (ZMod 2)) (j : ℕ) :
    (Ssc.D1.liftBinary R f).coeff j = ((f.coeff j).val:R) := by
  classical
  simp only [Ssc.D1.liftBinary,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  by_cases hit : j ∈ f.support
  · simp [hit]
  · simp [hit,Polynomial.notMem_support_iff.mp hit]

theorem solution (e : ℕ) (he : 0 < e) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree=e ∧
      (∀ j, f.coeff j=0 ∨ f.coeff j=1) ∧ Irreducible (f.map (Int.castRingHom (ZMod 2))) := by
  classical
  let K := GaloisField 2 e
  obtain ⟨α,primitive⟩ := Field.exists_primitive_element_of_finite_bot (ZMod 2) K
  let g := minpoly (ZMod 2) α
  have mon : g.Monic := minpoly.monic (IsIntegral.of_finite _ α)
  have deg : g.natDegree=e :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) α).mp primitive).trans
      (GaloisField.finrank 2 he.ne')
  let f := Ssc.D1.liftBinary ℤ g
  have coeff (j) : f.coeff j = ((g.coeff j).val:ℤ) := liftCoeff g j
  have mapEq : f.map (Int.castRingHom (ZMod 2)) = g := by ext j; simp [coeff]
  have top : f.coeff e=1 := by rw [coeff,← deg,mon.coeff_natDegree]; rfl
  have eqdeg : f.natDegree=e := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff,Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
      simp
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [top]; decide)
  refine ⟨f,?_,eqdeg,?_,?_⟩
  · change f.coeff f.natDegree=1
    rwa [eqdeg]
  · intro j
    rw [coeff]
    have lt := (g.coeff j).val_lt
    have h : (g.coeff j).val=0 ∨ (g.coeff j).val=1 := by omega
    rcases h with h|h <;> simp [h]
  · rw [mapEq]
    exact minpoly.irreducible (IsIntegral.of_finite _ α)

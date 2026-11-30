-- Prove2me | solution 1 for QseriesFormalization.Ch10.finiteAtom_common_sign_at_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:05:04.432812+00:00
-- url     : https://prove2.me/submissions/4c88e950-8415-43d5-aff0-246c6e3bb495

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
import Theorems.hex_93.hex_26.Thm_QseriesFormalization_Ch10_PrimeClassAtom_atom_eq
import Theorems.hex_2a.hex_af.Thm_QseriesFormalization_Ch10_PrimeFinAtom_class_cover
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_0f.hex_a7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_weight_eq_one_or_neg_one
import Theorems.hex_29.hex_cd.Thm_QseriesFormalization_Ch10_both_good_atom_weights_eq
import Theorems.hex_43.hex_ff.Thm_QseriesFormalization_Ch10_contributes_of_primeClassAtom
import Theorems.hex_b5.hex_f8.Thm_QseriesFormalization_Ch10_exists_primeClassAtom_of_contributes
import Theorems.hex_9a.hex_c6.Thm_QseriesFormalization_Ch10_geometric_at_least_one_contributes


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      ∀ a : PrimeFinAtom ((p - 1) / 10), a.weight = s := by
  by_cases hleft : Contributes x c.toSectorCert
  · rcases exists_primeClassAtom_of_contributes hp hp10 hnorm c o hleft with
      ⟨left⟩
    have hsign := PrimeFinAtom.weight_eq_one_or_neg_one left.atom
    by_cases hright :
        Contributes (PhiInt.star x) c.reflected.toSectorCert
    · rcases exists_primeClassAtom_of_contributes hp hp10
          (by rw [PhiInt.norm_star, hnorm]) c.reflected ostar hright with
        ⟨right⟩
      have hweights := both_good_atom_weights_eq hp hp10 hnorm c o
        hleft hright left right
      refine ⟨left.atom.weight, hsign, ?_⟩
      intro a
      rcases a.class_cover hp hp10 hnorm with ha | ha
      · have heq : a = left.atom := (left.atom_eq ⟨a, ha⟩).symm
        rw [heq]
      · have heq : a = right.atom := (right.atom_eq ⟨a, ha⟩).symm
        rw [heq]
        exact hweights.symm
    · refine ⟨left.atom.weight, hsign, ?_⟩
      intro a
      rcases a.class_cover hp hp10 hnorm with ha | ha
      · have heq : a = left.atom := (left.atom_eq ⟨a, ha⟩).symm
        rw [heq]
      · exfalso
        apply hright
        exact contributes_of_primeClassAtom hp hp10
          (by rw [PhiInt.norm_star, hnorm]) c.reflected ostar ⟨a, ha⟩
  · have hright :
        Contributes (PhiInt.star x) c.reflected.toSectorCert := by
      rcases geometric_at_least_one_contributes hp hp10 hnorm c with h | h
      · exact (hleft h).elim
      · exact h
    rcases exists_primeClassAtom_of_contributes hp hp10
        (by rw [PhiInt.norm_star, hnorm]) c.reflected ostar hright with
      ⟨right⟩
    have hsign := PrimeFinAtom.weight_eq_one_or_neg_one right.atom
    refine ⟨right.atom.weight, hsign, ?_⟩
    intro a
    rcases a.class_cover hp hp10 hnorm with ha | ha
    · exfalso
      apply hleft
      exact contributes_of_primeClassAtom hp hp10 hnorm c o ⟨a, ha⟩
    · have heq : a = right.atom := (right.atom_eq ⟨a, ha⟩).symm
      rw [heq]
end QseriesFormalization.Ch10

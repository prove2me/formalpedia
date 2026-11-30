-- Prove2me | solution 1 for OAI.SevenEighths.HeckeFamily.continuedLattice_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T23:12:38.445424+00:00
-- url     : https://prove2.me/submissions/a5fabc03-3483-4cf8-82a6-15da0750718e

import Definitions.hex_e8.hex_0b.Def_OAI_NumberTheory_DirichletL_Hecke_Family
import Definitions.hex_bd.hex_70.Def_OAI_NumberTheory_DirichletL_Hecke_ThetaSeries
import Definitions.hex_74.hex_c7.Def_OAI_NumberTheory_DirichletL_Continuation
import Definitions.hex_4c.hex_02.Def_OAI_NumberTheory_DirichletL_Hecke_FamilySeries
import Theorems.hex_4b.hex_48.Thm_OAI_SevenEighths_EisensteinTheta_parityPair_k
import Theorems.hex_55.hex_c2.Thm_OAI_SevenEighths_HeckeFamily_elementCoeff_one
import Theorems.hex_17.hex_b2.Thm_OAI_SevenEighths_HeckeFamily_periodicCoeff_eq_elementCoeff
import Theorems.hex_7a.hex_f4.Thm_OAI_SevenEighths_HeckeTheta_latticeL_hasSum
import Theorems.hex_72.hex_63.Thm_OAI_SevenEighths_HeckeTheta_pair_k
import Theorems.hex_a1.hex_52.Thm_OAI_SevenEighths_HeckeTheta_periodicCoeff_zero
import Theorems.hex_02.hex_6f.Thm_OAI_SevenEighths_ThetaProduct_rectangularPair_k
attribute [local simp] OAI.SevenEighths.EisensteinTheta.parityPair_k
attribute [local simp] OAI.SevenEighths.HeckeFamily.elementCoeff_one
attribute [local simp] OAI.SevenEighths.HeckeTheta.pair_k
attribute [local simp] OAI.SevenEighths.HeckeTheta.periodicCoeff_zero
attribute [local simp] OAI.SevenEighths.ThetaProduct.rectangularPair_k



set_option autoImplicit false
open OAI
noncomputable section
open OAI.SevenEighths OAI.SevenEighths.HeckeFamily
open EisensteinTheta
namespace OAI.SevenEighths.HeckeFamily
theorem _root_.solution (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ × ℤ => elementCoeff χ (coordinateElement n.1 n.2) /
      (normForm n.1 n.2 : ℂ) ^ s) (continuedLattice χ s) := by
  simpa only [periodicCoeff_eq_elementCoeff, continuedLattice] using HeckeTheta.latticeL_hasSum (coefficients χ) hs
end OAI.SevenEighths.HeckeFamily

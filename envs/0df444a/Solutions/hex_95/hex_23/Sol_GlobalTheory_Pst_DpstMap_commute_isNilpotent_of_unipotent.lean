-- Prove2me | solution 1 for GlobalTheory.Pst.DpstMap.commute_isNilpotent_of_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:03:12.981796+00:00
-- url     : https://prove2.me/submissions/890018e0-19a7-482c-9ce6-f1af1e3b6c04

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_Pst_DpstMap_isNilpotent_zpow_sub_one
import Theorems.hex_a3.hex_50.Thm_GlobalTheory_WeilDeligne_FrobSemisimpleUnique_isNilpotent_zpow_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.DpstMap
namespace GlobalTheory.Pst.DpstMap
theorem _root_.solution {R : Type} [Ring R] {a b : R} (u : Rˣ) (hu : IsNilpotent ((u : R) - 1))
    (n : ℤ) (hc : Commute (u : R) b) (hb : b = a * ((u ^ n : Rˣ) : R)) : Commute a b ∧ IsNilpotent (b - a) := by
  have hUb : Commute ((u ^ n : Rˣ) : R) b := hc.units_zpow_left n
  have ha : a = b * (((u ^ n)⁻¹ : Rˣ) : R) := by rw [hb, mul_assoc, Units.mul_inv, mul_one]
  have haU : Commute a ((u ^ n : Rˣ) : R) := by
    rw [ha]
    exact hUb.symm.mul_left (Commute.units_inv_left (Commute.refl _))
  refine ⟨?_, ?_⟩
  · rw [hb]; exact (Commute.refl a).mul_right haU
  · have e : b - a = a * (((u ^ n : Rˣ) : R) - 1) := by rw [hb, mul_sub, mul_one]
    rw [e]
    exact Commute.isNilpotent_mul_left (haU.sub_right (Commute.one_right _)) (isNilpotent_zpow_sub_one u hu n)
end GlobalTheory.Pst.DpstMap

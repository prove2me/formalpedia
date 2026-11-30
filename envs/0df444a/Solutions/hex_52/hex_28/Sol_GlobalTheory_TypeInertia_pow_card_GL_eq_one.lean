-- Prove2me | solution 1 for GlobalTheory.TypeInertia.pow_card_GL_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:53.412471+00:00
-- url     : https://prove2.me/submissions/4f48551f-9bb0-49ee-bf70-f307bd04bd17

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_cc.hex_4c.Thm_GlobalTheory_TypeInertia_sub_one_dvd_card_GL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.TypeInertia
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) {y : Formalism.CyclotomicNorms.Fbar g} (hy : y ≠ 0) {p : (ZMod g)[X]}
    (hp : p ≠ 0) (hd : p.natDegree ≤ r) (hroot : aeval y p = 0) :
    y ^ Nat.card (GL (Fin r) (ZMod g)) = 1 := by
  set K := IntermediateField.adjoin (ZMod g) ({y} : Set (Formalism.CyclotomicNorms.Fbar g))
  have hint : IsIntegral (ZMod g) y := Algebra.IsIntegral.isIntegral y
  haveI : FiniteDimensional (ZMod g) K := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite K := Module.finite_of_finite (ZMod g)
  letI : Fintype K := Fintype.ofFinite K
  set a := Module.finrank (ZMod g) K
  have ha : a = (minpoly (ZMod g) y).natDegree := IntermediateField.adjoin.finrank hint
  have hda : a ≤ r := by
    rw [ha]
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (ZMod g) y hp hroot)
    omega
  have ha1 : 1 ≤ a := Module.finrank_pos
  have hcard : Fintype.card K = g ^ a := by
    rw [Module.card_eq_pow_finrank (K := ZMod g), ZMod.card]
  let y' : K := ⟨y, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hy' : y' ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have h1 : y' ^ (g ^ a - 1) = 1 := by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one y' hy'
  obtain ⟨m, hm⟩ := sub_one_dvd_card_GL (g := g) ha1 hda
  rw [hm, pow_mul]
  have : y ^ (g ^ a - 1) = 1 := congrArg Subtype.val h1
  rw [this, one_pow]
end GlobalTheory.TypeInertia

-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.exists_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:45.218423+00:00
-- url     : https://prove2.me/submissions/a5ea58ea-8810-4f25-82df-ba1718302194

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_bd.hex_c9.Thm_GlobalTheory_GoodCharsCompare_Tr_mul
import Theorems.hex_4f.hex_04.Thm_GlobalTheory_GoodCharsCompare_tr_minpoly
import Theorems.hex_d0.hex_0b.Thm_GlobalTheory_GoodCharsCompare_tr_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_db.hex_35.Thm_GlobalTheory_GoodCharsCompare_exists_minpoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution (β : Fbar g ≃* Fbar g) (n : ℕ) :
    ∀ f : (ZMod g)[X], f.Monic → f.natDegree = n → ∃ f', Tr β f f' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn
    by_cases h1 : f = 1
    · exact ⟨1, h1 ▸ tr_one β⟩
    · have hu : ¬ IsUnit f := fun hu => h1 (hf.isUnit_iff.1 hu)
      obtain ⟨P, hPm, hP, h, rfl⟩ := exists_monic_irreducible_factor f hu
      have hh : h.Monic := hPm.of_mul_monic_left hf
      have hd : h.natDegree < n := by
        rw [← hn, hPm.natDegree_mul hh]
        have := hP.natDegree_pos
        omega
      obtain ⟨h', hh'⟩ := ih _ hd h hh rfl
      obtain ⟨x, rfl⟩ := exists_minpoly hPm hP
      exact ⟨_, (tr_minpoly β x).mul hPm.ne_zero hh.ne_zero hh'⟩
end GlobalTheory.GoodCharsCompare

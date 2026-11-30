-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.mem_roots_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:25:27.404389+00:00
-- url     : https://prove2.me/submissions/89c7436c-a72c-402e-aeff-9449472501d2

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_04.hex_5d.Thm_GlobalTheory_GoodCharsCompare_isInt
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_GoodCharsCompare_mem_rootsBar
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_GoodCharsCompare_aeval_pow_g
import Theorems.hex_99.hex_c4.Thm_GlobalTheory_GoodCharsCompare_roots_minpoly
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
open Polynomial
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
namespace _root_.GlobalTheory.GoodCharsCompare
theorem _root_.solution {y z : _root_.Formalism.CyclotomicNorms.Fbar g} :
    z ∈ _root_.Formalism.CyclotomicNorms.rootsBar (minpoly (ZMod g) y) ↔ ∃ i, z = y ^ g ^ i := by
  classical
  constructor
  · intro hz
    rw [← Multiset.mem_toFinset, _root_.GlobalTheory.GoodCharsCompare.roots_minpoly] at hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    rw [_root_.GlobalTheory.GoodCharsCompare.mem_rootsBar
      (minpoly.ne_zero (_root_.GlobalTheory.GoodCharsCompare.isInt y))]
    exact _root_.GlobalTheory.GoodCharsCompare.aeval_pow_g _ _ _ (minpoly.aeval _ _)
end _root_.GlobalTheory.GoodCharsCompare
end GlobalTheory.GoodCharsCompare

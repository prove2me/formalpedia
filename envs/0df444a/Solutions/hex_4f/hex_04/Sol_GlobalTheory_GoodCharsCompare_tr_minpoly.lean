-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.tr_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:35:44.508782+00:00
-- url     : https://prove2.me/submissions/91ed0e17-5712-4f8b-8f50-73589ef355ae

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_04.hex_5d.Thm_GlobalTheory_GoodCharsCompare_isInt
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_GoodCharsCompare_mem_roots_minpoly
import Theorems.hex_46.hex_56.Thm_GlobalTheory_GoodCharsCompare_nodup_minpoly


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
theorem _root_.solution (β : Fbar g ≃* Fbar g) (x : Fbar g) : Tr β (minpoly (ZMod g) x) (minpoly (ZMod g) (β x)) := by
  refine ⟨minpoly.monic (isInt _), ?_⟩
  rw [Multiset.Nodup.ext (nodup_minpoly _) ((nodup_minpoly x).map β.injective)]
  intro y
  rw [mem_roots_minpoly, Multiset.mem_map]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨x ^ g ^ i, mem_roots_minpoly.2 ⟨i, rfl⟩, map_pow _ _ _⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, rfl⟩ := mem_roots_minpoly.1 hz
    exact ⟨i, map_pow _ _ _⟩
end GlobalTheory.GoodCharsCompare

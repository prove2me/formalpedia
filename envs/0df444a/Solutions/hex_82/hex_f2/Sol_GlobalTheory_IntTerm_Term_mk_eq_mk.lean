-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.mk_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:56:33.522893+00:00
-- url     : https://prove2.me/submissions/3c94562a-7449-4d96-bcf2-8f09b53e1283

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_c7.hex_79.Thm_GlobalTheory_IntTerm_move_equivalence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
namespace GlobalTheory.IntTerm.Term
theorem _root_.solution (hJ : IsUnit J.det) (c : Col σ J P) (hA : admitted σ J T' g c.lat P A) (hB : admitted σ J T' g c.lat P B) :
    mk c A hA = mk c B hB ↔ Move σ J c.lat P A B := by
  have hre : Equivalence fun A B : {A // admitted σ J T' g c.lat P A} => Move σ J c.lat P A.1 B.1 :=
    (move_equivalence hJ).comap Subtype.val
  exact ⟨fun h => hre.eqvGen_iff.1 (Quot.eq.1 (eq_of_heq (Sigma.mk.inj h).2)),
    fun h => congrArg (Sigma.mk c) (Quot.sound h)⟩
end GlobalTheory.IntTerm.Term

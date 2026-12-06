-- Prove2me | solution 2 for GlobalTheory.IntTerm.Term.Rep.ptOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:03.873506+00:00
-- url     : https://prove2.me/submissions/17324c1b-c102-4ba4-bac8-fcdaa0e8b5e6

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_2e.hex_e8.Thm_GlobalTheory_IntTerm_Term_Rep_at_iff
import Theorems.hex_c7.hex_58.Thm_GlobalTheory_IntTerm_ptOfMat_congr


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
variable {t}
namespace GlobalTheory.IntTerm.Term
namespace Rep
theorem _root_.solution (h : t.Rep Λ A) (hJ : IsUnit J.det) :
    t.ptOf = ptOrNull σ (normOf σ J P) T' (pairM σ J A P) := by
  rw [Term.ptOf, ptOrNull, ptOrNull, ptOfMat_congr (h.at_iff hJ)]
  classical
  exact if_congr (exists_congr (h.at_iff hJ)) rfl rfl
end Rep
end GlobalTheory.IntTerm.Term

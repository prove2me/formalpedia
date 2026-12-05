-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.Rep.ptOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:19.242744+00:00
-- url     : https://prove2.me/submissions/93b0f9f4-5124-4824-96c5-b44048212fe9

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
theorem solution (h : t.Rep Λ A) (hJ : IsUnit J.det) :
    t.ptOf = ptOrNull σ (normOf σ J P) T' (pairM σ J A P) := by
  rw [Term.ptOf, ptOrNull, ptOrNull, ptOfMat_congr (h.at_iff hJ)]
  classical
  exact if_congr (exists_congr (h.at_iff hJ)) rfl rfl

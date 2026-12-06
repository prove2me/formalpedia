-- Prove2me | solution 2 for GlobalTheory.IntTerm.Term.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:48:05.393819+00:00
-- url     : https://prove2.me/submissions/09ba094d-f78f-48be-b029-6c078410f7f8

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_03.hex_da.Thm_GlobalTheory_IntTerm_Col_existsUnique
import Theorems.hex_24.hex_c9.Thm_GlobalTheory_IntTerm_Term_rep_mk
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_IntTerm_Transp_adm
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_93.hex_32.Thm_GlobalTheory_SgGlob_one_mem_UO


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
theorem _root_.solution (hJ : IsUnit J.det) (hP : IsFrame σ J T P) (h : Λ ∈ FrameLats σ J P)
    (hA : admitted σ J T' g Λ P A) : ∃ t : Term σ J T' g P, t.Rep Λ A := by
  obtain ⟨c, ⟨s, hs, e⟩, -⟩ := Col.existsUnique hJ h
  have k : Transp σ J P Λ A c.lat (s * A) := ⟨s, hs, e, 1, one_mem_UO, (Matrix.mul_one _).symm⟩
  exact ⟨_, (rep_mk hJ hP c (k.adm hJ hP.1 h.2 c.lat_mem.2 hA)).trans (k.symm hJ)⟩
end GlobalTheory.IntTerm.Term

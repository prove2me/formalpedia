-- Prove2me | solution 1 for GlobalTheory.IntTerm.primIn_iff_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:42:55.411441+00:00
-- url     : https://prove2.me/submissions/dd2ee006-cc6b-4a63-a4f8-bf959bf003da

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton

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
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (h : M ≤ Λ) : PrimIn M Λ ↔ Subsingleton (Defect M Λ) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun k x _ => k.2 x x.2.1 x.2.2, fun k => ⟨h, fun x h1 h2 => k (x := ⟨x, h1, h2⟩) trivial⟩⟩
end GlobalTheory.IntTerm

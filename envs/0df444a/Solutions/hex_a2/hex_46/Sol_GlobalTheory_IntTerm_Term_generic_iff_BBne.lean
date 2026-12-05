-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.generic_iff_BBne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:34:52.177669+00:00
-- url     : https://prove2.me/submissions/0f9777a9-f165-4f2b-9c6b-fb3f3890b7d5

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_47.hex_97.Thm_GlobalTheory_IntTerm_primIn_iff_defectAt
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
variable (t)
theorem solution (F : Type) [Field F] [NumberField F] [Algebra F E] :
    t.generic ↔ t.G ≠ 0 ∧ ∀ p, ¬ t.BBne F p := by
  exact and_congr_right fun _ => primIn_iff_defectAt F t.M_le

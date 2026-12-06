-- Prove2me | solution 2 for GlobalTheory.IntTerm.Term.generic_iff_BBne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:22.049371+00:00
-- url     : https://prove2.me/submissions/656d73c4-dbef-4743-997e-911902704e20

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
namespace GlobalTheory.IntTerm.Term
theorem _root_.solution (F : Type) [Field F] [NumberField F] [Algebra F E] :
    t.generic ↔ t.G ≠ 0 ∧ ∀ p, ¬ t.BBne F p :=
  and_congr_right fun _ => primIn_iff_defectAt F t.M_le
end GlobalTheory.IntTerm.Term

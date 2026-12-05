-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.algebraMap_GF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T23:44:32.862276+00:00
-- url     : https://prove2.me/submissions/32fb2211-6359-4b39-a428-5607c7cc1ce1

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_28.hex_15.Thm_GlobalTheory_IntTerm_normOf_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_82.hex_9f.Thm_GlobalTheory_IntTerm_map_Gq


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
theorem _root_.solution (F : Type) [Field F] [Algebra F E] (hσ : ∀ x, σ (σ x) = x)
    (hF : ∀ x, σ x = x → x ∈ (algebraMap F E).range) (hP : IsFrame σ J T P) (hT : σ T = T) (hT' : σ T' = T') :
    algebraMap F E (t.GF F) = t.G :=
  Function.invFun_eq (hF _ (map_Gq hσ (by rwa [normOf_eq hP]) hT'))
end GlobalTheory.IntTerm.Term

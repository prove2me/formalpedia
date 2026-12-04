-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.isReal_comap_fixedSubfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:20.135561+00:00
-- url     : https://prove2.me/submissions/e0d30aba-d2a3-4045-9ae6-5b6cfdd21bba

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_25.hex_64.Thm_GroundTheory_Global_IdeleClassLimit_apply_algebraMap_fixedSubfield
import Theorems.hex_b3.hex_7c.Thm_GroundTheory_Global_isConj_iff_forall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
variable {τ} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
include hτ hi hτi
omit hτ hi hτi
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution {w : InfinitePlace E.1}
    (hτw : ComplexEmbedding.IsConj w.embedding τ) :
    (w.comap (algebraMap (fixedSubfield τ).1 E.1)).IsReal := by
  rw [← mk_embedding w, comap_mk, isReal_mk_iff, ComplexEmbedding.isReal_iff]
  refine RingHom.ext fun s ↦ ?_
  have h := isConj_iff_forall.1 hτw (algebraMap (fixedSubfield τ).1 E.1 s)
  rw [apply_algebraMap_fixedSubfield] at h
  rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, starRingEnd_apply]
  exact h.symm
end GroundTheory.Global.IdeleClassLimit

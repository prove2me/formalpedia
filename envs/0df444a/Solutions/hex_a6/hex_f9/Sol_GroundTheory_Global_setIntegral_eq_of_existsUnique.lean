-- Prove2me | solution 1 for GroundTheory.Global.setIntegral_eq_of_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:13.481156+00:00
-- url     : https://prove2.me/submissions/a12d9e5c-91eb-4795-acf7-445f5182165a

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_f5.hex_5c.Thm_GroundTheory_Global_isFundamentalDomain_of_existsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {S : Set (normOneSubgroup K)} (hS : MeasurableSet S)
    (hSu : ∀ u, ∃! ξ : Kˣ, u * diagonalToNormOne K ξ ∈ S) {h : normOneSubgroup K → ℂ}
    (hh : ∀ (ξ : Kˣ) (u : normOneSubgroup K), h (u * diagonalToNormOne K ξ) = h u) :
    ∫ u in S, h u ∂normOneMeasure K = ∫ u in normOneFundamentalDomain K, h u ∂normOneMeasure K := by
  refine (isFundamentalDomain_of_existsUnique hS hSu _).setIntegral_eq
    (isFundamentalDomain_normOneFundamentalDomain K _) fun γ u ↦ ?_
  let e : Kˣ ≃ (diagonalNormOne K).op :=
    (diagonalNormOneEquiv K).trans (diagonalNormOne K).equivOp
  rw [← e.apply_symm_apply γ]
  exact hh _ u
end GroundTheory.Global

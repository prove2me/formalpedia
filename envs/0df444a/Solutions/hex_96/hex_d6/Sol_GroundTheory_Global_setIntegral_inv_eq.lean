-- Prove2me | solution 1 for GroundTheory.Global.setIntegral_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:52.310915+00:00
-- url     : https://prove2.me/submissions/d76838e8-3390-4c3e-a206-d13a1fdc791b

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_a6.hex_f9.Thm_GroundTheory_Global_setIntegral_eq_of_existsUnique
import Theorems.hex_52.hex_89.Thm_GroundTheory_Global_existsUnique_mul_mem_inv_normOneFundamentalDomain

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
theorem _root_.solution {h : normOneSubgroup K → ℂ}
    (hh : ∀ (ξ : Kˣ) (u : normOneSubgroup K), h (u * diagonalToNormOne K ξ) = h u) :
    ∫ u in normOneFundamentalDomain K, h u⁻¹ ∂normOneMeasure K =
      ∫ u in normOneFundamentalDomain K, h u ∂normOneMeasure K := by
  have hpre : (Inv.inv ⁻¹' (normOneFundamentalDomain K)⁻¹ : Set (normOneSubgroup K)) =
      normOneFundamentalDomain K := inv_inv _
  have h1 := (Measure.measurePreserving_inv (normOneMeasure K)).setIntegral_preimage_emb
    (MeasurableEquiv.inv (normOneSubgroup K)).measurableEmbedding h (normOneFundamentalDomain K)⁻¹
  rw [hpre] at h1
  rw [h1]
  exact setIntegral_eq_of_existsUnique (measurableSet_normOneFundamentalDomain K).inv
    existsUnique_mul_mem_inv_normOneFundamentalDomain hh
end GroundTheory.Global

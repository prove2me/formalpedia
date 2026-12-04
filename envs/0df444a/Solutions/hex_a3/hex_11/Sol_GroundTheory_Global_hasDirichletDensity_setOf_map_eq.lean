-- Prove2me | solution 1 for GroundTheory.Global.hasDirichletDensity_setOf_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:55:39.921542+00:00
-- url     : https://prove2.me/submissions/a56d0437-22a7-467d-9d1b-7414c82d4d32

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Theorems.hex_b8.hex_8f.Thm_GroundTheory_Global_hasDirichletDensity_of_isBoundedUnder_abs_sub
import Theorems.hex_4c.hex_0c.Thm_GroundTheory_Global_finite_ramifiedPrimes
import Theorems.hex_45.hex_77.Thm_GroundTheory_Global_map_finiteEmbedding_eq_uniformizerClass
import Theorems.hex_a7.hex_28.Thm_GroundTheory_Global_isBoundedUnder_abs_sub_uniformizerClass
import Theorems.hex_b1.hex_96.Thm_GroundTheory_Global_hasDirichletDensity_iff_of_subset_of_isBoundedUnder
import Theorems.hex_11.hex_b2.Thm_GroundTheory_Global_isBoundedUnder_primeIdealZetaSum_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {G : Type*} [CommGroup G] [Finite G] (q : IdeleGroup K →* G)
  (hq : IsOpen (q.ker : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ q.ker)
include hq hK
namespace GroundTheory.Global
theorem _root_.solution (hqs : Function.Surjective q) (c : G) :
    {v : HeightOneSpectrum (𝓞 K) | ∀ π : (v.adicCompletion K)ˣ,
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
        q (finiteEmbedding v π) = c}.HasDirichletDensity (1 / Nat.card G) := by
  have hR := finite_ramifiedPrimes q hq hK
  have hT : ({v | v ∉ ramifiedPrimes q hq hK ∧ uniformizerClass q v = c} : Set _).HasDirichletDensity
      (1 / Nat.card G) :=
    hasDirichletDensity_of_isBoundedUnder_abs_sub (isBoundedUnder_abs_sub_uniformizerClass q hq hK hqs c)
  have hsub : ({v | v ∉ ramifiedPrimes q hq hK ∧ uniformizerClass q v = c} : Set _) ⊆
      {v : HeightOneSpectrum (𝓞 K) | ∀ π : (v.adicCompletion K)ˣ,
        Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) → q (finiteEmbedding v π) = c} :=
    fun v hv π hπ ↦ (map_finiteEmbedding_eq_uniformizerClass q hq hK hv.1 hπ).trans hv.2
  have hdiff : {v : HeightOneSpectrum (𝓞 K) | ∀ π : (v.adicCompletion K)ˣ,
        Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) → q (finiteEmbedding v π) = c} \
      {v | v ∉ ramifiedPrimes q hq hK ∧ uniformizerClass q v = c} ⊆ ramifiedPrimes q hq hK := by
    intro v hv
    by_contra hvR
    exact hv.2 ⟨hvR, hv.1 _ (exists_uniformizer v).choose_spec⟩
  exact (hasDirichletDensity_iff_of_subset_of_isBoundedUnder hsub
    (isBoundedUnder_primeIdealZetaSum_of_finite (hR.subset hdiff)) _).1 hT
end GroundTheory.Global

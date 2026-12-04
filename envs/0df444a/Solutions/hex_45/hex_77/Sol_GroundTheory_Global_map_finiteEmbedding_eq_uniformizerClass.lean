-- Prove2me | solution 1 for GroundTheory.Global.map_finiteEmbedding_eq_uniformizerClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:00:02.893578+00:00
-- url     : https://prove2.me/submissions/6fcd7aea-1b99-4c02-8410-dde85c26a854

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Theorems.hex_8f.hex_04.Thm_GroundTheory_Global_eq_of_forall_addChar_eq
import Theorems.hex_18.hex_76.Thm_GroundTheory_Global_HeckeCharacter_localComponent_apply
import Theorems.hex_ac.hex_ae.Thm_GroundTheory_Global_HeckeCharacter_localComponent_uniformizer_eq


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
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ ramifiedPrimes q hq hK) {π : (v.adicCompletion K)ˣ}
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    q (finiteEmbedding v π) = uniformizerClass q v := by
  refine Additive.ofMul.injective (eq_of_forall_addChar_eq fun φ ↦ ?_)
  have hv' : ¬ v.asIdeal ∣ (classChar q hq hK φ).conductor := fun h ↦ hv ⟨φ, h⟩
  have h := (classChar q hq hK φ).localComponent_uniformizer_eq hv' hπ
    (exists_uniformizer v).choose_spec
  rw [HeckeCharacter.localComponent_apply, HeckeCharacter.localComponent_apply] at h
  exact congrArg (fun z : Circle ↦ (z : ℂ)) h
end GroundTheory.Global

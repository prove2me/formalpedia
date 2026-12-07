-- Prove2me | solution 1 for GroundTheory.Global.Modulus.rayClassArtinEquiv_primeClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:45.281768+00:00
-- url     : https://prove2.me/submissions/6caad276-b367-40f9-9de4-737f96987dfe

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Theorems.hex_32.hex_70.Thm_GroundTheory_Global_Modulus_exists_uniformizer_finiteEmbedding_mem_idelesOneMod
import Theorems.hex_2f.hex_fa.Thm_GroundTheory_Global_Modulus_rayClassArtinEquiv_mk
import Theorems.hex_c6.hex_fc.Thm_GroundTheory_Global_Modulus_ramificationIdx_rayClassField_eq_one
import Theorems.hex_42.hex_14.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding_eq_arithFrobAt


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
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global.Modulus
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.ideal)
    (w : HeightOneSpectrum (𝓞 (𝔪.rayClassField Ω))) [w.asIdeal.LiesOver v.asIdeal] :
    𝔪.rayClassArtinEquiv Ω (𝔪.primeClass hv) =
      arithFrobAt (𝓞 K) (𝔪.rayClassField Ω ≃ₐ[K] 𝔪.rayClassField Ω) w.asIdeal := by
  obtain ⟨π, hπ, hx, hxp⟩ := 𝔪.exists_uniformizer_finiteEmbedding_mem_idelesOneMod hv
  have hc : 𝔪.primeClass hv = QuotientGroup.mk ⟨toFractionalIdeal (finiteEmbedding v π),
      𝔪.toFractionalIdeal_mem_coprimeIdeals hx⟩ := by
    rw [primeClass]
    congr 2
    exact hxp.symm
  rw [hc, 𝔪.rayClassArtinEquiv_mk Ω hx, reciprocityMap_mk,
    ideleSymbol_finiteEmbedding_eq_arithFrobAt v w (𝔪.ramificationIdx_rayClassField_eq_one Ω hv w) hπ]
end GroundTheory.Global.Modulus

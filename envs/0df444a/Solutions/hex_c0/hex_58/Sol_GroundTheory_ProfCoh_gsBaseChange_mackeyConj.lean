-- Prove2me | solution 1 for GroundTheory.ProfCoh.gsBaseChange_mackeyConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:13:26.687017+00:00
-- url     : https://prove2.me/submissions/0c4a7a8d-2ad2-42f7-a2e7-411b710d43a7

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
import Theorems.hex_16.hex_0e.Thm_GroundTheory_ProfCoh_gsLocalEmbeddingOver_apply
import Theorems.hex_cd.hex_53.Thm_GroundTheory_ProfCoh_gsMackeyLocalEquiv_apply
import Theorems.hex_4d.hex_44.Thm_GroundTheory_ProfCoh_coe_gsBaseChange_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
universe u
noncomputable section
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω]
  {S : Set (HeightOneSpectrum (𝓞 F))}
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))
variable [IsGalois L Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (v : S) (x : galUnramifiedOutside F Ω S)
    (σ : mackeySubgroup (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
      (gsFinFamily S ιs v).toMonoidHom x) :
    gsBaseChange S hL (mackeyConj (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
        (gsFinFamily S ιs v).toMonoidHom x σ) =
      decompHomS ((gsLocalPlace hL ιs v x).1.adicCompletion L) (placesOver S)
        (gsLocalEmbeddingOver hL ιs v x) (gsMackeyLocalEquiv hL ιs v x σ) := by
  symm
  rw [decompHomS, decompHom_eq_iff]
  intro t
  have hu := coe_gsBaseChange_apply hL (mackeyConj (gsOpenSubgroup S hL :
    Subgroup (galUnramifiedOutside F Ω S)) (gsFinFamily S ιs v).toMonoidHom x σ) t
  have ht : ((t : maxUnramifiedOutside L Ω (placesOver S)) : Ω) =
      (((gsFieldEquiv hL).symm t : maxUnramifiedOutside F Ω S) : Ω) :=
    (coe_fieldEquivOfRestrictScalarsEq_symm (restrictScalars_maxUnramifiedOutside_eq S hL) t).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply, IntermediateField.coe_val, gsLocalEmbeddingOver_apply,
    gsLocalEmbeddingOver_apply, gsMackeyLocalEquiv_apply, RingEquiv.symm_apply_apply, hu, ht,
    mackeyConj_apply_coe]
  have key : (gsAutLift S x)⁻¹ ((((x * (gsFinFamily S ιs v).toMonoidHom σ * x⁻¹)
      ((gsFieldEquiv hL).symm t) : maxUnramifiedOutside F Ω S)) : Ω) =
      ((gsFinFamily S ιs v σ ((x⁻¹ : galUnramifiedOutside F Ω S) ((gsFieldEquiv hL).symm t)) :
        maxUnramifiedOutside F Ω S) : Ω) := by
    rw [gsAutLift_inv_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply x⁻¹ x,
      inv_mul_cancel, AlgEquiv.one_apply]
    rfl
  rw [key, gsFinFamily_apply, gsAutLift_inv_apply]
end GroundTheory.ProfCoh

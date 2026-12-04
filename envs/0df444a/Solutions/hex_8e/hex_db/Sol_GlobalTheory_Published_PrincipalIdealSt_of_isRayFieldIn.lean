-- Prove2me | solution 1 for GlobalTheory.Published.PrincipalIdealSt.of_isRayFieldIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:15.383705+00:00
-- url     : https://prove2.me/submissions/540f189b-1163-4225-8da7-6c8a68194dbf

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Theorems.hex_67.hex_64.Thm_GlobalTheory_Published_PrincipalIdealSt_of_isRayField
import Theorems.hex_08.hex_b8.Thm_GlobalTheory_Mem_Fld_IsRayFieldIn_isRayField
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_Published_IsGoodCMCurve_numberField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Mem.Fld
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HilbertClass
variable {K L M : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field L] [NumberField L] [Algebra K L]
  [Field M] [Algebra K M]
namespace GlobalTheory.Published
namespace PrincipalIdealSt
theorem _root_.solution (H : PrincipalIdealSt) (hR : RayField) {E : Type} [Field E] [NumberField E]
    [IsTotallyComplex E] {φ : E →+* ℂ} {𝔮 : Ideal (𝓞 E)} (h𝔮 : 𝔮 ≠ ⊥) {R N : IntermediateField ℚ ℂ}
    (h : IsRayFieldIn φ 𝔮 R) (hle : R ≤ N) (𝔞 : Ideal (𝓞 E)) :
    (𝔞.map (RingOfIntegers.mapRingHom (φ.codRestrict N fun x => hle (h.emb_mem x)))).IsPrincipal := by
  have := h.numberField
  let := algOf φ R h.emb_mem
  let := algOf φ N fun x => hle (h.emb_mem x)
  exact H.of_isRayField hR h𝔮 h.isRayField
    { (IntermediateField.inclusion hle).toRingHom with commutes' := fun _ => rfl } 𝔞
end PrincipalIdealSt
end GlobalTheory.Published

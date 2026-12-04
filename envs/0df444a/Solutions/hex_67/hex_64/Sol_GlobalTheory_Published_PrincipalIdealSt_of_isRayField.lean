-- Prove2me | solution 1 for GlobalTheory.Published.PrincipalIdealSt.of_isRayField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:17:13.690888+00:00
-- url     : https://prove2.me/submissions/6b148899-cfb1-4123-86dc-b817775c8067

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Theorems.hex_b5.hex_33.Thm_GlobalTheory_Published_PrincipalIdealSt_of_algHom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_99.Thm_GlobalTheory_Published_nonempty_algHom_of_isRay_of_dvd
import Theorems.hex_b9.hex_53.Thm_GlobalTheory_RayFieldCompare_rayField_iff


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
theorem _root_.solution (H : PrincipalIdealSt) (hR : RayField) {𝔮 : Ideal (𝓞 K)} (h𝔮 : 𝔮 ≠ ⊥)
    (h : IsRayField K L 𝔮) (f : L →ₐ[K] M) (𝔞 : Ideal (𝓞 K)) :
    (𝔞.map (algebraMap (𝓞 K) (𝓞 M))).IsPrincipal := by
  obtain ⟨L₀, _, _, _, h₀⟩ := rayField_iff.1 hR K ⊤ top_ne_bot
  have := h.1
  have := h₀.1
  obtain ⟨g⟩ := nonempty_algHom_of_isRay_of_dvd (L := L) (L' := L₀) h𝔮 (Ideal.dvd_iff_le.2 le_top) h.2 h₀.2
  exact H.of_algHom h₀ (f.comp g) 𝔞
end PrincipalIdealSt
end GlobalTheory.Published

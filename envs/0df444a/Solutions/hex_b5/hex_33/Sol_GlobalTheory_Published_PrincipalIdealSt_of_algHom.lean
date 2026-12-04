-- Prove2me | solution 1 for GlobalTheory.Published.PrincipalIdealSt.of_algHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:30:43.976555+00:00
-- url     : https://prove2.me/submissions/3464e150-b094-48a8-b9bc-c116c1d17c96

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Theorems.hex_90.hex_f6.Thm_GlobalTheory_HilbertClass_isPrincipal_map_of_algHom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (H : PrincipalIdealSt) (h : IsRayField K L ⊤) (f : L →ₐ[K] M)
    (𝔞 : Ideal (𝓞 K)) : (𝔞.map (algebraMap (𝓞 K) (𝓞 M))).IsPrincipal :=
  isPrincipal_map_of_algHom f (H K L h 𝔞)
end PrincipalIdealSt
end GlobalTheory.Published

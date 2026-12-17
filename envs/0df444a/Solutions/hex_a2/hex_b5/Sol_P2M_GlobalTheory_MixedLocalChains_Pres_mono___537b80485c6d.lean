-- Prove2me | solution 1 for P2M_GlobalTheory_MixedLocalChains_Pres_mono___537b80485c6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:28.824181+00:00
-- url     : https://prove2.me/submissions/744db78e-4e52-4019-8a34-2178d8f1d8c5

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Theorems.hex_c0.hex_cb.Thm_P2M_GlobalTheory_MixedLocalChains_mono_of_isIso_pullback___cba8096dc312
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_b5.hex_a5.Thm_GlobalTheory_VB_IsVB_isTorsionFree
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.QCoh GlobalTheory.VB GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.MixedLocalChains
namespace GlobalTheory.MixedLocalChains
namespace Pres
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B : GlobalTheory.Vert.Model O) (P : Pres B), Mono P.ψ := fun _ _ _ _ B P =>
  have := P.iso
  mono_of_isIso_pullback_ι P.vb'.isTorsionFree P.ψ B.gen B.genericPoint_mem_gen
end Pres
end GlobalTheory.MixedLocalChains

-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.exists_later
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:01.523257+00:00
-- url     : https://prove2.me/submissions/834db525-8b64-4da2-b4b3-1d9c4f01a525

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_fa.hex_5d.Thm_GlobalTheory_Mem_GaloisStage_exists_nStage_of_rows
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.PerQ.Model
theorem _root_.solution (Z : TC.Later B (I.cols l)) (M : ∀ μ, Rows.OLat B.O (B.embLL.comp B.OtoLL) (Z.W.Amb μ))
    (e0 : ∀ u, ((I.cols l).mem u).P.Mt ≃ₗ[ℂ] Z.W.Amb (I.cols l).mu0) (eT : ∀ u μ, ((I.cols l).PTw u μ).Mt ≃ₗ[ℂ] Z.W.Amb μ) :
    ∃ Z' : TC.Later B (I.cols l), Z'.W = reRows Z.W M e0 eT := by
  obtain ⟨N, -⟩ := GaloisStage.exists_nStage_of_rows B (I.cols l) (reRows Z.W M e0 eT) Z.N.toLocStage (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  exact ⟨⟨reRows Z.W M e0 eT, { Z.V with }, { Z.S with }, N, Z.G⟩, rfl⟩
end GlobalTheory.PerQ.Model

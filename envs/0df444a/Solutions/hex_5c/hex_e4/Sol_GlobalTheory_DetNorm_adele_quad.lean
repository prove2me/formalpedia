-- Prove2me | solution 1 for GlobalTheory.DetNorm.adele_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:08:00.069223+00:00
-- url     : https://prove2.me/submissions/7ecdf123-20a3-478d-8add-90e2c7527d6b

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
import Theorems.hex_08.hex_ad.Thm_GlobalTheory_DetNorm_local_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.Examples₂
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.DetNorm
theorem _root_.solution (u u' : FiniteAdeleRing (𝓞 H.F) H.F) (hu : ∀ v, u v ∈ v.adicCompletionIntegers H.F)
    (hu' : ∀ v, u' v ∈ v.adicCompletionIntegers H.F) (h : ∀ v, u v * u' v = 1) :
    ∃ S T : FiniteAdeleRing (𝓞 H.F) H.F,
      S * S + S * T + ((adelNd H : ℤ) : FiniteAdeleRing (𝓞 H.F) H.F) * (T * T) = u := by
  choose S T hST hq using fun v => local_norm H v ⟨u v, hu v⟩
    (IsUnit.of_mul_eq_one ⟨u' v, hu' v⟩ (Subtype.ext (h v)))
  refine ⟨⟨S, Filter.eventually_cofinite.2 ((adel_finite_d H).subset (fun v hv => by
    by_contra h
    exact hv (hST v h).1))⟩, ⟨T, Filter.eventually_cofinite.2 ((adel_finite_d H).subset (fun v hv => by
    by_contra h
    exact hv (hST v h).2))⟩, ?_⟩
  rw [← map_intCast (algebraMap H.F (FiniteAdeleRing (𝓞 H.F) H.F)) (adelNd H)]
  refine FiniteAdeleRing.ext (R := 𝓞 H.F) H.F (fun v => ?_)
  have h := hq v
  rw [← map_intCast (algebraMap H.F (v.adicCompletion H.F)) (adelNd H)] at h
  exact h
end GlobalTheory.DetNorm

-- Prove2me | solution 1 for GlobalTheory.T.trace_one_lattice_plane_transform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:12:31.231521+00:00
-- url     : https://prove2.me/submissions/8ab4010d-fe9a-4ab6-a65d-5a44e6edc0e4

import Mathlib
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransform
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_f3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransformStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c2.hex_a6.Thm_GlobalTheory_ThK_PlaneCo_symp_self_planeT
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    {n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁)
    (H : Plane E n n₁) (H' : Plane E d d₁), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ θ : E, θ + σ θ = 1 →
    ∀ γ a b : Matrix (Fin n) (Fin d) (AE F E), planeT σ X W H H' a = ((0, (planeT σ X W H H' γ).1.2), 0) →
    planeT σ X W H H' b = (((planeT σ X W H H' γ).1.1, 0), 0) →
    symp (cA σ) (inclR (F := F) (AF F) θ) (incM F X.J) (incM F W.J) γ γ =
      (planeT σ X W H H' γ).1.1 ⬝ᵥ (planeT σ X W H H' γ).1.2 +
        2 * symp (cA σ) (inclR (F := F) (AF F) θ) (incM F X.J) (incM F W.J) b a +
        symp (cA σ) (inclR (F := F) (AF F) θ) (incM F X₁.J) (incM F W₁.J) (planeT σ X W H H' γ).2 (planeT σ X W H H' γ).2 := by
  first | exact @GlobalTheory.ThK.PlaneCo.symp_self_planeT | exact GlobalTheory.ThK.PlaneCo.symp_self_planeT | (intros; apply GlobalTheory.ThK.PlaneCo.symp_self_planeT <;> assumption)
end _root_.GlobalTheory.T

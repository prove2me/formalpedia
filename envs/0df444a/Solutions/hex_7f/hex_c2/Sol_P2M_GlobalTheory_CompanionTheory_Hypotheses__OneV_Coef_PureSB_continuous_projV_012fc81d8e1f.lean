-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_continuous_projV_012fc81d8e1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:28:54.799051+00:00
-- url     : https://prove2.me/submissions/489bacb6-3a14-4e78-846f-3e655db59254

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_17.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PureCIsSchwartzBruhat
import Theorems.hex_63.hex_4b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_coord_projV_120c207a2bff
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.PureSB
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.PureSB
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {d M : ℕ} (b : Module.Basis (Fin d) F E) :
    Continuous (projV v : (Fin 1 → Fin M → Af F ⊗[F] E) → Fin 1 → Fin M → Fv F v ⊗[F] E) := by
  refine continuous_pi fun a => continuous_pi fun i => ?_
  have h : (fun X : Fin 1 → Fin M → Af F ⊗[F] E => projV v X a i) = fun X =>
      (coordH (Fv F v) b).symm (fun k => (coordH (Af F) b (X a i) k) v) := by
    funext X
    apply (coordH (Fv F v) b).injective
    rw [Homeomorph.apply_symm_apply]
    funext k
    exact coord_projV v b X a i k
  rw [h]
  refine (coordH (Fv F v) b).symm.continuous.comp (continuous_pi fun k => ?_)
  exact (RestrictedProduct.continuous_eval v).comp ((continuous_apply k).comp
    ((coordH (Af F) b).continuous.comp ((continuous_apply i).comp (continuous_apply a))))
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.PureSB

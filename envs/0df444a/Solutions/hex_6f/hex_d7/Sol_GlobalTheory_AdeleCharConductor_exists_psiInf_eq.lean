-- Prove2me | solution 1 for GlobalTheory.AdeleCharConductor.exists_psiInf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:28:48.845672+00:00
-- url     : https://prove2.me/submissions/88c3f72e-0354-4522-906d-9d4f3ca997b2

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Theorems.hex_9d.hex_0a.Thm_GlobalTheory_AdeleCharConductor_exists_freq
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdeleCharConductor
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.AdeleCharConductor
theorem _root_.solution [IsTotallyReal F] {ψ : AddChar (AF F) ℂ} (h : IsCharAF F ψ) :
    ∃ lam : InfinitePlace F → ℝ, ∀ x : Ainf F, psiInf F ψ x = Complex.exp (2 * Real.pi * Complex.I *
      ((∑ w, lam w * (InfinitePlace.Completion.extensionEmbedding w (x w)).re : ℝ) : ℂ)) := by
  let g : (InfinitePlace F → ℝ) → Ainf F := fun y w =>
    (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).symm (y w)
  have hg : Continuous g := continuous_pi fun w =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal w)).symm.continuous.comp
      (continuous_apply w)
  have hp : Continuous fun y : Ainf F => pairA F y 0 := Continuous.prodMk continuous_id continuous_const
  obtain ⟨lam, hlam⟩ := exists_freq (fun y => psiInf F ψ (g y)) ((h.1.comp hp).comp hg)
    (by
      have : g 0 = 0 := funext fun w => map_zero _
      show ψ (pairA F (g 0) 0) = 1
      rw [this]
      exact ψ.map_zero_eq_one)
    (fun x y => by
      have : g (x + y) = g x + g y := funext fun w => map_add _ _ _
      show ψ (pairA F (g (x + y)) 0) = ψ _ * ψ _
      rw [this, ← AddChar.map_add_eq_mul]
      exact congrArg ψ (Prod.ext rfl (add_zero _).symm))
    (fun x => h.2.1 _)
  refine ⟨lam, fun x => ?_⟩
  rw [← hlam]
  congr 1
  funext w
  show x w = (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w)).symm _
  rw [RingEquiv.eq_symm_apply, InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (IsTotallyReal.isReal w) (x w)))
end GlobalTheory.AdeleCharConductor

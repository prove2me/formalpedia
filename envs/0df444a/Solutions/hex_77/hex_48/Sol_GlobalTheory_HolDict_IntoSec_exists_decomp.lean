-- Prove2me | solution 1 for GlobalTheory.HolDict.IntoSec.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:38.597552+00:00
-- url     : https://prove2.me/submissions/5b71954d-4c2c-49ba-a34f-8ea45a82b1e2

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_af.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionOfBoundedHolomorphicForm
import Theorems.hex_d2.hex_cb.Thm_GlobalTheory_HolDict_IntoSec_orth_det
import Theorems.hex_ee.hex_9f.Thm_GlobalTheory_HolDict_IntoSec_uh_det
import Theorems.hex_a8.hex_31.Thm_GlobalTheory_HolDict_IntoSec_uh_mul
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_HolDict_IntoSec_uh_inv
import Theorems.hex_d7.hex_d5.Thm_GlobalTheory_HolDict_GS_smooth_gramSchmidt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.IntoSec
variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.HolDict.IntoSec
theorem _root_.solution (Hm : ι → Mt n) (q : ι → ℕ) (x₀ : ι → Mt n) (h₀ : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ))
    (A : ι → Mt n) (hA : A ∈ UG Hm) (y : ι → Fin n → Fin n → ℂ) (hy : y ∈ frDoms Hm q) :
    ∃ u ∈ UG Hm, ∃ b : ι → Mt n, (∀ τ, UpT (b τ)) ∧ ∀ τ, Matrix.of (y τ) = A τ * u τ * x₀ τ * b τ := by
  have hH : ∀ τ, (Hm τ).det ≠ 0 := fun τ => (orth_det (h₀ τ)).2
  have hx : ∀ τ, (x₀ τ).det ≠ 0 := fun τ => (orth_det (h₀ τ)).1
  have hAd : ∀ τ, (A τ).det ≠ 0 := fun τ => uh_det (hH τ) (hA τ)
  choose β hβ using fun τ => GlobalTheory.HolDict.GS.smooth_gramSchmidt n (Hm τ) (q τ) (x₀ τ) (h₀ τ)
  refine ⟨fun τ => (A τ)⁻¹ * (Matrix.of (y τ) * (Matrix.of (β τ (y τ)))⁻¹ * (x₀ τ)⁻¹),
    fun τ => uh_mul (uh_inv (hH τ) (hA τ)) ((hβ τ).2 _ (hy τ)).2, fun τ => Matrix.of (β τ (y τ)),
    fun τ => ((hβ τ).2 _ (hy τ)).1, fun τ => ?_⟩
  rw [mul_nonsing_inv_cancel_left _ _ (hAd τ).isUnit, nonsing_inv_mul_cancel_right _ _ (hx τ).isUnit,
    nonsing_inv_mul_cancel_right _ _ ((hβ τ).2 _ (hy τ)).1.1.isUnit]
end GlobalTheory.HolDict.IntoSec

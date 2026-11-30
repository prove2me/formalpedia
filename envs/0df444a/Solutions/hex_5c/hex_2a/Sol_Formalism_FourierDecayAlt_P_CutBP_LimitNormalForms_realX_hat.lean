-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.realX_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:55:36.01907+00:00
-- url     : https://prove2.me/submissions/080781b8-7b28-41a8-bfae-3cf08bc8baca

import Definitions.hex_3e.hex_09.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_OpLocal
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Theorems.hex_b5.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_mul
import Theorems.hex_16.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_smul
import Theorems.hex_81.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_sub
import Theorems.hex_80.hex_41.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_sum
import Theorems.hex_a4.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_realX_of_isTr
import Theorems.hex_c6.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_SSn_mem
import Theorems.hex_55.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_SSns_mem
import Theorems.hex_b1.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_kap_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
variable {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)} {L : R.LevelData (MA.A P (MA.DQ P)) P.r} {o κ : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution (h1 : ResidueSplittingModelAlgebra) (h2 : MirrorResidueSplittingModelAlgebra) (h3 : JDHatLagrange) (h4 : JDHatNodes)
    (hL : MA.IsModelLevel P (MA.DQ P) L) (hA : ∀ y : ℂ, IsTr P Bs e (L.Ahat y) ∧ IsTr P Bs e (L.Ahatv y))
    (hR : ∀ y : ℝ, IsTr P Bs e (RhM P L y) ∧ IsTr P Bs e (RhvM P L y)) :
    ∀ X ∈ MA.hatSet P L, RealX P Bs e L (2 * P.r + P.k + 1) ((P.r + 1) * (2 * P.r + P.k + 1)) X := by
  intro X hX
  obtain ⟨ν, hinj, hreg⟩ := h4 P
  rcases hX with (((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨y, rfl⟩)
  · exact realX_of_isTr (hA y).1
  · rw [(h3 P L ν hinj y).1]
    refine realX_sum _ _ fun j _ => realX_smul _ ?_
    rw [h1 P L hL (ν j) (hreg j)]
    refine realX_sub (realX_mul (jdh_kap_mem _ L _) (realX_of_isTr (hR (ν j)).1)) (realX_sum _ _ fun l hl => ?_)
    refine realX_mul ?_ (realX_of_isTr (hA _).1)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (jdh_kap_mem _ L _) (jdh_SSn_mem _ L l hl)) (jdh_kap_mem _ L _)
  · exact realX_of_isTr (hA y).2
  · rw [(h3 P L ν hinj y).2]
    refine realX_sum _ _ fun j _ => realX_smul _ ?_
    rw [h2 P L hL (ν j) (hreg j)]
    refine realX_sub (realX_mul (jdh_kap_mem _ L _) (realX_of_isTr (hR (ν j)).2)) (realX_sum _ _ fun l hl => ?_)
    refine realX_mul ?_ (realX_of_isTr (hA _).2)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (jdh_kap_mem _ L _) (jdh_kap_mem _ L _)) (jdh_SSns_mem _ L l hl)
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms

-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerD.good_domain_plane_wave
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:14.565925+00:00
-- url     : https://prove2.me/submissions/bcaa37d3-97f2-462b-87c1-40003bb092b8

import Definitions.hex_8e.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SendsToAlgMulAlg
import Definitions.hex_f9.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueSquareIntegrablePositiveRank
import Theorems.hex_07.hex_5b.Thm_Formalism_FourierDecayAlt_P5_HerC_norm_fsv
import Theorems.hex_8c.hex_75.Thm_Formalism_FourierDecayAlt_P5_HerC_unimodular_multiplier_preserves_L2
import Theorems.hex_0d.hex_c0.Thm_Formalism_FourierDecayAlt_P5_HerD_UUw_mem
import Theorems.hex_75.hex_17.Thm_Formalism_FourierDecayAlt_P5_HerD_io_apply_mul
import Theorems.hex_7f.hex_ae.Thm_Formalism_FourierDecayAlt_P5_HerD_mem_bot_alg
import Theorems.hex_d3.hex_87.Thm_Formalism_FourierDecayAlt_P5_HerD_mul_io_apply
import Theorems.hex_a7.hex_71.Thm_Formalism_FourierDecayAlt_P5_HerD_rr_io_wave
import Theorems.hex_7b.hex_9c.Thm_Formalism_FourierDecayAlt_P5_HerD_sendsTo_alg_mul_alg
import Theorems.hex_5c.hex_e9.Thm_Formalism_FourierDecayAlt_P5_HerD_star_entSub
import Theorems.hex_ff.hex_af.Thm_Formalism_FourierDecayAlt_P5_HerD_waveQQ_castSucc
import Theorems.hex_73.hex_b0.Thm_Formalism_FourierDecayAlt_P5_waveCommQQAll
import Theorems.hex_45.hex_aa.Thm_Formalism_FourierDecayAlt_P5_waveSiteAll
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mul_io_apply
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_72.hex_cc.Thm_Formalism_FourierDecayAlt_P_Wd7_mul_io_apply
import Theorems.hex_48.hex_ad.Thm_Formalism_FourierDecayAlt_P_Wd8_mul_io_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P5.HerD
theorem _root_.solution (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r)) [SFinite μ]
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)
    (hD : IsData P z z' π π' X μ L st l0) (l : Fin P.r) (hl : l.castSucc = 0) (s : ℂ)
    (Wv Wv' : Module.End ℂ (RadSp P.k P.r z z' π π'))
    (h1 : multiplicationOperator Wv (fun c _ => fsv s (c l))) (h2 : multiplicationOperator Wv' (fun c _ => fsv (-s) (c l)))
    (v : RadSp P.k P.r z z' π π') (hv : v ∈ gd0 S P z z' π π' μ hD.2.1 L st l0) :
    Wv v ∈ gd0 S P z z' π π' μ hD.2.1 L st l0 := by
  obtain ⟨hvl, hvR⟩ := hv
  refine ⟨unimodular_multiplier_preserves_L2 μ hD.2.1 h1 (fun c _ => norm_fsv _ _) v hvl, fun w hw a b => ?_⟩
  have hC := Formalism.FourierDecayAlt.P5.waveCommQQAll Wp Wq P z z' π π' X μ L st l0 hD l s Wv Wv' h1 h2
  have hWQ := waveQQ_castSucc X L st hD.2.2.1 l s Wv Wv' h1 h2 hC
  rw [hl] at hWQ
  obtain ⟨hWave, -⟩ := Formalism.FourierDecayAlt.P5.waveSiteAll Wp Wq P z z' π π' X L hD.2.2.1 l s Wv Wv' h1 h2
  have hrr := rr_io_wave (QQi L st 0) (mkP Wv Wv') (mkP Wv' Wv) s w hWave hWQ hw.1.1
  have he := congrFun (congrFun hrr a) b
  rw [mul_io_apply, io_apply_mul] at he
  have hM : ((star (UUw s w) * RRw (QQi L st 0) w * UUw s w : SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π'))) a b) ∈
      sendsTo (squareIntegrableSmoothSubmoduleGL P.k P.r z z' π π' μ hD.2.1) v := by
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Submodule.sum_mem _ fun c _ => ?_
    obtain ⟨α, hα⟩ := mem_bot_alg (star_entSub (UUw_mem (A := Pr (RadSp P.k P.r z z' π π')) (𝒜 := ⊥) s w) a c)
    obtain ⟨β, hβ⟩ := mem_bot_alg (UUw_mem (A := Pr (RadSp P.k P.r z z' π π')) (𝒜 := ⊥) s w d b)
    rw [hα, hβ]
    exact sendsTo_alg_mul_alg _ v (hvR w hw c d) α β
  have e : ((RRi L st 0 w) a b).1 (Wv v) = Wv ((((star (UUw s w) * RRw (QQi L st 0) w * UUw s w : SlopeTestRemainingChoices S (Pr (RadSp P.k P.r z z' π π'))) a b)).1 v) :=
    congrArg (fun x : Pr (RadSp P.k P.r z z' π π') => x.1 v) he
  rw [e]
  exact unimodular_multiplier_preserves_L2 μ hD.2.1 h1 (fun c _ => norm_fsv _ _) _ hM
end Formalism.FourierDecayAlt.P5.HerD

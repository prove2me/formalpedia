-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rAdj_mulPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:50:05.294231+00:00
-- url     : https://prove2.me/submissions/3ff02ae2-bf9a-4f68-bd67-441f9c19052a

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
import Theorems.hex_ad.hex_06.Thm_Formalism_FourierDecayAlt_P_CutSE_hsVec_smul_rd
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (μ : Measure (Mt k r)) (W W' : Module.End ℂ (RadSp k r z z' π π')) (m : (Fin r → ℂ) → ℂ)
    (hW : ∀ (Φ : RadSp k r z z' π π') c g, (W Φ : Fn k r (Wq →L[ℂ] Wp)) c g = m c • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g)
    (hW' : ∀ (Φ : RadSp k r z z' π π') c g,
      (W' Φ : Fn k r (Wq →L[ℂ] Wp)) c g = conj (m c) • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g) :
    RAdj μ (mkP W W') ∧ RAdj μ (mkP W' W) := by
  have ht : ∀ (V : Module.End ℂ (RadSp k r z z' π π')) (m' : (Fin r → ℂ) → ℂ),
      (∀ (Φ : RadSp k r z z' π π') c g, (V Φ : Fn k r (Wq →L[ℂ] Wp)) c g = m' c • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g) →
      ∀ Ψ, RTest Ψ → RTest (V Ψ) := by
    rintro V m' hV Ψ ⟨K, hK, hKD, h0⟩
    exact ⟨K, hK, hKD, fun x hx => by rw [hV, h0 x hx, smul_zero]⟩
  have h1 : ∀ Φ Ψ : RadSp k r z z' π π', radIp μ (W Φ) Ψ = radIp μ Φ (W' Ψ) := by
    intro Φ Ψ
    unfold radIp
    congr 1; funext c; congr 1; funext x
    rw [hW, hW', hsVec_smul_rd, hsVec_smul_rd, inner_smul_left, inner_smul_right]
  have h2 : ∀ Φ Ψ : RadSp k r z z' π π', radIp μ (W' Φ) Ψ = radIp μ Φ (W Ψ) := by
    intro Φ Ψ
    unfold radIp
    congr 1; funext c; congr 1; funext x
    rw [hW, hW', hsVec_smul_rd, hsVec_smul_rd, inner_smul_left, inner_smul_right, Complex.conj_conj]
  exact ⟨⟨ht W m hW, ht W' _ hW', fun Φ Ψ _ => h1 Φ Ψ, fun Φ Ψ _ => h2 Φ Ψ⟩,
    ⟨ht W' _ hW', ht W m hW, fun Φ Ψ _ => h2 Φ Ψ, fun Φ Ψ _ => h1 Φ Ψ⟩⟩
end Formalism.FourierDecayAlt.P.CutSE

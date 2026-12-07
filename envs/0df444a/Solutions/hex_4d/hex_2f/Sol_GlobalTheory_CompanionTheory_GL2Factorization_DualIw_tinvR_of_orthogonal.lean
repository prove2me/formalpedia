-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.DualIw.tinvR_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:03.137525+00:00
-- url     : https://prove2.me/submissions/7b1112ee-7ab6-47ed-bb65-19e1f417ba19

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_49.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Weyl3TransposeInvEmbeddingIwasawa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.DualIw
namespace GlobalTheory.CompanionTheory.GL2Factorization.DualIw
theorem _root_.solution {n : ℕ} (g : GL (Fin n) ℝ) (hg : g.val * g.valᵀ = 1) :
    GL2LocalData.tinvR g = g := by
  apply Units.ext
  show (g⁻¹ : GL (Fin n) ℝ).val.transpose = g.val
  have h : (g⁻¹ : GL (Fin n) ℝ).val = g.valᵀ := by
    have h1 : (g⁻¹ : GL (Fin n) ℝ).val * g.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    calc (g⁻¹ : GL (Fin n) ℝ).val = (g⁻¹ : GL (Fin n) ℝ).val * (g.val * g.valᵀ) := by
          rw [hg, Matrix.mul_one]
      _ = g.valᵀ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [h, Matrix.transpose_transpose]
end GlobalTheory.CompanionTheory.GL2Factorization.DualIw

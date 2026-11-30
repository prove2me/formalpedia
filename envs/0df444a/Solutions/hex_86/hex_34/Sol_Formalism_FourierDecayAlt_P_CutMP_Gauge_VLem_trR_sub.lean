-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.trR_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:12:47.140335+00:00
-- url     : https://prove2.me/submissions/513f6d1c-7ed2-4011-96ad-df325e0493bd

import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_63.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGRawSmooth
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Theorems.hex_1a.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_rawR_smul
import Theorems.hex_18.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_smul
import Theorems.hex_59.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_trR_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable (P : M.Par)
variable {P} (μ : ℂ → Matrix (Fin (P.k + 1)) (Fin (P.k + 1)) ℂ) (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp))
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
theorem _root_.solution (Φ Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) (hΦ : ∀ ρ, rawR P μ e Φ ρ ∈ MA.smSub P.r P.TT)
    (hΨ : ∀ ρ, rawR P μ e Ψ ρ ∈ MA.smSub P.r P.TT) : trR P μ e (Φ - Ψ) = trR P μ e Φ - trR P μ e Ψ := by
  have hΨ' : ∀ ρ, rawR P μ e ((-1 : ℂ) • Ψ) ρ ∈ MA.smSub P.r P.TT := fun ρ => by
    rw [rawR_smul]; exact Subalgebra.smul_mem _ (hΨ ρ) _
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Ψ, trR_add μ e _ _ hΦ hΨ', trR_smul, neg_one_smul, ← sub_eq_add_neg]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem

-- Prove2me | solution 2 for GlobalTheory.T.hermitianFormRealCoordinateMatrix_hermitian_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:47.612501+00:00
-- url     : https://prove2.me/submissions/794a83bd-5030-4278-a625-536eff45618b

import Mathlib
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_75.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormRealCoordinateMatrixHermitianDetNeZStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_19.hex_cf.Thm_GlobalTheory_RealWeilF_HMF_herm_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
      (HMF JS JT ξ₀ (fun w : InfinitePlace F => (B.emb w).1))ᴴ = HMF JS JT ξ₀ (fun w : InfinitePlace F => (B.emb w).1) ∧ (HMF JS JT ξ₀ (fun w : InfinitePlace F => (B.emb w).1)).det ≠ 0 := by
  first | exact @GlobalTheory.RealWeilF.HMF_herm_det | exact GlobalTheory.RealWeilF.HMF_herm_det | (intros; apply GlobalTheory.RealWeilF.HMF_herm_det <;> assumption)
end _root_.GlobalTheory.T

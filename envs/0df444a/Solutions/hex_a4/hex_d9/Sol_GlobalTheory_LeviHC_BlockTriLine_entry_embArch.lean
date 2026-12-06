-- Prove2me | solution 1 for GlobalTheory.LeviHC.BlockTriLine.entry_embArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:16:41.92869+00:00
-- url     : https://prove2.me/submissions/4ade2c98-caf0-4311-b4a0-580d2d1c3755

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Theorems.hex_3c.hex_e5.Thm_GlobalTheory_LeviHC_BlockTriLine_mat_embArch_sub_one
import Theorems.hex_25.hex_20.Thm_GlobalTheory_LeviHC_BlockTriLine_incM_mul_map_mul
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_LeviHC_BlockTriLine_map_infEmb_conj
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e4.hex_15.Thm_GlobalTheory_Mem_VolExists_infEmb_bijective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.BlockTriLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {w : InfinitePlace F}
namespace GlobalTheory.LeviHC.BlockTriLine
theorem _root_.solution (h : IsCMExt F E σ) (τ : EmbOver E w) {m : ℕ} (R : Matrix (Fin m) (Fin n) E)
    (Q : Matrix (Fin n) (Fin m) E) (b : Fin m → ℕ) (s : ℕ) (y : GArch σ J w)
    (hy : ∀ i j, b j < b i + s → (R.map τ.1 * (GlobalTheory.Orb.archMat σ J τ y - 1) * Q.map τ.1 : Matrix (Fin m) (Fin m) ℂ) i j = 0) :
    ∀ i j, b j < b i + s →
      (incM F R * (((embArch σ J w y).1 : GL (Fin n) (AE F E)).1 - 1 : Matrix (Fin n) (Fin n) (AE F E)) * incM F Q :
        Matrix (Fin m) (Fin m) (AE F E)) i j = 0 := by
  intro i j hij
  rw [mat_embArch_sub_one, incM_mul_map_mul, Matrix.map_apply]
  have h0 : (R.map (inclR (F := F) w.Completion) * ((y.1 : GL (Fin n) (w.Completion ⊗[F] E)).1 - 1) *
      Q.map (inclR (F := F) w.Completion) : Matrix (Fin m) (Fin m) (w.Completion ⊗[F] E)) i j = 0 := by
    apply (infEmb_bijective h τ).1
    rw [map_zero, ← hy i j hij, ← map_infEmb_conj τ R Q y]
    rfl
  rw [h0, map_zero]
end GlobalTheory.LeviHC.BlockTriLine

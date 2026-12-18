-- Prove2me | solution 1 for GlobalTheory.MixWSiegel.actB_vecMulVec_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:34:45.806318+00:00
-- url     : https://prove2.me/submissions/04cb775b-721b-40ec-9f37-fcaf76a98098

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantFormStatement
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsAdaptedPlaneStatement
import Definitions.hex_a6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneInductionStatement
import Definitions.hex_cb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatStatement
import Definitions.hex_48.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatAltBis
import Definitions.hex_9a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaarStatement
import Definitions.hex_6f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionArchimedean
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixWSiegel
namespace GlobalTheory.MixWSiegel
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n a : ℕ} {J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)} (p : UG (cA σ) J)
    (t : GL (Fin n) (AE F E))
    (hpt : ((p : GL (Fin n ⊕ Fin n) (AE F E)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) * diagCols (Fin n) =
      diagCols (Fin n) * (t : Matrix (Fin n) (Fin n) (AE F E))) (u : Fin a → AE F E) (y : Fin n → AE F E) :
    actB (cA σ) p (Matrix.vecMulVec u (Sum.elim ((((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E))) *ᵥ y)
      ((((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E))) *ᵥ y))) = Matrix.vecMulVec u (Sum.elim y y) := by
  have hd : ∀ z : Fin n → AE F E, Sum.elim z z = (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) *ᵥ z :=
    fun z => by rw [diagCols, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  have ht : (t : Matrix (Fin n) (Fin n) (AE F E)) * ((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hpt' : ((p : GL (Fin n ⊕ Fin n) (AE F E)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) *
      (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) =
      (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) * (t : Matrix (Fin n) (Fin n) (AE F E)) := hpt
  have h1 : ((p : GL (Fin n ⊕ Fin n) (AE F E)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) *ᵥ
      Sum.elim ((((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E))) *ᵥ y)
        ((((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E))) *ᵥ y) = Sum.elim y y := by
    rw [hd, Matrix.mulVec_mulVec, hpt', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec y (t : Matrix (Fin n) (Fin n) (AE F E)),
      ht, Matrix.one_mulVec, ← hd]
  unfold actB
  rw [Matrix.vecMulVec_mul, Matrix.vecMul_transpose, h1]
end GlobalTheory.MixWSiegel

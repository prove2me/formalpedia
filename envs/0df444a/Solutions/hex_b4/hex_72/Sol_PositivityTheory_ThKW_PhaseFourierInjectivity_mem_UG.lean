-- Prove2me | solution 1 for PositivityTheory.ThKW.PhaseFourierInjectivity.mem_UG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:02:49.280302+00:00
-- url     : https://prove2.me/submissions/8774d43d-0982-45b3-a01a-01e7a3593f2a

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilTransportAdelicSchwartzCmExtension
import Definitions.hex_36.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportWeilDatumCmExtensionStatement
import Definitions.hex_44.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedEqDiagonalLagrangianThetaIntegralStatement
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_b8.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_InvHerm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.PhaseFourierInjectivity
open PositivityTheory.ThKW.ModulusFactorDefinition
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKW.PhaseFourierInjectivity
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (h : GAF σ J) : matHomF σ J h ∈ UG (cA σ) (incM F Jᵀ) := by
  have h1 : ((mtF σ J h).map (sigR (AF F) σ))ᵀ * JR (AF F) J * mtF σ J h = JR (AF F) J := h.2
  have h2 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc] at h2
  have e : (mtF σ J h).map (cA σ) = (mtF σ J h).map (sigR (AF F) σ) := by
    ext i j
    exact GlobalTheory.TransportF.cA_eq σ _
  show (mtF σ J h)ᵀ * incM F Jᵀ * (mtF σ J h).map (cA σ) = incM F Jᵀ
  rw [e]
  exact h2
end PositivityTheory.ThKW.PhaseFourierInjectivity

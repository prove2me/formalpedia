-- Prove2me | solution 2 for PositivityTheory.ThKH.Evl.invol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:07:16.918042+00:00
-- url     : https://prove2.me/submissions/e4916ae5-6319-4f1a-b538-af6cc1eadced

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_6f.hex_c6.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlDual
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f1.hex_72.Thm_PositivityTheory_ThK_Vac_sigma_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Evl
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
theorem _root_.solution (h : IsCMExt F E σ) (z : E) : σ (σ z) = z := by
  first
  | exact (PositivityTheory.ThK.Vac.sigma_sigma h z)
  | (intros; exact (PositivityTheory.ThK.Vac.sigma_sigma h z))
  | (apply PositivityTheory.ThK.Vac.sigma_sigma <;> first | assumption | infer_instance)

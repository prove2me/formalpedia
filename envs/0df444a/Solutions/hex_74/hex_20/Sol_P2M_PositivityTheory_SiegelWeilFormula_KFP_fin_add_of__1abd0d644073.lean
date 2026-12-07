-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_KFP_fin_add_of__1abd0d644073
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:23.688636+00:00
-- url     : https://prove2.me/submissions/17250ea0-1dd0-4e4a-9313-18546a98dac4

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_0e.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinRealAdSmul
import Theorems.hex_52.hex_00.Thm_PositivityTheory_SiegelWeilFormula_KFP_crdA_add
import Theorems.hex_74.hex_2a.Thm_PositivityTheory_SiegelWeilFormula_KFP_sndA_crd_of
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
namespace PositivityTheory.SiegelWeilFormula.KFP
theorem _root_.solution (R : RD d) {Z : Mx F E d.m d.n} (hZ : finOne F • Z = 0) (X : Mx F E d.m d.n) :
    fin d (X + Z) = fin d X := by
  funext k
  show (d.crd (X + Z) k).2 = (d.crd X k).2
  rw [crdA_add]
  show (d.crd X k).2 + (d.crd Z k).2 = (d.crd X k).2
  rw [sndA_crd_of Z hZ k, add_zero]
end PositivityTheory.SiegelWeilFormula.KFP

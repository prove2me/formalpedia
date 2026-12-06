-- Prove2me | solution 2 for PositivityTheory.RgUd.Exp.Asm.asmThetaGU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:22.597311+00:00
-- url     : https://prove2.me/submissions/ddaa80c7-add1-4c35-8c96-2c8267ad768f

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Theorems.hex_9d.hex_10.Thm_PositivityTheory_RgUd_Exp_Asm_asmGeneric
import Theorems.hex_b5.hex_cb.Thm_PositivityTheory_RgUd_Exp_Asm_asmUnitComp
import Theorems.hex_d2.hex_09.Thm_PositivityTheory_RgUd_Exp_Asm_asmInd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_GenericUnitary_isUnitarisable_of_equiv
import Theorems.hex_68.hex_a9.Thm_GlobalTheory_LocalThetaGL_isUnitarisable_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Exp.Asm
theorem _root_.solution (hT : ThetaProd k) (hF : ThetaFacts k) {r t : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W)
    (hA : IsSmooth A) (hB : IsSmooth B) (hG : IsGeneric (prod₂ A B)) (hU : IsUnitarisable (prod₂ A B)) :
    IsGeneric (prod₂ (B.comp (Zc.Cos.thetaW k t)) (A.comp (Zc.Cos.thetaW k r))) ∧
      IsUnitarisable (prod₂ (B.comp (Zc.Cos.thetaW k t)) (A.comp (Zc.Cos.thetaW k r))) := by
  obtain ⟨Θ⟩ := hT r t V W A B hA hB
  have hG2 : IsGeneric ((prod₂ A B).comp (Zc.Cos.thetaW k (r + t))) := hF.1 _ _ _ hG
  have hU2 : IsUnitarisable ((prod₂ A B).comp (Zc.Cos.thetaW k (r + t))) := asmUnitComp _ _ hU
  exact asmInd (add_comm t r) (asmGeneric hG2 Θ) (GlobalTheory.GenericUnitary.isUnitarisable_of_equiv Θ hU2)
end PositivityTheory.RgUd.Exp.Asm

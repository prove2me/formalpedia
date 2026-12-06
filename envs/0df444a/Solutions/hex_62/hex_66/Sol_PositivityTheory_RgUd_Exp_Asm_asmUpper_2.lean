-- Prove2me | solution 2 for PositivityTheory.RgUd.Exp.Asm.asmUpper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:12.600226+00:00
-- url     : https://prove2.me/submissions/1ef224ee-3931-4a8f-bd18-65a3d30d474b

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Theorems.hex_ed.hex_db.Thm_PositivityTheory_RgUd_Exp_Asm_asmNormInv
import Theorems.hex_78.hex_a3.Thm_PositivityTheory_RgUd_Exp_Asm_asmThetaGU
import Theorems.hex_4e.hex_57.Thm_PositivityTheory_RgUd_Exp_Asm_asmSmoothTheta
import Theorems.hex_e8.hex_84.Thm_PositivityTheory_RgUd_Exp_Asm_asmPair
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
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
theorem _root_.solution (hL : ExpLow k) (hT : ThetaProd k) (hF : ThetaFacts k) (z y : IrrGL k) {N : ℕ}
    (hd3 : ∑ a, (![z, y] a).1 = N) (hG : IsGeneric (prodIrr ![z, y] hd3))
    (hU : IsUnitarisable (prodIrr ![z, y] hd3)) (hy : 1 ≤ y.1) (ω : kˣ →* ℂˣ) (s : ℝ) (hm : 0 < z.1)
    (hω : HasCentralChar z.rep ω) (hn : ∀ w, ‖(ω w : ℂ)‖ = nabs k w ^ ((z.1 : ℝ) * s)) : -1 / 2 < -s := by
  have hgu := asmPair z y hd3 hG hU
  have hgu2 := asmThetaGU hT hF z.rep y.rep z.2.rep.smooth y.2.rep.smooth hgu.1 hgu.2
  have hc : HasCentralChar (z.rep.comp (Zc.Cos.thetaW k z.1)) ω⁻¹ := hF.2 _ _ _ _ hω
  have hn2 : ∀ w, ‖((ω⁻¹ : kˣ →* ℂˣ) w : ℂ)‖ = nabs k w ^ ((z.1 : ℝ) * -s) := asmNormInv ω _ _ hn
  exact hL y.1 z.1 _ _ (y.rep.comp (Zc.Cos.thetaW k y.1)) (z.rep.comp (Zc.Cos.thetaW k z.1)) ω⁻¹ (-s) hy hm
    (asmSmoothTheta _ y.2.rep.smooth) (asmSmoothTheta _ z.2.rep.smooth) hgu2.1 hgu2.2 hc hn2
end PositivityTheory.RgUd.Exp.Asm

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.FibKer.eq_zero_of_fibV_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:31.462589+00:00
-- url     : https://prove2.me/submissions/a8ec02a8-c516-41f4-9f63-fbc7a70bd3be

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_8d.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedVanishingOnCompact
import Theorems.hex_66.hex_c2.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibKer_exists_hpg_mid_levi
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_21.hex_64.Thm_PI_UnitaryGroupMassFormula_QmMove_midV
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibKer
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (i t : ℕ) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (τ : Representation ℂ (Mir k i) V) (σ : Representation ℂ (GL (Fin t) k) W)
    (a : cIndSpace (HPG k i t) (hRep τ σ)),
    (∀ κ ∈ GlobalTheory.SplitWeil.KO k (Fin (i + t)), fibV a κ = 0) → a = 0 := by
  intro k _ _ _ _ i t V W _ _ _ _ τ σ a ha
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext p
  obtain ⟨h, hh, κ, hκ, v, rfl⟩ := GlobalTheory.CompanionTheory.BZPsiPG.FibKer.exists_hpg_mid_levi k i t p
  have hfe : a.1.1.1 (h * (GlobalTheory.CompanionTheory.BZPsiPG.uM k (i + t) (GlobalTheory.CompanionTheory.BZPsiPG.midV k i t v) *
      GlobalTheory.BZMir.levi k (i + t) κ)) =
      GlobalTheory.CompanionTheory.BZPsiPG.hRep τ σ ⟨h, hh⟩ (a.1.1.1 (GlobalTheory.CompanionTheory.BZPsiPG.uM k (i + t)
        (GlobalTheory.CompanionTheory.BZPsiPG.midV k i t v) * GlobalTheory.BZMir.levi k (i + t) κ)) :=
    a.1.1.2 ⟨h, hh⟩ _
  have hz : a.1.1.1 (GlobalTheory.CompanionTheory.BZPsiPG.uM k (i + t) (GlobalTheory.CompanionTheory.BZPsiPG.midV k i t v) *
      GlobalTheory.BZMir.levi k (i + t) κ) = 0 := congrFun (ha κ hκ) v
  show a.1.1.1 _ = (0 : V ⊗[ℂ] W)
  rw [hfe, hz, map_zero]
end GlobalTheory.CompanionTheory.BZPsiPG.FibKer

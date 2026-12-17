-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.QChi.NearWd.congAt_of_near_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:03.582773+00:00
-- url     : https://prove2.me/submissions/561e2a77-0944-40b5-86d4-4946baa70804

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGroupCharacterInverseTypeAtLifts
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Definitions.hex_33.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeInvOfPosDepth
import Definitions.hex_4b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBoth
import Definitions.hex_32.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongAtOfNearSame
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_18.hex_5b.Thm_GlobalTheory_CongProd_congAt_mul_prod
import Theorems.hex_82.hex_00.Thm_GlobalTheory_TwU_congAt_inv_pos_depth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.QChi GlobalTheory.Mem.Col2.QChi.NearWd
namespace GlobalTheory.Mem.Col2.QChi.NearWd
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
    (Q : HeightOneSpectrum (𝓞 E)) (n : ℕ) (hn : 1 ≤ n) (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (k k' : GL (Fin N) E)
    (h : GlobalTheory.TwU.NearAt Q n y k) (h' : GlobalTheory.TwU.NearAt Q n y k') : GlobalTheory.TwU.CongAt Q n (GlobalTheory.TwU.ratA F (k⁻¹ * k')) := by
  have e : GlobalTheory.TwU.ratA F (k⁻¹ * k') = (y⁻¹ * GlobalTheory.TwU.ratA F k)⁻¹ * (y⁻¹ * GlobalTheory.TwU.ratA F k') := by
    rw [map_mul, map_inv]; group
  rw [e]
  exact GlobalTheory.CongProd.congAt_mul_prod _ _ _ _ _ _ _ (GlobalTheory.TwU.congAt_inv_pos_depth _ _ _ _ _ _ hn h) h'
end GlobalTheory.Mem.Col2.QChi.NearWd

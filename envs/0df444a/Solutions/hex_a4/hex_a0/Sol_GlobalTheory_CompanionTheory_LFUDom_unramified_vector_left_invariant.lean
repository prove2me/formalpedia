-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.unramified_vector_left_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:55:02.979403+00:00
-- url     : https://prove2.me/submissions/315f1347-c5d7-45ff-b04d-8918da73e547

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_22.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeGlTwoTranslateStatement
import Definitions.hex_d5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralZeroStatement
import Definitions.hex_03.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralValueStatement
import Definitions.hex_c8.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductSupportStatement
import Definitions.hex_da.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegralStatement
import Definitions.hex_c2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightCosetDecompositionStatement
import Definitions.hex_5f.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExistsStatement
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosetsStatement
import Definitions.hex_0d.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DigitCharacterSumValuesStatement
import Definitions.hex_d9.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRowRepFactorizationStatement
import Definitions.hex_fc.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHoldsStatement
import Definitions.hex_74.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTorusValueFormulaHoldsStatement
import Definitions.hex_6c.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPowerStatement
import Definitions.hex_46.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPowerStatement
import Definitions.hex_13.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRepStatement
import Definitions.hex_e1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIffStatement
import Definitions.hex_51.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDominantEvaluation
import Theorems.hex_d3.hex_32.Thm_P2M_GlobalTheory_CompanionTheory_LFUDom_mp_mul__df5e26337a50
import Theorems.hex_74.hex_5e.Thm_GlobalTheory_CompanionTheory_LFUDom_standard_character_trivial_integers
import Theorems.hex_ae.hex_05.Thm_GlobalTheory_CompanionTheory_LFNe_mp_det_eq_one
import Theorems.hex_26.hex_85.Thm_GlobalTheory_T_local_inner_product_left_integral
import Theorems.hex_90.hex_92.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
local notation "ϖ" => (GLnLocal.uniformizer F : F)
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) (ν : Fˣ →* ℂˣ) (l : Fin 3 → ℤ)
    {κ : GL (Fin 2) F} (hκ : κ ∈ integralGL F 2) (k : GL (Fin 2) F) :
    f1 ψ ν l (κ * k) = f1 ψ ν l k := by
  unfold f1
  rw [mul_assoc κ k, GlobalTheory.T.local_inner_product_left_integral F ψ κ hκ, map_mul GeneralLinearGroup.det κ, mp_mul',
    GlobalTheory.CompanionTheory.LFNe.mp_det_eq_one hκ, one_mul, mul_inv_rev (κ) _]
  congr 2
  exact sphericalWhittaker_mul_right (standard_character_trivial_integers hψ) _ _ ((integralGL F 2).inv_mem hκ)
end GlobalTheory.CompanionTheory.LFUDom

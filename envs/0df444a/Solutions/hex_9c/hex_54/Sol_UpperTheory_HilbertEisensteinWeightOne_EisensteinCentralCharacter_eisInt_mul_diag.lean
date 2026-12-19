-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter.eisInt_mul_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:48:33.332506+00:00
-- url     : https://prove2.me/submissions/5ec30e5f-ed2a-4d2c-be7f-fde8969c32a2

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
import Theorems.hex_2b.hex_89.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinCentralCharacter_thetaS_scalar_diagonal
import Theorems.hex_6f.hex_86.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinCentralCharacter_hchar_diagonal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne
open UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter
theorem _root_.solution [IsTotallyReal F] (ω : HChar F) (Ψ : (Fin 2 → Ad F) → ℂ) (g : GA F 2) (t : {r : ℝ // 0 < r})
    (u : normOneSubgroup F) (k : Fˣ) :
    eisInt ω Ψ g t (u * diagonalToNormOne F k) = eisInt ω Ψ g t u := by
  unfold eisInt
  have h : moduleSection (w0 F) t * ((u * diagonalToNormOne F k : normOneSubgroup F) : Ideles F) =
      diagonal F k * (moduleSection (w0 F) t * (u : Ideles F)) := by
    rw [Subgroup.coe_mul, coe_diagonalToNormOne]
    ac_rfl
  rw [h, map_mul (Matrix.GeneralLinearGroup.scalar (Fin 2)),
    mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) (diagonal F k)), thetaS_scalar_diagonal,
    map_mul ω.1, hchar_diagonal, one_mul]
end UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter

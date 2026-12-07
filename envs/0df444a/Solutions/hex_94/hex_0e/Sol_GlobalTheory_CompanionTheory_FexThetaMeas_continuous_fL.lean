-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexThetaMeas.continuous_fL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:24:01.310375+00:00
-- url     : https://prove2.me/submissions/bf082739-5478-4789-b7dc-62b0663b6c7f

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTwistedLocalThetaInTorus
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoefficientMeasurableBounded
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalThetaCoefficient
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_CompanionTheory_FexThetaMeas_continuous_val_tw
import Theorems.hex_6d.hex_00.Thm_GlobalTheory_CompanionTheory_CtMeas_continuous_ct
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_CompanionTheory_PureTensor_LCC_mul
import Theorems.hex_ab.hex_39.Thm_GlobalTheory_CompanionTheory_SplitRep_Good_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexThetaMeas
namespace GlobalTheory.CompanionTheory.FexThetaMeas
theorem _root_.solution (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K) (v : Pl)
    (L : LM c v) (hL : L.ok) (g : GL (Fin 2) (Qv v)) (ξ : K) : Continuous (fL L g ξ) :=
  (GlobalTheory.CompanionTheory.CtMeas.continuous_ct L).mul (continuous_val_tw K c v L hL g ξ)
end GlobalTheory.CompanionTheory.FexThetaMeas

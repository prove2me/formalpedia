-- Prove2me | solution 1 for GlobalTheory.T.special_datum_central_character_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:24:05.428666+00:00
-- url     : https://prove2.me/submissions/1807b27f-114e-49f8-a95c-97e25801aa08

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialDatumCentralCharacterAtZero
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialDatumCentralCharacterAtZeroStatement
import Theorems.hex_d8.hex_be.Thm_GlobalTheory_CompanionTheory_CenTheta_val_zero_central_sp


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
open GlobalTheory.CompanionTheory.CenTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K) (v : Pl) (m : LM c v), m.ok → m.IsSp → ∀ (a : (Qv v)ˣ) (g : GL (Fin 2) (Qv v)), m.val (dg2 a a * g) 0 = om0 m a * m.val g 0 := by
  first | exact @GlobalTheory.CompanionTheory.CenTheta.val_zero_central_sp | exact GlobalTheory.CompanionTheory.CenTheta.val_zero_central_sp | (intros; apply GlobalTheory.CompanionTheory.CenTheta.val_zero_central_sp <;> assumption)
end _root_.GlobalTheory.T

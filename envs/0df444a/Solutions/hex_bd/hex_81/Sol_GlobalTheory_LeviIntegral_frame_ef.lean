-- Prove2me | solution 1 for GlobalTheory.LeviIntegral.frame_ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:06:55.817838+00:00
-- url     : https://prove2.me/submissions/9587b667-97e8-429f-8226-e88f80084a30

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviElementExists
import Theorems.hex_cd.hex_cd.Thm_P2M_GlobalTheory_LeviIntegral_cT_cT__bb1414dabd5d
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_LeviIntegral_sig_sig
import Theorems.hex_49.hex_62.Thm_GlobalTheory_LeviIntegral_cT_JR
import Theorems.hex_70.hex_88.Thm_GlobalTheory_LeviIntegral_frame_fe
import Theorems.hex_68.hex_88.Thm_P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviIntegral
open scoped Matrix TensorProduct
open Formalism.UG (cT hform)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (sigR inclR JR hR HR HA)
open GlobalTheory.TruncKer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) {V : HSpace E} (Φ : WittFrame V) (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.LeviIntegral
theorem _root_.solution : cT (sigR R hc.sig) (frameMat (F := F) V R Φ.e) * JR (F := F) R V.gram *
    frameMat (F := F) V R Φ.f = 1 := by
  have h := congrArg (cT (sigR R hc.sig)) (frame_fe hc Φ R)
  rw [Formalism.UG.cT_mul, Formalism.UG.cT_mul, cT_cT' _ (sig_sig hc R), cT_JR, Formalism.UG.cT_one, ← Matrix.mul_assoc] at h
  exact h
end GlobalTheory.LeviIntegral

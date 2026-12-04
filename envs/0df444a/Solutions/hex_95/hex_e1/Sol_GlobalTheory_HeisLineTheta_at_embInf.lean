-- Prove2me | solution 1 for GlobalTheory.HeisLineTheta.at_embInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:45:30.960511+00:00
-- url     : https://prove2.me/submissions/ab60d06b-21f9-4630-b460-192ea705c64f

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.HeisLineTheta
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HeisLineTheta
theorem _root_.solution (x : InfiniteAdeleRing F) : At (evI F) (embInf x) := by
  intro s hs
  have hs' : InfiniteAdeleRing.ringEquiv_mixedSpace F s.1 = 0 := hs
  have h1 : s.1 = 0 := (map_eq_zero_iff _ (RingEquiv.injective _)).1 hs'
  show ((s.1 * x, s.2 * 0) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) = 0
  rw [h1, zero_mul, mul_zero]
  rfl
end GlobalTheory.HeisLineTheta

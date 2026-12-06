-- Prove2me | solution 2 for GlobalTheory.T.relIndex_uniformizer_pow_mul_integers_eq_sq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:31.792248+00:00
-- url     : https://prove2.me/submissions/bf836068-1f40-4694-8c90-1e7d7b3e15cb

import Mathlib
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexUniformizerPowMulIntegersEqSqPow
import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntMat
import Definitions.hex_13.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexUniformizerPowMulIntegersEqSqPowStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a0.hex_d4.Thm_GlobalTheory_UnramIntIndex_relIndex_mul_uniformizer_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (c : L →+* L) (q : ℕ), IsUnramInv ϖ c q → ∀ e : ℕ, ((Formalism.UG.intL L).toAddSubgroup.map (AddMonoidHom.mulLeft (ϖ ^ e))).relIndex (Formalism.UG.intL L).toAddSubgroup = (q ^ 2) ^ e := by
  first | exact @GlobalTheory.UnramIntIndex.relIndex_mul_uniformizer_pow | exact GlobalTheory.UnramIntIndex.relIndex_mul_uniformizer_pow | (intros; apply GlobalTheory.UnramIntIndex.relIndex_mul_uniformizer_pow <;> assumption)
end _root_.GlobalTheory.T

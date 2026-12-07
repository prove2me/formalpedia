-- Prove2me | solution 1 for GlobalTheory.BotMatch.atPl_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:12.42369+00:00
-- url     : https://prove2.me/submissions/f1017aca-22f1-4097-99aa-89d0a0a8e694

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedLagrangianChartIntegralRowChange
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotCoord
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_FlipMatch_isPlaceIso_complEquiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
variable {D : D7} {v : Pl D.host.F} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
namespace GlobalTheory.BotMatch
theorem _root_.solution {z : AE D} (h : piW τ z = 0) : atPl (splitPrime τ) 1 * z = 0 := by
  classical
  refine ae_ext (by rw [RingHom.map_mul, (atPl_spec _ _).1, zero_mul, map_zero]) fun Q => ?_
  rw [RingHom.map_mul, RingHom.map_mul, (atPl_spec _ _).2, map_zero, map_zero]
  by_cases hQ : Q = splitPrime τ
  · subst hQ
    rw [← GlobalTheory.FlipMatch.isPlaceIso_complEquiv τ z, h, map_zero, mul_zero]
  · rw [Pi.single_eq_of_ne hQ, zero_mul]
end GlobalTheory.BotMatch

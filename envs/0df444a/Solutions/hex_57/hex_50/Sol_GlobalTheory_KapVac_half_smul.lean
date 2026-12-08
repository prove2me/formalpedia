-- Prove2me | solution 1 for GlobalTheory.KapVac.half_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:03:03.222042+00:00
-- url     : https://prove2.me/submissions/d95fa8a4-2e97-47a7-92e3-711856d14f1e

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_7c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacter
import Definitions.hex_0e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineLinkGramSimilitudeBijective
import Definitions.hex_d6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineHomTransportLatticeVacua
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.KapVac
variable {D : D7}
namespace GlobalTheory.KapVac
theorem _root_.solution {m n : ℕ} {e : AE D} (c : AE D) {x : Mx D m n} (hx : IsHalf e x) : IsHalf e (c • x) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm, hx]
end GlobalTheory.KapVac

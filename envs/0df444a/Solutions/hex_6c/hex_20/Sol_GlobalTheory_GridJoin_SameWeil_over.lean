-- Prove2me | solution 1 for GlobalTheory.GridJoin.SameWeil.over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:14:04.899813+00:00
-- url     : https://prove2.me/submissions/af873159-ae13-4b80-b158-1bcc4c2cc926

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}
namespace GlobalTheory.GridJoin
namespace SameWeil
theorem _root_.solution {G G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} {W : G.Weil} {W' : G'.Weil} (h : SameWeil W W')
    (hW : W.Over R) : W'.Over R :=
  ⟨h.ψ.trans hW.ψ, h.θ.trans hW.θ, fun j hj => (h.cart _).trans (hW.cartY j hj), (h.cart _).trans hW.cartX,
    fun j hj => (h.onb _).trans (hW.onbY j hj), (h.onb _).trans hW.onbX,
    fun t k hk => (h.om _).trans (hW.omY t k hk), fun t k hk => (h.om _).trans (hW.omX t k hk)⟩
end SameWeil
end GlobalTheory.GridJoin

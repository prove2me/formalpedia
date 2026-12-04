-- Prove2me | solution 1 for GlobalTheory.Grid.GridDat.IsLifts.hasLifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:56:16.786938+00:00
-- url     : https://prove2.me/submissions/3f6e6bf8-e265-44e4-8d16-5e6bbb62f04f

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast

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
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
open GlobalTheory.SignedHC
variable {D : D7}
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {A : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
open GlobalTheory.Grid.GridDat
variable {R} (G : GridDat R)
namespace GlobalTheory.Grid.GridDat
namespace IsLifts
theorem _root_.solution {G : GridDat R} (h : G.IsLifts) : G.toGridPre.HasLifts :=
  ⟨fun t i j a b f c => ⟨_, h.X t i j a b f c⟩, fun t i j a b f c => ⟨_, h.th t i j a b f c⟩,
    fun t j a f c => ⟨_, h.col t j a f c⟩, fun i a f c => ⟨_, h.dn i a f c⟩, fun i a f c => ⟨_, h.up i a f c⟩⟩
end IsLifts
end GlobalTheory.Grid.GridDat

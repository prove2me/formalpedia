-- Prove2me | solution 1 for Formalism.IndefR.Obj.scaleTies_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:21:29.9845+00:00
-- url     : https://prove2.me/submissions/defce51e-974f-4599-9d3d-a3fdbc3a562f

import Definitions.hex_ea.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_MirabolicInclusion
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Definitions.hex_1c.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LatticeFramesAtBaseLevel
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.IndefR.Links Formalism.IndefR.Arith
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
attribute [instance] SlopeArithmeticParameters.fι SlopeArithmeticParameters.nι
variable (R : RealDat D A Ks) (F : Face D A) (I : OnIn R) (J : SlopeArithmeticParameters R) (hd : NeZero D.host.d)
namespace Formalism.IndefR.Obj
theorem _root_.solution (hb : (F.fc (R.toCx F).zs).Z.b = (slopeParameters R F I J hd).b)
    (hmain : ∀ j, (F.fc (R.toCx F).zs).Z.l3m j = (liftSlopeData R F I J hd j).main)
    (hunit : (F.fc (R.toCx F).zs).Z.l3u = (slopeParameters R F I J hd).B0 * (slopeParameters R F I J hd).llx) :
    ScaleTies (F.fc (R.toCx F).zs).Z (slopeParameters R F I J hd) (liftSlopeData R F I J hd) := by
  refine ⟨rfl, hb, ?_, hmain, hunit, ?_, fun j => ⟨?_, rfl⟩⟩
  · show (Fintype.card (Fin D.R.m) : ℝ) = (D.R.m : ℝ)
    rw [Fintype.card_fin]
  · intro a b h
    have h' : D.R.m - ((a : ℕ) + 1) = D.R.m - ((b : ℕ) + 1) := h
    have ha := a.2
    have hb := b.2
    exact Fin.ext (by omega)
  · show ((D.R.m - ((j : ℕ) + 1) : ℕ) : ℝ) + 1 ≤ (D.R.m : ℝ)
    have hj := j.2
    rw [← Nat.cast_add_one, Nat.cast_le]
    omega
end Formalism.IndefR.Obj

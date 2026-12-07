-- Prove2me | solution 2 for GlobalTheory.UpKeep3.adjoint_mem_of_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:22:50.024298+00:00
-- url     : https://prove2.me/submissions/6b093b1c-86e7-4d49-a1d0-abc1fe34e4d8

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryRep
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapOpOfKForm
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_c9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdjointCompositeLiftRowMemSpanGoodRationalForms
import Theorems.hex_9a.hex_94.Thm_GlobalTheory_UpKeep3_untwist_adjoint
import Theorems.hex_97.hex_76.Thm_GlobalTheory_UpKeep3_exists_rowForm
import Theorems.hex_fb.hex_d1.Thm_GlobalTheory_UpKeep3_adjoint_mem_tw
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.UpKeep3
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.UpKeep3
theorem _root_.solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (hC : R.WeakCharacterisation F) (hH : Holds R F) (w : R.HE.H)
    (hw : R.HE.e w ∈ R.toRealDat.EEat (R.toRealDat.levR F.lv2 true)) :
    LinearMap.adjoint (R.Th A3.A.μ0) w ∈ Submodule.span ℂ (Set.range fun x =>
      R.jX A3.A.μ0 (rowForm A3.A F.P1 F.ψ1 A3.A.μ0 ((rE D A3.A F.P1 F.ψ1 A3.A.μ0).mulVec x))) :=
  untwist_adjoint (s := twAt D.what₂.embLL A3.A.v0) (R.Th A3.A.μ0) w
    (fun z => R.jX A3.A.μ0 ((A3.A.MtildeCSD A3.A.μ0).gaOp (A3.A.leftGroupActionRight A3.A.μ0) (idemOf A3.A.X)
      ((A3.A.MtildeCSD A3.A.μ0).gaOp (A3.A.leftGroupActionRight A3.A.μ0) (lvlIdem F.P1 F.ψ1) z))) _
    (fun z => (exists_rowForm hH.ok.ok2 F.P1 F.ψ1 A3.A.μ0 z).elim fun x hx => ⟨x, congrArg (R.jX A3.A.μ0) hx⟩)
    (adjoint_mem_tw R F hC hH (Tw.mk (twAt D.what₂.embLL A3.A.v0) w) hw)
end GlobalTheory.UpKeep3

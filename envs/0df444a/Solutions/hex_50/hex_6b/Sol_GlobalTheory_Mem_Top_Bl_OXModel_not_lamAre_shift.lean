-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.OXModel.not_lamAre_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:00.916554+00:00
-- url     : https://prove2.me/submissions/1a24ebbb-4702-414c-add1-289c766741d0

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift
import Theorems.hex_40.hex_5b.Thm_GlobalTheory_Mem_Top_Bl_OXModel_setLam_off
import Theorems.hex_41.hex_e3.Thm_GlobalTheory_Mem_Top_Bl_OXModel_logLam_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {Y : R3.Read (A3 := A3) R.toRealDat F.lv2 X0}
namespace GlobalTheory.Mem.Top.Bl.OXModel
theorem _root_.solution {Z : R3.ReadL R F X0 Y} {X : DivX D} (hX : LamAre Z X) {cOf} (h : LamVia Z cOf) (i : Fin D.R.m)
    (hi : iSupIndep (D.what₂.isot ((i : ℕ) + 1))) (σ : D.what₂.FT) {e} (he : e ≠ D.what₂.embLL) :
    ¬ LamAre Z (setLam X fun j σ e => X.logLam j σ e + 1) := fun hX' => by
  have e1 := setLam_off X (fun j σ e => X.logLam j σ e + 1) ((i : ℕ) + 1) σ he
  by_cases h0 : D.what₂.isot ((i : ℕ) + 1) σ = ⊥
  · have a := (hX.choose_spec.2 i σ e he).2 h0
    have b := (hX'.choose_spec.2 i σ e he).2 h0
    rw [e1, a] at b
    norm_num at b
  · have a := logLam_eq hX h hi h0 he
    have b := logLam_eq hX' h hi h0 he
    rw [e1, a] at b
    norm_num at b
end GlobalTheory.Mem.Top.Bl.OXModel

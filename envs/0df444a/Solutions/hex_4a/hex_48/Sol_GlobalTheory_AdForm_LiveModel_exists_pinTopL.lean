-- Prove2me | solution 1 for GlobalTheory.AdForm.LiveModel.exists_pinTopL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:00:24.083045+00:00
-- url     : https://prove2.me/submissions/9ab6f30b-2cfd-4e89-aaf1-82fda899f4d0

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_87.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColTOfPinColL
import Theorems.hex_07.hex_e7.Thm_GlobalTheory_AdForm_LiveModel_pinTopL_withTop
import Theorems.hex_28.hex_c2.Thm_GlobalTheory_AdForm_LiveModel_exists_emb
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7e.hex_95.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_emb_1690c8e74711
import Theorems.hex_32.hex_f8.Thm_P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.LiveModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {F : FamIn (I.rec7 l Z).what₂.LL G Pl0 T (I.rec7 l Z).R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks (I.rec7 l Z).what₂.LL] (R : RealDat (I.rec7 l Z) F Ks) (g : GlobalTheory.Fam.Geo (I.rec7 l Z))
  (P : LevelP R.Pg (I.rec7 l Z).R.r ℂ) (t : T) (k : ColCh (D := I.rec7 l Z) u ((I.rec7 l Z).chTw u a))
set_option maxHeartbeats 1000000
namespace GlobalTheory.AdForm.LiveModel
theorem _root_.solution (hI : I.Ok) (hP : TC.Pins B X) {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
    {F : FamIn (I.rec7 l Z).what₂.LL G Pl0 T (I.rec7 l Z).R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks (I.rec7 l Z).what₂.LL]
    (R : RealDat (I.rec7 l Z) F Ks) (g : GlobalTheory.Fam.Geo (I.rec7 l Z)) (P : LevelP R.Pg (I.rec7 l Z).R.r ℂ) (t : T)
    (k : ColCh (D := I.rec7 l Z) u ((I.rec7 l Z).chTw u a)) (ε : ℂ) :
    ∃ Lz oT, PinTopL R (reTop g Lz oT) P (t := t) (withTop R (reTop g Lz oT) P t k ε) (movedLev R (reTop g Lz oT) P t) ε := by
  obtain ⟨Lz, oT, h⟩ := exists_emb (l := l) (Z := Z) (u := u) hI hP
  exact ⟨Lz, oT, pinTopL_withTop R (reTop g Lz oT) P t k h ε⟩
end GlobalTheory.AdForm.LiveModel

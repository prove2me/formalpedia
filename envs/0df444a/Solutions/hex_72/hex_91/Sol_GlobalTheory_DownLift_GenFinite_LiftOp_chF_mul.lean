-- Prove2me | solution 1 for GlobalTheory.DownLift.GenFinite.LiftOp.chF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:31:35.494256+00:00
-- url     : https://prove2.me/submissions/6942447d-91ee-4ad8-babc-73ad1c23d195

import Mathlib
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
import Definitions.hex_ef.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanKilledUnionAveragesStatement
import Definitions.hex_d1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicDetCharacterFunctionConjStatement
import Definitions.hex_0e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLevelTypeMemSpanAverages
import Theorems.hex_4e.hex_26.Thm_Formalism_IndefR_Lev_levFn_flag_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.LiftOp
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.DownLift.GenFinite.LiftOp
theorem _root_.solution (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) {κ₁ κ₂ : GA D (Vc D i)}
    (h₁ : finE (Vc D i) κ₁ ∈ Formalism.L2.DIV.parLev D.sp.cm (Vc D i).gram (R.βV i) (R.datVt i t))
    (h₂ : finE (Vc D i) κ₂ ∈ Formalism.L2.DIV.parLev D.sp.cm (Vc D i).gram (R.βV i) (R.datVt i t)) :
    levChi (Vc D i) (R.βV i) (flagL (R.datVt i t)) (κ₁ * κ₂) =
      levChi (Vc D i) (R.βV i) (flagL (R.datVt i t)) κ₁ * levChi (Vc D i) (R.βV i) (flagL (R.datVt i t)) κ₂ := by
  unfold levChi
  rw [map_mul, levFn_flag_mul h₁ h₂, Units.val_mul]
end GlobalTheory.DownLift.GenFinite.LiftOp

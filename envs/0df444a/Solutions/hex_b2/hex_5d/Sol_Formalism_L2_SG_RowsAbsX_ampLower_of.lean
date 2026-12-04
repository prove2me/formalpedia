-- Prove2me | solution 1 for Formalism.L2.SG.RowsAbsX.ampLower_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:29:24.458204+00:00
-- url     : https://prove2.me/submissions/7465f0ab-1ec8-4126-8bf8-15dedce40aad

import Definitions.hex_0b.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_44.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsAmp
import Theorems.hex_95.hex_95.Thm_Formalism_L2_SG_RowsAbsX_exists_wRow_lb
import Theorems.hex_de.hex_fe.Thm_Formalism_L2_SG_RowsConc_norm_vec
import Theorems.hex_51.hex_30.Thm_Formalism_L2_SG_TermOp_KExpCut_psiUnit
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsAbsX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.RowsAbsX
theorem _root_.solution (hV : 0 < X.volK2) (hc : 0 < Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X X u (Y.FN u))
    (hc' : 0 < Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X X u' (Y.FN u'))
    (hA : Formalism.L2.SG.PairVal.AutFin D (X.Fu u) (Y.what₂ u)) (hA' : Formalism.L2.SG.PairVal.AutFin D (X.Fu u') (Y.what₂ u')) :
    AmpLower X Y u u' := by
  obtain ⟨m, hm, hmle⟩ := exists_wRow_lb u (X.Fu u) (Y.what₂ u) hA
  obtain ⟨m', hm', hmle'⟩ := exists_wRow_lb u' (X.Fu u') (Y.what₂ u') hA'
  have ha : 0 < Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2 :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (mul_pos hc hc'))) hV
  refine ⟨Real.sqrt (m * m') * (Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2),
    mul_pos (Real.sqrt_pos.2 (mul_pos hm hm')) ha, fun s => ?_⟩
  rw [Formalism.L2.SG.RowsConc.norm_vec Y s]
  have hχ : ∀ κ : X.B.I.Gf, ‖Formalism.L2.SG.TermOp.chiN X κ‖ = 1 := fun κ => by
    unfold Formalism.L2.SG.TermOp.chiN
    exact Formalism.L2.SG.TermOp.KExpCut.psiUnit X _
  have e : ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') s)‖ =
      (Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2) *
        ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.OOt s)‖ := by
    unfold Formalism.L2.SG.TermOp.ampN
    rw [map_smul, map_smul, norm_smul, norm_smul, hχ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [e]
  have hw : Real.sqrt (m * m') ≤ Formalism.L2.SG.TermOp.wt s := by
    unfold Formalism.L2.SG.TermOp.wt
    exact Real.sqrt_le_sqrt (mul_le_mul (hmle _ s.mem) (hmle' _ s.mem') hm'.le (hm.le.trans (hmle _ s.mem)))
  have h0 : 0 ≤ (Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2) *
      ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.OOt s)‖ := mul_nonneg ha.le (norm_nonneg _)
  calc Real.sqrt (m * m') * (Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2) *
        ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.OOt s)‖
      = Real.sqrt (m * m') * ((Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2) *
        ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.OOt s)‖) := by ring
    _ ≤ Formalism.L2.SG.TermOp.wt s * ((Formalism.L2.SG.TermOp.scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2) *
        ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.OOt s)‖) := mul_le_mul_of_nonneg_right hw h0
end Formalism.L2.SG.RowsAbsX

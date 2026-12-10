-- Prove2me | solution 1 for Formalism.L2.SG.ThmSOwn.hypOwnE_kppDiagP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:34.764457+00:00
-- url     : https://prove2.me/submissions/f2108dfe-d308-4fec-ae49-2efb05fa2aa7

import Mathlib
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_25.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSPos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_35.hex_d9.Thm_Formalism_L2_SG_ThmSOwn_closed_with
import Theorems.hex_c2.hex_9c.Thm_Formalism_L2_SG_ThmSOwn_hsNormSq_Kpp
import Theorems.hex_9b.hex_dd.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_Hyp_of
import Theorems.hex_82.hex_73.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_Hyp_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (C0 : ℝ)
namespace Formalism.L2.SG.ThmSOwn
theorem _root_.solution (hC : Formalism.L2.SG.RowsPos.KppDiagP) (hAbs : Formalism.L2.SG.RowsConc.AbsConvTied) {𝒞 : FamClass}
    (hE : Closed 𝒞 fun Fm _ => ConcEv C0 Fm) :
    Closed 𝒞 fun Fm _ => HypOwn Fm C0 fun D _ => ClKppDiag D := by
  refine closed_with hE (fun _ => 0) (kloostermanDiagonalThreshold C0 hC) fun Fm CH _ hE' _ h1 h2 => ?_
  obtain ⟨x0, H⟩ := hE'
  refine ⟨x0, fun x hx i hH => ?_⟩
  obtain ⟨c⟩ := H x hx i hH
  have hs := (hC (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 (by norm_num) (by norm_num)).choose_spec.choose_spec
  have e : kloostermanDiagonalThreshold C0 hC (Fm.cOut ++ Fm.cMid CH) = max 3 (max (hC (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0
      (by norm_num) (by norm_num)).choose
      (hC (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 (by norm_num) (by norm_num)).choose_spec.choose) := rfl
  rw [e] at h1 h2
  have hC' : 1 ≤ sC' Fm := le_trans (by norm_num) (le_trans (le_max_left _ _) h1)
  have hK2 := Formalism.MainNotions.NonGenericAndKTwoTheorems.Hyp_of _ _ _ _ _ _ _ _ _ _ hH.1 hH.2.1 hH.2.2 hC'
  intro u
  have hA := hAbs _ c.X c.Y u u c.tie
  have hd := (hs _ _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h1))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h2)) _ _ c.X c.Y u (Fm.ties x i) hK2 c.tie hA).2
  unfold Formalism.L2.SG.RowsOther.KppDiag at hd
  rw [c.tie.2.2.1 u] at hd
  rw [hsNormSq_Kpp c.hI hA]
  unfold AdmissibleBoundsFromSource.du AdmissibleBoundsFromSource.xK
  exact hd
end Formalism.L2.SG.ThmSOwn

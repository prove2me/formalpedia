-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.StartSelf.subst_lg_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:33.138191+00:00
-- url     : https://prove2.me/submissions/41e5ebe8-4a02-4712-ad2c-ddb7d767c672

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm
import Theorems.hex_82.hex_23.Thm_Formalism_L2_FormalSeriesBounds_OActLog_log_endo
import Theorems.hex_e0.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_comp1
import Theorems.hex_3a.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_ev
import Theorems.hex_57.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_subst
import Theorems.hex_b1.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_Close_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_8a.hex_68.Thm_Formalism_L2_FormalSeriesBounds_eval_single_eq_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
open Formalism.L2.FormalSeriesBounds.StartSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.StartSelf
theorem _root_.solution (Y : FBChart C V O dd) (φ : Pt C 1 dd) (hφ0 : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0)
    (hhom : comp1 φ (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
        addOf Y.B.G.F (comp1 φ (pt C (n := 2) dd 0)) (comp1 φ (pt C (n := 2) dd 1)))
    (Q : Fin 1 × Fin dd → PowerSeries C) (hQ0 : ∀ q, MvPowerSeries.constantCoeff (Q q) = 0) (x : Fin dd) :
    MvPowerSeries.subst (fun q : Fin 1 × Fin dd => MvPowerSeries.subst Q (φ q.2)) (Y.lg x) =
      ∑ j, OActLog.linM φ x j • MvPowerSeries.subst Q (Y.lg j) := by
  have hφS : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin dd => φ q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => hφ0 q.2
  have hQS := MvPowerSeries.hasSubst_of_constantCoeff_zero hQ0
  calc MvPowerSeries.subst (fun q : Fin 1 × Fin dd => MvPowerSeries.subst Q (φ q.2)) (Y.lg x)
      = MvPowerSeries.subst Q (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => φ q.2) (Y.lg x)) :=
        (MvPowerSeries.subst_comp_subst_apply hφS hQS (Y.lg x)).symm
    _ = MvPowerSeries.subst Q (comp1 Y.lg φ x) := by
        rw [show comp1 Y.lg φ x = ev ![φ] (Y.lg x) from rfl, eval_single_eq_subst]
    _ = MvPowerSeries.subst Q (∑ j, MvPowerSeries.C (OActLog.linM φ x j) * Y.lg j) := by
        rw [OActLog.log_endo Y.B.G Y.lg Y.lg_lin Y.lg_add φ hφ0 hhom x]
    _ = ∑ j, OActLog.linM φ x j • MvPowerSeries.subst Q (Y.lg j) := by
        simp only [← MvPowerSeries.smul_eq_C_mul]
        rw [← MvPowerSeries.coe_substAlgHom hQS, map_sum]
        simp only [map_smul]
end Formalism.L2.FormalSeriesBounds.StartSelf

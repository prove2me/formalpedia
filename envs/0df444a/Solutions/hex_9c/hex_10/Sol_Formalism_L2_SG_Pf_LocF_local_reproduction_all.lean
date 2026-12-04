-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.local_reproduction_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:56:39.526936+00:00
-- url     : https://prove2.me/submissions/7b773e44-868d-4747-ac40-f75f101c6ca7

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_ca.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayClosed
import Definitions.hex_c1.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorCR
import Theorems.hex_41.hex_5a.Thm_Formalism_L2_SG_Pf_LocF_reprod_gen
import Theorems.hex_f8.hex_29.Thm_Formalism_L2_SG_Closed_NUnimodLoc_holds
import Theorems.hex_03.hex_92.Thm_Formalism_L2_SG_Closed_QuotProdK_holds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_SG_Pf_WFL_locHNProps_holds
import Theorems.hex_b9.hex_0c.Thm_Formalism_L2_SG_Pf_WuDec_locReprodStep_of
import Theorems.hex_41.hex_39.Thm_Formalism_L2_SG_Pf_WuDec_local_scalar_reduction
import Theorems.hex_c6.hex_b6.Thm_Formalism_L2_SG_Pf_WuDec_quotAll_of
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc]
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution : ReprodAll := by
  intro D hG X θ C u τ
  obtain ⟨μS, νl, Cc, hQ⟩ := Formalism.L2.SG.Pf.WuDec.quotAll_of Formalism.L2.SG.Closed.QuotProdK_holds
    Formalism.L2.SG.Pf.WFL.locHNProps_holds Formalism.L2.SG.Closed.NUnimodLoc_holds D X u
  have hR := Formalism.L2.SG.Pf.WuDec.locReprodStep_of Formalism.L2.SG.Pf.WuDec.local_scalar_reduction D hG X u μS νl Cc hQ (vOf X τ)
  exact reprod_gen (n_eq' X) (X.B.I.ε (vOf X τ)) (C.isT τ).1 (C.isT τ).2.1 (C.isT τ).2.2.1 (X.B.σ (vOf X τ))
    (X.B.w (vOf X τ)) (X.Wloc u (vOf X τ)) hR
end Formalism.L2.SG.Pf.LocF

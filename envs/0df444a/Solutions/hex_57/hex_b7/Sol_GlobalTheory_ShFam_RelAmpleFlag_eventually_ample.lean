-- Prove2me | solution 1 for GlobalTheory.ShFam.RelAmpleFlag.eventually_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:14:20.018081+00:00
-- url     : https://prove2.me/submissions/fd70e68b-cd40-44b1-a41c-048e27642256

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorLocallyAmpleStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleEventuallyOfLocalStatement
import Definitions.hex_32.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyAmple
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_c2.hex_31.Thm_GlobalTheory_T_ample_eventually_of_local
import Theorems.hex_0c.hex_7f.Thm_GlobalTheory_T_flag_root_divisor_locally_ample
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.RelAmpleFlag
namespace GlobalTheory.ShFam.RelAmpleFlag
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (μ : Fin N → ℤ), StrictAnti μ → ∀ (H : LB s.T.Z.X) (Δ : (Φ.C k).Y.Dv), IsAmpleLB H → LBIso ((Φ.C k).Y.lb Δ) (H.pull ((Φ.C k).π ≫ genι s.T.Z)) → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (Φ.C k).Y.ample (n • Δ - ∑ x : DV.Rt D.what₂.Tau N, μ x.2 • divOf (Φ.C k) (rootExp S x)) := by
  intro D A N j S κ s Φ k μ hμ H Δ hH hΔ
  have hg : IsAffineHom (genι s.T.Z) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  obtain ⟨n₀, h⟩ := GlobalTheory.T.ample_eventually_of_local (Φ.C k).Y (Φ.C k).π (genι s.T.Z) hg H hH Δ _ hΔ
    (GlobalTheory.T.flag_root_divisor_locally_ample D A N j S κ s Φ k μ hμ)
  refine ⟨n₀, fun n hn => ?_⟩
  have := h n hn
  rwa [← sub_eq_add_neg] at this
end GlobalTheory.ShFam.RelAmpleFlag

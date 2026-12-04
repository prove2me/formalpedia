-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.le_span_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:43.71949+00:00
-- url     : https://prove2.me/submissions/b6f78d36-d14b-44c5-9bd2-b5f3eac64d56

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_b2.hex_06.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_phi_inv_mem
import Theorems.hex_52.hex_b5.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_gS_inv_mem
import Theorems.hex_f9.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_frame_g_zero_inr
import Theorems.hex_3a.hex_08.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_none
import Theorems.hex_73.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_fvec_cast
import Theorems.hex_d7.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_hd_eq
import Theorems.hex_71.hex_28.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_inl
import Theorems.hex_09.hex_fe.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_bc_f_eq
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_62.hex_2f.Thm_Formalism_L2_SG_Pf_Cnt_R3_fvec_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (hA : ∀ p, Agree δ M p) (L : LocSp D M) (p : PlF D) {T T' : D.host.E}
    (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (hs : (M p).split = none) :
    NG L p F0 F' ⊔ NX δ L p F0 ⊔ NX δ L p F'.fl ≤ Submodule.span (M p).L.O (Set.range (locFam L δ p F0 F')) := by
  have hF0 : ∀ b, L.bc p (F0.fvec b) ∈ Submodule.span (M p).L.O (Set.range (locFam L δ p F0 F')) := by
    intro b
    obtain ⟨w, hw, e⟩ := bc_f_eq hA L p F0 F' b
    rw [e]
    exact Submodule.smul_mem _ (⟨w, hw⟩ : (M p).L.O) (Submodule.subset_span ⟨_, rfl⟩)
  have hF' : ∀ b, L.bc p (F'.fl.fvec b) ∈ Submodule.span (M p).L.O (Set.range (locFam L δ p F0 F')) := by
    intro b
    obtain ⟨w, hw, hw1⟩ := phi_inv_mem hA p b
    have e : L.bc p (F'.fl.fvec b) = w • locFam L δ p F0 F' (Sum.inr b) := by
      rw [locFam_none L p F0 F' hs, frame_g_zero_inr, smul_smul, hw1, one_smul]
    rw [e]
    exact Submodule.smul_mem _ (⟨w, hw⟩ : (M p).L.O) (Submodule.subset_span ⟨_, rfl⟩)
  refine sup_le (sup_le ?_ ?_) ?_
  · unfold NG
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hF0 a
    · rw [hd_eq]
      exact Submodule.smul_mem _ (⟨_, gS_inv_mem hA p hs⟩ : (M p).L.O) (sub_mem (hF' b) (hF0 b))
  · unfold NX
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    beta_reduce
    rw [← fvec_cast, ← locFam_inl]
    exact Submodule.subset_span ⟨_, rfl⟩
  · unfold NX
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have e : frFac δ p a.castSucc • L.bc p (F'.fl.e a) = locFam L δ p F0 F' (Sum.inr a.castSucc) := by
      rw [locFam_none L p F0 F' hs, frame_g_zero_inr, fvec_cast]
    beta_reduce
    rw [e]
    exact Submodule.subset_span ⟨_, rfl⟩
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange

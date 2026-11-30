-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:03:25.36351+00:00
-- url     : https://prove2.me/submissions/d21a8ceb-b84d-4195-ac89-ece09cd72324

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_b4.hex_02.Thm_Formalism_MainNotions_BridgeLemma_szf_beS_cast
import Theorems.hex_34.hex_41.Thm_Formalism_MainNotions_BridgeLemma_szf_gg_pos
import Theorems.hex_bd.hex_9f.Thm_Formalism_FourierDecayAlt_P_betaFactorisation
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_d9.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_beUU_eq
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_8e.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_deOf_ne
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_8d.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_isWord_deOf
import Theorems.hex_0f.hex_22.Thm_P2M_RH_Formalism_MainNotions_BridgeLemma_ka_pos_of_8f9ba49c83dc260b
import Theorems.hex_db.hex_89.Thm_Formalism_MainNotions_BridgeLemma_mem_cutI
import Theorems.hex_05.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_sze_facts
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT C4 : ℝ}
    (hh : LocalBesselAndTopKernel.hyp D large₂ C0 C' Cl Cg cb Cu cT CT) (h2e : LocalBesselAndTopKernel.BesselBoundOneSlotDifference D C4)
    (u u' : D.what₂.Word) (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ D.R.k - 2) (τ : D.what₂.Tau)
    (hne : uOne D u τ (l + 1) ≠ uOne D u' τ (l + 1))
    (x : LocalDataRealPlace D) (hlam : x.lam = lamSH D.R (D.hc τ)) (hu : x.u = uS D u τ) (hu' : x.u' = uS D u' τ)
    (dmax : ℝ) (hd1 : 5 / 2 ≤ dmax) (hd2 : dmax ≤ (D.s.Del : ℝ) / 2) :
    0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') x (Set.Icc (5 / 2 - vOne D τ l) (dmax - vOne D τ l)) ∧
    gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') x (Set.Icc (5 / 2 - vOne D τ l) (dmax - vOne D τ l)) ≤
      tV D u u' τ * (D.R.k : ℝ) ^ C4 * Real.sqrt (dmax / D.s.Del) := by
  obtain ⟨h5, hv, hg25⟩ := sze_facts hh
  have hg := szf_gg_pos D
  have hgm : 0 < gg D ^ D.R.m := pow_pos hg _
  have hka := ka_pos_of hv
  have hk5 := five_le_k D
  have hDel : (0 : ℝ) < D.s.Del := by exact_mod_cast D.s.Del_pos
  have hfun : ∀ Y, beS D.host.ka D.R.rS x.lam (Tr D u) (Tr D u') x.u x.u' Y = beUU D D.host.ka u u' τ Y := by
    intro Y
    rw [hlam, hu, hu', szf_beS_cast]
    rfl
  set Bd := tV D u u' τ * (D.R.k : ℝ) ^ C4 * Real.sqrt (dmax / D.s.Del) with hBd
  have hval : ∀ Y ∈ Set.Icc (5 / 2 - vOne D τ l) (dmax - vOne D τ l), gg D ^ D.R.m * beUU D D.host.ka u u' τ Y ≤ Bd := by
    intro Y hY
    have e : Y = (Y + vOne D τ l) - vOne D τ l := by ring
    have h := h2e u u' τ l hl1 hl2 hne (Y + vOne D τ l) (by linarith [hY.1]) (by linarith [hY.2])
    rw [← e] at h
    refine le_trans h ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    exact div_le_div_of_nonneg_right (by linarith [hY.2]) hDel.le
  have hbdd : BddAbove (beS D.host.ka D.R.rS x.lam (Tr D u) (Tr D u') x.u x.u' ''
      Set.Icc (5 / 2 - vOne D τ l) (dmax - vOne D τ l)) := by
    refine ⟨Bd / gg D ^ D.R.m, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    rw [hfun, le_div_iff₀ hgm, mul_comm]
    exact hval Y hY
  have hY0 : (5 / 2 - vOne D τ l) ∈ Set.Icc (5 / 2 - vOne D τ l) (dmax - vOne D τ l) := ⟨le_rfl, by linarith⟩
  constructor
  · refine mul_pos hgm (lt_of_lt_of_le ?_ (le_csSup hbdd ⟨_, hY0, rfl⟩))
    rw [hfun, beUU_eq D u u' τ (fun w => h5 τ w)]
    have hm := mem_cutI D τ l hl1 hl2 (5 / 2) le_rfl (by linarith)
    obtain ⟨q0, p0, p1, -⟩ := Formalism.FourierDecayAlt.P.betaFactorisation (cfgOf D τ) (deOf D u) (deOf D u') D.host.ka (Tr D u)
      (Tr D u') (5 / 2 - vOne D τ l) l (cfg_ok hh.1 hh.2.1 τ) (isWord_deOf D u) (isWord_deOf D u') (Tr_pos D u)
      (Tr_pos D u') hl1 (by show l + 2 ≤ D.R.k; omega) (deOf_ne D u u' τ (fun w => h5 τ w) l hl1 hl2 hne) hm.2
    unfold Sz.Cfg.be Sz.Cfg.core
    refine mul_pos (inv_pos.2 (pow_pos hka _)) (Real.sqrt_pos.2 (abs_pos.2 ?_))
    exact div_ne_zero (mul_ne_zero p0 p1) q0
  · unfold supBe
    rw [← le_div_iff₀' hgm]
    refine csSup_le ⟨_, _, hY0, rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    rw [hfun, le_div_iff₀' hgm]
    exact hval Y hY
end Formalism.MainNotions.BridgeLemma

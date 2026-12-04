-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.XiTop_tilF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:06.310484+00:00
-- url     : https://prove2.me/submissions/3f6b1b2e-e67a-444d-9a99-e4387738c62e

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Theorems.hex_79.hex_85.Thm_GlobalTheory_Mem_Col2_PhiQ_comp_of_red
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_ColPeriod_levelPrimes
import Theorems.hex_51.hex_e9.Thm_GlobalTheory_Mem_Col2_forgetFr_res
import Theorems.hex_26.hex_4c.Thm_GlobalTheory_Mem_Col2_forgetFr_tilF
import Theorems.hex_6e.hex_88.Thm_GlobalTheory_Mem_Col2_isLiftFr_toRow
import Theorems.hex_a5.hex_b6.Thm_GlobalTheory_Mem_Col2_tilF_fr
import Theorems.hex_86.hex_93.Thm_GlobalTheory_TopStep_XiTop_tilTop
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_TopStep_atNL_last
import Theorems.hex_63.hex_dc.Thm_GlobalTheory_TopStep_exists_of_isLiftFr
import Theorems.hex_b0.hex_47.Thm_GlobalTheory_TopStep_frsF_tilTop_Q
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec
import Theorems.hex_4a.hex_01.Thm_GlobalTheory_TopStep_prH_sumE_symm
import Theorems.hex_e8.hex_d1.Thm_GlobalTheory_TopStep_sumE_symm_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {u : Pr.Word} (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hc : cst.Ok) (H : TopStep.TilOk Pr sel mu u) {n : ℕ}
    (hm : R.m = n + 2) (p : ChPt (R := R) sel mu u (n + 1)) {Y : Set (Sp X.E (R.N (n + 1)))} (hY : Y ∈ ybSet sel mu cst p.deco.1.N)
    (d : XPt Pr R sel mu) :
    TopStep.XiTop Ch sel mu cst n p Y (tilF sel mu u d) = XiCpl2 Ch sel mu cst n p Y (toRow sel mu d) := by
  classical
  have hQ : ∀ P : QE sel (mu : Chr X.F X.E X.K), Pr.piT u ∉ P.1.asIdeal := fun P => H.2.1 (TopStep.inQ Pr sel mu P)
  have e : (tilF sel mu u d).deco = (TopStep.tilTop H (toRow sel mu d)).deco := by
    rw [← forgetFr_res (tilF sel mu u d), forgetFr_tilF sel mu hPr u hQ]
    rfl
  rw [← TopStep.XiTop_tilTop hX hPr hm hc H p hY]
  funext x
  unfold TopStep.XiTop
  rw [e]
  refine congrArg _ (Finset.prod_congr rfl fun P _ => ?_)
  by_cases hP : P.1 ∈ Pr.vGs
  · have e1 : frsF sel mu (tilF sel mu u d) P = frsF sel mu (TopStep.tilTop H (toRow sel mu d)) P := by
      unfold frsF
      rw [dif_pos hP, dif_pos hP, e]
    rw [e1]
  · obtain ⟨κ, hκ, e2⟩ := TopStep.exists_of_isLiftFr (TopStep.liftFr_spec (toRow sel mu d).2 P) (isLiftFr_toRow sel mu d P hP)
    have e1 : frsF sel mu (tilF sel mu u d) P = TopStep.sumE (N_m_succ R) (d.fr (rightOf P hP)) (TopStep.piU H P) := by
      unfold frsF
      rw [dif_neg hP, tilF_fr sel mu hPr u hQ]
      congr 1
      exact Units.ext (unitOf_val (H.2.1 P))
    rw [e1, TopStep.frsF_tilTop_Q H _ P hP, TopStep.tilFr]
    unfold TopStep.locTop
    refine congrArg₂ (· * ·) ?_ ?_
    · unfold PhiTop
      rw [if_neg hP, ← PhiQ_comp_of_red (ColPeriod.levelPrimes X Pr sel S mu hX hPr hsel P).1.2 _ _ _ _ _ _
        (show cOf R (n + 1) = 0 by unfold cOf; omega) κ hκ (prXp X.E R ∘ₗ inFr _ (TopStep.sumE _ ((toRow sel mu d).1.liftFr P) _) x ∘ₗ _)]
      congr 1
      refine LinearMap.ext fun v => (TopStep.prH_sumE_symm (N_m_succ R) _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg κ.1 (TopStep.prH_sumE_symm (N_m_succ R) _ _ _)).symm
      rw [e2]
      exact (κ.1.apply_symm_apply _).symm
    · congr 1
      refine LinearMap.ext fun v => (TopStep.atNL_last _).trans ((TopStep.sumE_symm_last (N_m_succ R) _ _ _).trans ?_)
      exact ((TopStep.atNL_last _).trans (TopStep.sumE_symm_last (N_m_succ R) _ _ _)).symm
end GlobalTheory.Mem.Col2

-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.limEvT_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:48:28.778852+00:00
-- url     : https://prove2.me/submissions/bee44081-2735-4930-b7cc-901c990b251d

import Definitions.hex_da.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCopy2
import Definitions.hex_69.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopFinal
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
import Definitions.hex_83.hex_b5.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopFormCpt
import Definitions.hex_f8.hex_2e.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
import Theorems.hex_05.hex_a1.Thm_CompanionTheory_BpCpt_NFId_lim_top
import Theorems.hex_b9.hex_ec.Thm_CompanionTheory_BpCpt_NFId_nfHyp_mono
import Theorems.hex_85.hex_9f.Thm_CompanionTheory_BpCpt_NFId_nfTopId_of_lim
import Theorems.hex_ec.hex_6d.Thm_CompanionTheory_NFCpt_top_form_all_compact
import Theorems.hex_dc.hex_12.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_fpm
import Theorems.hex_0c.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutBP_inCC_fpm_id
import Theorems.hex_f6.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutBP_nfHyp_mono
import Theorems.hex_80.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutBP_top_pointwise_all_levels_holds
import Theorems.hex_ea.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_bound_aux
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
theorem _root_.solution (hA : P5.ThmPActualCpt) (h3 : NFTopDomAllJ) (Cb : ℝ) : ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A₀ : ℝ) (p₀ : ℕ) (χ : ℝ → ℝ) (Y : Finset ℝ) (N : ℕ),
    NFHyp Cb Cc p f A₀ p₀ χ N → B.JF p.T.base f ∈ FFKB p →
      LimEvT p χ (TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀) Y N := by
  obtain ⟨C1, H1⟩ := CompanionTheory.NFCpt.top_form_all_compact hA Cb
  obtain ⟨C2, H2⟩ := top_pointwise_all_levels_holds Cb
  obtain ⟨C3, H3⟩ := h3 Cb
  refine ⟨max (max C1 C2) (max C3 100), ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hH hJ w hw hN
  have m1 : C1 ≤ max (max C1 C2) (max C3 100) := le_max_of_le_left (le_max_left _ _)
  have m2 : C2 ≤ max (max C1 C2) (max C3 100) := le_max_of_le_left (le_max_right _ _)
  have m3 : C3 ≤ max (max C1 C2) (max C3 100) := le_max_of_le_right (le_max_left _ _)
  have m4 : 100 ≤ max (max C1 C2) (max C3 100) := le_max_of_le_right (le_max_right _ _)
  have hid : B.CkOn ⊤ (B.GV P.k P.r) (fun _ : B.Mat P.k P.r => ContinuousLinearMap.id ℂ Wq) := fun g₀ _ =>
    ⟨Set.univ, fun _ => ContinuousLinearMap.id ℂ Wq, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
  have hL := fun (χ' : ℝ → ℝ) (hχ' : C6.IsCut0 χ') => CompanionTheory.BpCpt.NFId.lim_top p
    (H1 Wp Wq P p f A₀ p₀ χ' Y N (CompanionTheory.BpCpt.NFId.nfHyp_mono hH m1 hχ') w hw hN)
    (H2 Wp Wq P p f A₀ p₀ χ' Y N (CompanionTheory.BpCpt.NFId.nfHyp_mono hH m2 hχ') w hw hN)
    (H3 Wp Wq P p f A₀ p₀ χ' Y N (CompanionTheory.BpCpt.NFId.nfHyp_mono hH m3 hχ') hJ w hw hN)
  have hId := CompanionTheory.BpCpt.NFId.nfTopId_of_lim p hH.1 (ckOn_fpm p p₀ hH.2.2.1 hid) (inCC_fpm_id p p₀ hH.2.2.2.1) hw.1
    (CutMP.ER.bound_aux P.r P.k w.length N _ hN (CompanionTheory.BpCpt.NFId.nfHyp_mono hH m4 hH.1).2.2.2.2.1) hL
  unfold NFTopId at hId
  rw [← hId]
  exact hL χ hH.1
end Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination

-- Prove2me | solution 1 for GlobalTheory.CellMaj.polyProper5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:24:44.317882+00:00
-- url     : https://prove2.me/submissions/d8bd62c2-ab29-41dd-b5d7-2d69f3265b51

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConv
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_78.hex_dc.Thm_PI_PolynomialProperness_TauN_neFacts
import Theorems.hex_fc.hex_e0.Thm_PI_PolynomialProperness_bound_core
import Theorems.hex_e2.hex_08.Thm_PI_PolynomialProperness_coreInst_of
import Theorems.hex_df.hex_75.Thm_PI_PolynomialProperness_fmulBound
import Theorems.hex_9f.hex_e1.Thm_PI_PolynomialProperness_frameS_of
import Theorems.hex_5d.hex_b8.Thm_PI_PolynomialProperness_frameSg_of
import Theorems.hex_08.hex_78.Thm_PI_PolynomialProperness_gnFacts
import Theorems.hex_21.hex_db.Thm_PI_PolynomialProperness_gvGroup
import Theorems.hex_c7.hex_17.Thm_PI_PolynomialProperness_hpkInvol
import Theorems.hex_68.hex_6a.Thm_PI_PolynomialProperness_isoCore
import Theorems.hex_58.hex_ce.Thm_PI_PolynomialProperness_mxFacts
import Theorems.hex_f4.hex_cf.Thm_PI_PolynomialProperness_normInv
import Theorems.hex_d6.hex_14.Thm_PI_PolynomialProperness_second_order_norm_bound
import Theorems.hex_ac.hex_5e.Thm_PI_PolynomialProperness_tauMem_of
import Theorems.hex_db.hex_8e.Thm_PI_PolynomialProperness_unitriangular_inverse_bound
import Theorems.hex_d2.hex_a6.Thm_PI_PolynomialProperness_zhatMove
import Theorems.hex_f9.hex_a1.Thm_frameInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellMaj
open Formalism.FourierDecayAlt
namespace GlobalTheory.CellMaj
theorem _root_.solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : B.Mat k r) (hstd : C2.Std k r z z')
    (hpos : C2.PosPt k r z z' γ) (hmono : C2.IsMonomial (Zhat k r z z' γ)) :
    ∃ C : ℝ, ∀ σ ∈ C2.Sg k r z z' γ, ∀ s' ∈ Sset k r z',
      B.gN σ + B.gN s' ≤ C * B.gN (σ⁻¹ * γ * s') ^ (5 * (r + 1) ^ 2) := by
  open PI.PolynomialProperness in
  have hS := frameS_of Formalism.FourierDecayAlt.P.unipotent_map_frame gvGroup
  open PI.PolynomialProperness in
  have hSg := frameSg_of Formalism.FourierDecayAlt.P.unipotent_map_frame (tauMem_of mxFacts TauN.neFacts) gvGroup
  open PI.PolynomialProperness in
  have hA := unitriangular_inverse_bound second_order_norm_bound
  open PI.PolynomialProperness in
  have hC := coreInst_of isoCore hpkInvol gnFacts frameInd
  open PI.PolynomialProperness in
  have hG := gvGroup
  open PI.PolynomialProperness in
  have hN := normInv
  open PI.PolynomialProperness in
  have hNF := gnFacts
  open PI.PolynomialProperness in
  have hF := fmulBound
  open PI.PolynomialProperness in
  have hZ := zhatMove
  obtain ⟨CA, hA1, -⟩ := hA k r z z' γ hmono
  obtain ⟨Cc, hCc⟩ := hC k r z z' γ hstd hpos
  obtain ⟨Cf, hCf⟩ := hF k r z
  obtain ⟨Cf', hCf'⟩ := hF k r z'
  have hγ : γ ∈ B.GV k r := hpos.1
  obtain ⟨hmul, hinv⟩ := hG k r
  refine ⟨(1 + B.gN γ⁻¹) * (|Cc| * (1 + (|Cf| + |Cf'|) * CA ^ 2) ^ 2), ?_⟩
  intro σ hσ s' hs'
  obtain ⟨hσG, v, hv, hvL, hσf⟩ := hSg k r z z' γ hstd σ hσ
  obtain ⟨hs'G, u', hu, hsf⟩ := hS k r z' hstd.2.2 s' hs'
  have hg : σ⁻¹ * γ * s' ∈ B.GV k r := hmul _ (hmul _ (hinv σ hσG).2.1 _ hγ) _ hs'G
  have hg1 := (hN k r _ hg).2
  have hZg := hZ k r z z' γ σ s' v u' hσG hs'G hσf hsf
  obtain ⟨hbv, hbu⟩ := hA1 v hv hvL u' hu _ hg1 hZg
  exact PI.PolynomialProperness.bound_core hG hN hNF hγ hCf hCf' hCc σ s' v u' hσG hs'G hv hu hσf hsf hbv hbu
end GlobalTheory.CellMaj

-- Prove2me | solution 1 for GlobalTheory.TypeAsm.prodC_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:42:49.67647+00:00
-- url     : https://prove2.me/submissions/26d5dd66-4bf1-4046-bdf7-f7ca5a13f13c

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdMaxInvLeProdMax
import Definitions.hex_be.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairLatticeSumDiscriminantEqNormMinor
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProofStatement
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalFormStatement
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalBoundProductOverPlacesLabel
import Theorems.hex_cc.hex_72.Thm_Formalism_L2_SG_KappaOffDiagonal_exists_nfFull_of_relevant_of_G_eq_zero
import Theorems.hex_bc.hex_22.Thm_Formalism_L2_SG_KappaOffDiagonal_index_eq_normalForm
import Theorems.hex_a5.hex_d7.Thm_Formalism_L2_SG_KappaOffDiagonal_relevantSet_zeroG_not_identity
import Theorems.hex_57.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_szf_card_Tau
import Theorems.hex_d5.hex_e0.Thm_Formalism_MainNotions_KappaEndpoints_PFHost_of_data
import Theorems.hex_9f.hex_63.Thm_Formalism_MainNotions_KappaEndpoints_nf_gen
import Theorems.hex_67.hex_0b.Thm_Formalism_MainNotions_KappaEndpoints_one_le_minor_sigma
import Theorems.hex_c1.hex_64.Thm_Formalism_MainNotions_KappaEndpoints_pf_rd_pos
import Theorems.hex_8f.hex_f2.Thm_Formalism_MainNotions_KappaEndpoints_two_le_scale_b
import Theorems.hex_1a.hex_c5.Thm_GlobalTheory_T_realPointGramMinorsAgree_proof
import Theorems.hex_ad.hex_1b.Thm_GlobalTheory_TypeAsm_CompatibleChartOperations_one_le_nloc
import Theorems.hex_dd.hex_79.Thm_GlobalTheory_TypeAsm_CompatibleChartOperations_prod_degBd_le_explicit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc
open GlobalTheory GlobalTheory.TypeAsm
open GlobalTheory.TypeAsm.CompatibleChartOperations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ProdC := by
  intro Cs hCs
  refine ⟨⌈Cs⌉₊ + 2, by omega, ?_⟩
  intro D large₂ X Y u C CH hS hCH hk4 hk5 t ht hj hj1
  obtain ⟨C', Cl, Cg, cb, Cw, cT, CT, C0, hH⟩ := id hS
  have hPF : PFHost D := PFHost_of_data D hH.1.2.1
  have hrd := pf_rd_pos D
  have hb := two_le_scale_b D large₂
  have hH1 : 1 ≤ H1C large₂ CH := by
    unfold H1C
    exact Real.one_le_rpow (by linarith) (by positivity)
  obtain ⟨Dm, hDm⟩ : ∃ Dm : D.what₂.Tau → Fin (D.R.rS + 1) → ℝ, ∀ τ l, Dm τ l =
      ‖Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) l.castSucc‖ :=
    ⟨fun τ l => _, fun _ _ => rfl⟩
  have hgram : ∀ τ (l : Fin (D.R.rS + 1)),
      Dm τ l = absReal D.host.rdE (embS D τ) D.R.rS l.val (Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val) := by
    intro τ l
    rw [hDm]
    exact ((GlobalTheory.T.realPointGramMinorsAgree_proof D X Y u C τ).2 t).2.2 l
  have hD : ∀ l : Fin (D.R.rS + 1), (∀ v, Dm v l = 0) ∨ ((∀ v, 0 < Dm v l) ∧ 1 ≤ ∏ v, Dm v l) := by
    intro l
    by_cases h0 : Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val = 0
    · left
      intro v
      rw [hgram, h0]
      simp [absReal]
    · right
      have hpos : ∀ v, 0 < Dm v l := fun v => by
        rw [hgram]
        unfold absReal
        exact mul_pos (norm_pos_iff.2 ((map_ne_zero _).2 h0)) (Real.rpow_pos_of_pos hrd _)
      refine ⟨hpos, ?_⟩
      have h1 := one_le_nloc hS ht l.val (by omega) h0
      rw [hPF] at h1
      have h2 : (∏ v, Dm v l) ^ 2 =
          ∏ v, absReal D.host.rdE (embS D v) D.R.rS l.val (Dl (lf D (X.Fu u)).fl (frq X t.rep).fl l.val) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun v _ => by rw [hgram]
      have h3 : 0 ≤ ∏ v, Dm v l := Finset.prod_nonneg fun v _ => (hpos v).le
      nlinarith
  obtain ⟨hr, hG, -⟩ := relevantSet_zeroG_not_identity ht
  obtain ⟨j, hj', c, hN⟩ := exists_nfFull_of_relevant_of_G_eq_zero Y t hr hG
  have hjT := index_eq_normalForm t hN
  have hDj0 : Dl (lf D (X.Fu u)).fl (frq X t.rep).fl (jT t) ≠ 0 := by
    rw [hjT]; exact (nf_gen _ _ _ _ j hj' c hN).2.2.2.1
  have hjr : jT t < D.R.rS + 1 := by omega
  have hDjpos : ∀ τ, 0 < Dm τ ⟨jT t, hjr⟩ := fun τ => by
    rw [hgram]
    unfold absReal
    exact mul_pos (norm_pos_iff.2 ((map_ne_zero _).2 hDj0)) (Real.rpow_pos_of_pos hrd _)
  have hDjEq : ∀ τ, GlobalTheory.Amp.Dj D.R.k D.R.rS hj (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) =
      Dm τ ⟨jT t, hjr⟩ := by
    intro τ; rw [hDm]; rfl
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ∏ τ, Dm τ ⟨jT t, hjr⟩ := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPdef]; exact Finset.prod_pos fun τ _ => hDjpos τ
  have hdel : k2Del D (jT t) (labT t) = P ^ 2 := by
    unfold k2Del
    rw [hPF, hPdef, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [hgram τ ⟨jT t, hjr⟩]
    simp only [labT, if_pos le_rfl]
  set De : D.what₂.Tau → ℝ := fun τ => Finset.univ.fold max 1 fun l => (Dm τ l)⁻¹ with hDedef
  have hDeOK : ∀ τ, GlobalTheory.Amp.DeOK D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) (De τ) := by
    intro τ
    refine ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun l hl hne => ?_⟩
    have hl' : l = (⟨l.val, by omega⟩ : Fin (D.R.rS + 1)).castSucc := Fin.ext rfl
    refine (Finset.le_fold_max _).2 (Or.inr ⟨⟨l.val, by omega⟩, Finset.mem_univ _, le_of_eq ?_⟩)
    rw [hDm, ← hl']
  have hmain := prod_degBd_le_explicit Cs D.what₂.Tau D.R.k D.R.rS (jT t) ((⌈Cs⌉₊ + 2) * D.R.k * D.R.rS) (H1C large₂ CH)
    Dm De (fun τ => GlobalTheory.Amp.Dj D.R.k D.R.rS hj (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ))
    (fun τ => GlobalTheory.Amp.sgV D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) (H1C large₂ CH))
    hj1 hj hk5 hk4 rfl hH1 hD (fun v => rfl) (fun v => by unfold GlobalTheory.Amp.sgV; simp only [hDm])
    (fun v => by rw [hDjEq]; exact hDjpos v)
  have hcard := Formalism.MainNotions.BridgeLemma.szf_card_Tau D
  have hprodD : ∏ τ, GlobalTheory.Amp.Dj D.R.k D.R.rS hj (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) = P := by
    rw [hPdef]; exact Finset.prod_congr rfl fun τ _ => hDjEq τ
  rw [hcard, hprodD] at hmain
  refine ⟨De, P, hP, hdel, hDeOK, hmain.trans ?_⟩
  have hsgle : ∏ τ, GlobalTheory.Amp.sgV D.R.k D.R.rS (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u τ) (gamT C t τ) (H1C large₂ CH) ^
      (-(Cs * D.R.k)) ≤ k2S D (H1C large₂ CH) (jT t) (labT t) ^ (-(Cs * (D.R.k : ℝ))) := by
    unfold k2S
    rw [← Real.finset_prod_rpow _ _ (fun τ _ => zero_le_one.trans (one_le_minor_sigma _ _ _ τ))]
    refine Finset.prod_le_prod (fun τ _ => ?_) fun τ _ => ?_
    · refine Real.rpow_nonneg ?_ _
      unfold GlobalTheory.Amp.sgV
      exact (Finset.le_fold_max _).2 (Or.inl zero_le_one)
    · refine Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (one_le_minor_sigma _ _ _ τ)) ?_
        (neg_nonpos.2 (mul_nonneg hCs (Nat.cast_nonneg _)))
      unfold k2sg
      refine (Finset.fold_max_le _).2 ⟨?_, fun l hl => ?_⟩
      · unfold GlobalTheory.Amp.sgV
        exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
      · have hlj : l ≤ jT t := by
          unfold k2ends at hl
          exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
        have hlr : l < D.R.rS + 1 := by omega
        unfold GlobalTheory.Amp.sgV
        refine (Finset.le_fold_max _).2 (Or.inr ⟨⟨l, hlr⟩, Finset.mem_univ _, le_of_eq ?_⟩)
        rw [← hDm, hgram τ ⟨l, hlr⟩]
        simp only [labT, if_pos hlj]
  have hA : 0 ≤ (16 * Real.pi * Real.exp 1 / D.R.k) ^ (jT t * (D.R.k - 1 - jT t) * D.R.f) * (P ^ (D.R.k - 1 - jT t))⁻¹ *
      (8 * D.R.rS * H1C large₂ CH) ^ (80 * D.R.rS ^ 4 * D.R.f) := by
    have := hP.le
    have : 0 ≤ H1C large₂ CH := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left hsgle hA

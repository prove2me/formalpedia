-- Prove2me | solution 1 for Formalism.L2.Col.T2.kron_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:11:06.85815+00:00
-- url     : https://prove2.me/submissions/fd6b99e2-6282-4622-b195-7ceb20aba1cd

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_79.hex_48.Thm_Formalism_L2_Col_T2_relIndex_piL
import Theorems.hex_bc.hex_72.Thm_Formalism_L2_Col_T2_piL_span
import Theorems.hex_8e.hex_90.Thm_Formalism_L2_Col_T2_mu_eq_log_ht
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_1e.hex_17.Thm_Formalism_HN_htGram
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_12.hex_52.Thm_Formalism_LFunctionChainParameters_LLcv_covolume_exists
import Theorems.hex_68.hex_b8.Thm_Formalism_LFunctionChainParameters_LLcv_log_covolume_slope_mu
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.T2
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
namespace Formalism.L2.Col.T2
theorem _root_.solution (B Wh : HLat K) (hB : FrameOK B) (hW : Wh.Good) (hW0 : Wh.L ≠ ⊥)
    {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    (Ψ : (β → Wh.V) →ₗ[K] B.V) (hΨ : Function.Injective Ψ) (g : Matrix β β ℤ) (hg : 0 < g.det)
    (hmaj : ∀ v F F', majAt B.b B.X v (Ψ F) (Ψ F') =
      ∑ b, ∑ c, (g b c : ℂ) * majAt Wh.b Wh.X v (F b) (F' c)) :
    (withL B ((piL β Wh.L).map (Ψ.restrictScalars (𝓞 K)))).mu =
      Wh.mu - Real.log (g.det : ℝ) / (Fintype.card β : ℝ) := by
  classical
  have : FiniteDimensional K Wh.V := Module.Finite.of_basis Wh.b
  obtain ⟨w, e, he, heL, hsp⟩ := covolume_exists K Wh.V Wh.L
  obtain ⟨hrkW, hw, hdet, -, -⟩ := log_covolume_slope_mu K Wh.V Wh.ι Wh.b Wh.X hW.1 w e Wh.L he hW.2.1 hW0 hsp
  obtain ⟨hG1, hG2⟩ := htGram K Wh.V Wh.ι Wh.b Wh.X hW.1 w e he
  have heL' : Submodule.span (𝓞 K) (Set.range e) ≤ Wh.L :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact heL a)
  have hG3 := hG2 Wh.L hW.2.1 heL' hrkW
  have hspT : Submodule.span K (Set.range e) = ⊤ := hsp ▸ hW.2.2
  set n := Fintype.card β with hn
  have hn0 : 0 < n := Fintype.card_pos
  let ε : Fin (n * w) ≃ β × Fin w :=
    finProdFinEquiv.symm.trans ((Fintype.equivFin β).symm.prodCongr (Equiv.refl _))
  let P : β × Fin w → (β → Wh.V) := fun p => Pi.single p.1 (e p.2)
  let E : Fin (n * w) → B.V := fun k => Ψ (P (ε k))
  let bW : Basis (Fin w) K Wh.V := Basis.mk he hspT.ge
  let bP : Basis (Σ _ : β, Fin w) K (β → Wh.V) := Pi.basis fun _ => bW
  have hP : ∀ p, P p = bP ⟨p.1, p.2⟩ := by
    intro p
    simp [P, bP, bW, Pi.basis_apply, Basis.mk_apply]
  have hPli : LinearIndependent K P := by
    have h1 := bP.linearIndependent.comp (fun p : β × Fin w => (⟨p.1, p.2⟩ : Σ _ : β, Fin w))
      (fun p q h => by
        obtain ⟨p1, p2⟩ := p
        obtain ⟨q1, q2⟩ := q
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2)
    have h2 : P = bP ∘ fun p : β × Fin w => (⟨p.1, p.2⟩ : Σ _ : β, Fin w) := funext hP
    rw [h2]
    exact h1
  have hPsp : Submodule.span K (Set.range P) = ⊤ := by
    rw [eq_top_iff, ← bP.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨⟨b, i⟩, rfl⟩
    exact ⟨(b, i), hP (b, i)⟩
  have hEli : LinearIndependent K E :=
    (hPli.map' Ψ (LinearMap.ker_eq_bot.2 hΨ)).comp ε ε.injective
  have hrange : Set.range E = Ψ '' Set.range P := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨P (ε k), ⟨ε k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨ε.symm p, by simp [E]⟩
  set LN : Submodule (𝓞 K) B.V := (piL β Wh.L).map (Ψ.restrictScalars (𝓞 K)) with hLN
  have hspanE : Submodule.span (𝓞 K) (Set.range E) =
      (piL β (Submodule.span (𝓞 K) (Set.range e))).map (Ψ.restrictScalars (𝓞 K)) := by
    rw [piL_span, Submodule.map_span, hrange]
    rfl
  have hEle : Submodule.span (𝓞 K) (Set.range E) ≤ LN := by
    rw [hspanE]
    exact Submodule.map_mono fun F hF b hb => heL' (hF b hb)
  have hLNfg : LN.FG := (Submodule.fg_pi fun _ => hW.2.1).map _
  have hnw : 0 < n * w := Nat.mul_pos hn0 hw
  have hLN0 : LN ≠ ⊥ := by
    intro h0
    have h1 : E ⟨0, hnw⟩ ∈ LN := hEle (Submodule.subset_span ⟨_, rfl⟩)
    rw [h0, Submodule.mem_bot] at h1
    exact hEli.ne_zero _ h1
  have hspK : Submodule.span K (LN : Set B.V) = Submodule.span K (Set.range E) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨F, -, rfl⟩
      have h1 : F ∈ Submodule.span K (Set.range P) := hPsp ▸ Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := Ψ) h1
      rw [Submodule.map_span, ← hrange] at h2
      exact h2
    · apply Submodule.span_mono
      rintro _ ⟨k, rfl⟩
      exact hEle (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨hrkN, -, -, -, -⟩ := log_covolume_slope_mu K B.V B.ι B.b B.X hB (n * w) E LN hEli hLNfg hLN0 hspK
  obtain ⟨hH1, hH2⟩ := htGram K B.V B.ι B.b B.X hB (n * w) E hEli
  have hH3 := hH2 LN hLNfg hEle hrkN
  have hidx : (Submodule.span (𝓞 K) (Set.range E)).toAddSubgroup.relIndex LN.toAddSubgroup =
      ((Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex Wh.L.toAddSubgroup) ^ n := by
    rw [hspanE, hLN, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
    exact (AddSubgroup.relIndex_map_map_of_injective _ _ hΨ).trans (relIndex_piL _ _)
  have hz : ∀ v (x : Wh.V), majAt Wh.b Wh.X v 0 x = 0 ∧ majAt Wh.b Wh.X v x 0 = 0 := by
    intro v x
    obtain ⟨-, -, h3, h4⟩ := isSesq_maj Wh.b Wh.X v
    constructor
    · have := h3 0 0 x
      simpa using this
    · have := h4 0 x 0
      simpa using this
  have hgram : ∀ v, gramPl B.b B.X v E =
      Matrix.reindex ε.symm ε.symm ((g.map (Int.cast : ℤ → ℂ)) ⊗ₖ gramPl Wh.b Wh.X v e) := by
    intro v
    ext k l
    simp only [gramPl, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, Matrix.map_apply, E, hmaj]
    rw [Finset.sum_eq_single (ε k).1, Finset.sum_eq_single (ε l).1]
    · simp [P]
    · intro c _ hc
      simp [P, Pi.single_eq_of_ne hc, (hz v _).2]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [P, Pi.single_eq_of_ne hb, (hz v _).1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let d : InfinitePlace K → ℝ := fun v => (gramPl Wh.b Wh.X v e).det.re
  have hd : ∀ v, 0 < d v := fun v => (hdet v).1
  have hdc : ∀ v, (gramPl Wh.b Wh.X v e).det = ((d v : ℝ) : ℂ) := fun v =>
    Complex.ext rfl (by simpa using (hdet v).2)
  have hdetE : ∀ v, (gramPl B.b B.X v E).det.re = (g.det : ℝ) ^ w * d v ^ n := by
    intro v
    have h1 : (g.map (Int.cast : ℤ → ℂ)).det = ((g.det : ℤ) : ℂ) := by
      have := (Int.castRingHom ℂ).map_det g
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [hgram, Matrix.det_reindex_self, Matrix.det_kronecker, h1, hdc, Fintype.card_fin]
    have : (((g.det : ℤ) : ℂ) ^ w * ((d v : ℝ) : ℂ) ^ Fintype.card β) =
        ((((g.det : ℝ) ^ w * d v ^ n : ℝ)) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_intCast]
    rw [this, Complex.ofReal_re]
  set I : ℕ := (Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex Wh.L.toAddSubgroup with hI
  have hWpos := (plLat K Wh.V Wh.ι Wh.b Wh.X hW.1 Wh.L hW.2.1).2.2
  have hNpos := (plLat K B.V B.ι B.b B.X hB LN hLNfg).2.2
  rw [hG1] at hG3
  rw [hH1, hidx] at hH3
  have hPpos : 0 < ∏ v, d v := Finset.prod_pos fun v _ => hd v
  have hIpos : (0 : ℝ) < (I : ℝ) := by
    have h1 : 0 < ht Wh.b Wh.X Wh.L * (I : ℝ) := by rw [hG3]; exact hPpos
    exact (pos_iff_pos_of_mul_pos h1).1 hWpos
  have hgR : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast hg
  have hlogW : Real.log (ht Wh.b Wh.X Wh.L) + Real.log I = ∑ v, Real.log (d v) := by
    rw [← Real.log_mul hWpos.ne' hIpos.ne', hG3, Real.log_prod]
    intro v _
    exact (hd v).ne'
  have hlogN : Real.log (ht B.b B.X LN) + n * Real.log I =
      (nPl K : ℝ) * (w * Real.log (g.det : ℝ)) + n * ∑ v, Real.log (d v) := by
    have h1 : Real.log (ht B.b B.X LN * ((I ^ n : ℕ) : ℝ)) = ∑ v, Real.log ((g.det : ℝ) ^ w * d v ^ n) := by
      rw [hH3, Real.log_prod]
      · exact Finset.sum_congr rfl fun v _ => by rw [hdetE]
      · intro v _
        rw [hdetE]
        exact (mul_pos (pow_pos hgR _) (pow_pos (hd v) _)).ne'
    rw [Nat.cast_pow] at h1
    rw [Real.log_mul hNpos.ne' (pow_pos hIpos _).ne', Real.log_pow] at h1
    rw [h1]
    have h2 : ∀ v, Real.log ((g.det : ℝ) ^ w * d v ^ n) = w * Real.log (g.det : ℝ) + n * Real.log (d v) := by
      intro v
      rw [Real.log_mul (pow_pos hgR _).ne' (pow_pos (hd v) _).ne', Real.log_pow, Real.log_pow]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    rfl
  have hnPl : (0 : ℝ) < (nPl K : ℝ) := by
    have : 0 < nPl K := Fintype.card_pos
    exact_mod_cast this
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  show muDef B.b B.X LN = muDef Wh.b Wh.X Wh.L - _
  rw [mu_eq_log_ht B.b B.X hB LN hLNfg hLN0, mu_eq_log_ht Wh.b Wh.X hW.1 Wh.L hW.2.1 hW0, hrkN, hrkW]
  have h3 : Real.log (ht B.b B.X LN) =
      (nPl K : ℝ) * (w * Real.log (g.det : ℝ)) + n * Real.log (ht Wh.b Wh.X Wh.L) := by
    rw [← hlogW] at hlogN
    linarith
  rw [h3]
  push_cast
  field_simp
  ring
end Formalism.L2.Col.T2

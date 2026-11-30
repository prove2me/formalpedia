-- Prove2me | solution 1 for Formalism.MainNotions.LocalQuadraticParts.all_embeddings_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:10.515187+00:00
-- url     : https://prove2.me/submissions/44933c4b-f913-40a3-b4f2-183a4964c655

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Theorems.hex_ea.hex_c8.Thm_Formalism_MainNotions_LocalQuadraticParts_sum_between
import Theorems.hex_0c.hex_8a.Thm_Formalism_MainNotions_LocalQuadraticParts_logLamC_cOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalQuadraticParts
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField IsDedekindDomain
namespace Formalism.MainNotions.LocalQuadraticParts
theorem _root_.solution {D : D7} {Z : DivX D} {A : AmbForm D (RowSide.sharp D)}
    (hI : ∀ σ : Fin D.what₂.Drows, ∀ j ∈ SizeData₂.lifts D, D.what₂.isot j (D.what₂.ft σ) ≠ ⊥)
    (h : PeterssonMetricHypotheses D Z A) : PeterssonBoundAllEmbeddings D Z A := by
  obtain ⟨h0, ⟨E, hm, ho, hd⟩, hD, hc⟩ := h

  have hLC : ∀ (c : E.Pi) (e : D.what₂.LL →+* ℂ), ∀ j ∈ SizeData₂.lifts D,
      logLamC E j c (ComplexEmbedding.conjugate e) = logLamC E j c e := by
    intro c e j hj
    unfold logLamC
    by_cases hh : ∃ π, E.cOf π = c ∧ D.what₂.isot j π ≠ ⊥
    · rw [dif_pos hh, dif_pos hh]
      exact hc j hj _ hh.choose_spec.2 e
    · rw [dif_neg hh, dif_neg hh]
  intro s
  by_cases hs : InfinitePlace.mk s = InfinitePlace.mk D.what₂.embLL
  · rcases InfinitePlace.mk_eq_iff.mp hs with h1 | h1
    · subst h1
      exact h0
    ·
      intro x q hq hx
      have h2 := h0 x q hq hx
      rw [← h1, InfinitePlace.mk_conjugate_eq, Z.kapR_conj] at h2
      have hinf : ∀ σ : Fin D.what₂.Drows,
          (∑ j ∈ SizeData₂.lifts D, Z.logLam j (D.what₂.ft σ) (ComplexEmbedding.conjugate s)) =
            ∑ j ∈ SizeData₂.lifts D, Z.logLam j (D.what₂.ft σ) s :=
        fun σ => Finset.sum_congr rfl fun j hj => hc j hj _ (hI σ j hj) s
      simp only [hinf] at h2
      exact h2
  · intro x q hq hx
    obtain ⟨xs, qs, hpart, hxs, hqs, hz⟩ := hd x q hq hx
    have hk : Z.kapR (InfinitePlace.mk s).embedding = Z.kapR s := by
      rcases InfinitePlace.embedding_mk_eq s with he | he
      · rw [he]
      · rw [he]
        exact Z.kapR_conj s
    have hl : ∀ c, ∀ j ∈ SizeData₂.lifts D,
        logLamC E j c (InfinitePlace.mk s).embedding = logLamC E j c s := by
      intro c j hj
      rcases InfinitePlace.embedding_mk_eq s with he | he
      · rw [he]
      · rw [he]
        exact hLC c s j hj
    have hmet : Formalism.HermitianLatticesTheory.normAt D.div.RR.b D.div.RR.X (InfinitePlace.mk s) x ^ 2 =
        ∑ c, Z.kapR s * Real.exp (∑ j ∈ SizeData₂.lifts D, logLamC E j c s) *
          qn A (InfinitePlace.mk s) (qs c) ^ 2 := by
      rw [← hxs, hm (InfinitePlace.mk s) hs xs qs (fun c => (hpart c).1.1) (fun c => (hpart c).2)
        (fun c => by rw [(hpart c).2]; exact (hpart c).1.2), hk]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_congr rfl (hl c)]
      try rfl
    have hqn : qn A (InfinitePlace.mk s) q ^ 2 = ∑ c, qn A (InfinitePlace.mk s) (qs c) ^ 2 := by
      rw [← hqs]
      exact ho _ qs (fun c => (hpart c).1)
    haveI : Nonempty (Fin D.what₂.Drows) := ⟨⟨0, hD⟩⟩
    have hsb := sum_between (ftP E) (fun c => ∑ j ∈ SizeData₂.lifts D, logLamC E j c s)
      (fun c => qn A (InfinitePlace.mk s) (qs c) ^ 2) (fun c => sq_nonneg _)
      (fun c hc' => by simp [hz c hc' (InfinitePlace.mk s)]) (Z.kapR s) (Z.kapR_pos s).le
    have hI' : ∀ σ, (∑ j ∈ SizeData₂.lifts D, logLamC E j (ftP E σ) s) =
        ∑ j ∈ SizeData₂.lifts D, Z.logLam j (D.what₂.ft σ) s :=
      fun σ => Finset.sum_congr rfl fun j hj => logLamC_cOf E hj _ (hI σ j hj) s
    simp only [hI'] at hsb
    rw [hmet, hqn]
    exact hsb
end Formalism.MainNotions.LocalQuadraticParts

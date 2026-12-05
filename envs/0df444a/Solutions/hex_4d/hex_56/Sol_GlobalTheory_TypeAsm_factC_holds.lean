-- Prove2me | solution 1 for GlobalTheory.TypeAsm.factC_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:01:59.928935+00:00
-- url     : https://prove2.me/submissions/71953571-3492-4a79-87e3-a150f741f7d4

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_3a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroupStatement
import Definitions.hex_ab.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralTensorBoundHypProofStatement
import Definitions.hex_d3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisingConstantsProductHypProofStatement
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
import Definitions.hex_bb.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPfRat
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_c7.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpFibreConstOf
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeLeCovolumeLocalAmplitudes
import Theorems.hex_29.hex_28.Thm_Formalism_L2_SG_Pf_AmpWinGlob_map_trInf
import Theorems.hex_46.hex_76.Thm_Formalism_L2_SG_Pf_AmpWinGlob_place_all
import Theorems.hex_c5.hex_fc.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_emb
import Theorems.hex_62.hex_64.Thm_Formalism_L2_SG_Pf_AmpWinLoc_map_muHl
import Theorems.hex_6e.hex_c3.Thm_Formalism_L2_SG_Pf_AmpWinLoc_muNB_haar
import Theorems.hex_02.hex_82.Thm_Formalism_L2_SG_Pf_AmpWinLoc_sf_muHl
import Theorems.hex_e6.hex_8d.Thm_Formalism_L2_SG_Pf_BaseOf_trG_closedEmb
import Theorems.hex_fe.hex_40.Thm_Formalism_L2_SG_Pf_FibreCounting_norm_chiN
import Theorems.hex_54.hex_a2.Thm_Formalism_L2_SG_Pf_LTL_hsNormSq_nonneg
import Theorems.hex_c2.hex_45.Thm_Formalism_L2_SG_Pf_LTL_hsNormSq_smul
import Theorems.hex_e4.hex_58.Thm_Formalism_L2_SG_Pf_RelChar_relCharC_holds
import Theorems.hex_b0.hex_fd.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_eq
import Theorems.hex_6e.hex_65.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_sub
import Theorems.hex_3d.hex_f5.Thm_Formalism_L2_SG_Pf_WuDec_Nloc_sub
import Theorems.hex_dc.hex_9b.Thm_Formalism_L2_SG_Pf_WuDec_enorm_Wu
import Theorems.hex_a3.hex_4c.Thm_Formalism_L2_SG_Pf_WuDec_mul_mem_Sloc
import Theorems.hex_1f.hex_6f.Thm_Formalism_L2_SG_Pf_WuDec_norm_Wloc_inv
import Theorems.hex_96.hex_80.Thm_Formalism_L2_SG_Pf_WuDec_place_facts
import Theorems.hex_02.hex_8e.Thm_Formalism_L2_SG_Pf_finrank_Vpi
import Theorems.hex_0b.hex_00.Thm_Formalism_L2_SG_Pf_formAllC_holds
import Theorems.hex_47.hex_82.Thm_GlobalTheory_PullbackComparison_eM_emb
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_PullbackComparison_inv_muL
import Theorems.hex_11.hex_d3.Thm_GlobalTheory_PullbackComparison_map_muL
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_PullbackComparison_map_nuL
import Theorems.hex_20.hex_51.Thm_GlobalTheory_PullbackComparison_rset_iff
import Theorems.hex_97.hex_eb.Thm_GlobalTheory_PullbackComparison_sf_muL
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_PullbackComparison_sf_nuL
import Theorems.hex_98.hex_34.Thm_GlobalTheory_PullbackComparison_weil_loc
import Theorems.hex_b3.hex_f3.Thm_GlobalTheory_PullbackComparison_weil_pi
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_T_haarMeasure_besselUnitary_eq_pullback_product
import Theorems.hex_27.hex_fb.Thm_GlobalTheory_T_l2SG_phiOf_eq_l2SG_wT_of_goodLoc
import Theorems.hex_0a.hex_ee.Thm_GlobalTheory_T_orbitalIntegralTensorBoundHyp_proof
import Theorems.hex_01.hex_42.Thm_GlobalTheory_UnitW_loc_at
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958
import Theorems.hex_2c.hex_ef.Thm_P2M_Formalism_L2_SG_Pf_LocJEq_locJ_map_eq__5f0f6bb15d6e
import Theorems.hex_17.hex_4a.Thm_QPK_haar_measure_uniqueness
import Theorems.hex_a3.hex_01.Thm_QPK_invOn_pi
import Theorems.hex_1f.hex_c5.Thm_QPK_isGrp_pi
import Theorems.hex_40.hex_74.Thm_QPK_lintegral_fintype_prod
import Theorems.hex_ab.hex_fb.Thm_QPK_lintegral_pi_prod_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
namespace GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem pullC_holds : GlobalTheory.TypeAsm.PullC := by
  intro D X Y u C t μ ν h
  have hH : ∀ τ, IsHaarOn (Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹) (μ τ) := fun τ => (h τ).2.1
  have hC : ∀ τ, ν τ {x | Matrix.of x ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0 := fun τ => (h τ).2.2.2.1
  have hQ := fun τ => (h τ).2.2.2.2
  haveI : ∀ τ, SigmaFinite (μ τ) := fun τ => (h τ).1
  haveI : ∀ τ, SigmaFinite (ν τ) := fun τ => (h τ).2.2.1
  set μl : ∀ τ : D.what₂.Tau, Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) := fun τ => (μ τ).comap (eM C τ) with hμl
  set νl' : ∀ τ : D.what₂.Tau, Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) :=
    fun τ => (ν τ).comap (Formalism.L2.SG.Pf.LocJEq.Smap C τ (t.pt.1 (vOf X τ))) with hνl'
  haveI : ∀ τ, SigmaFinite (μl τ) := fun τ => sf_muL C t τ (hH τ)
  haveI : ∀ τ, SigmaFinite (νl' τ) := fun τ => sf_nuL C t τ (hC τ)
  have hmap : ∀ τ, (μl τ).map (eM C τ) = μ τ := fun τ => map_muL C t τ (hH τ)
  set Rq : (∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) ≃ᵐ X.B.I.Ginf :=
    MeasurableEquiv.piCongrLeft (fun v => Formalism.REAL.UJ (X.B.I.ε v)) X.pl.symm with hRq
  have hRq_apply : ∀ p τ, Rq p (vOf X τ) = p τ := fun p τ => Equiv.piCongrLeft_apply_apply _ _ _ _
  have hRq_symm : ∀ x τ, Rq.symm x τ = x (vOf X τ) := by
    intro x τ
    have := hRq_apply (Rq.symm x) τ
    rw [Rq.apply_symm_apply] at this
    exact this.symm
  have hRq_mul : ∀ p q, Rq (p * q) = Rq p * Rq q := by
    intro p q
    funext v
    obtain ⟨τ, rfl⟩ := X.pl.symm.surjective v
    show Rq (p * q) (vOf X τ) = Rq p (vOf X τ) * Rq q (vOf X τ)
    rw [hRq_apply, hRq_apply, hRq_apply]
    rfl
  set νl : ∀ v : InfinitePlace X.B.I.F, Measure (Formalism.REAL.UJ (X.B.I.ε v)) :=
    Equiv.piCongrLeft (fun v => Measure (Formalism.REAL.UJ (X.B.I.ε v))) X.pl.symm νl' with hνldef
  have hνl : ∀ τ, νl (vOf X τ) = νl' τ := fun τ => Equiv.piCongrLeft_apply_apply _ _ _ _
  have hsνl : ∀ v, SigmaFinite (νl v) := by
    intro v
    obtain ⟨τ, rfl⟩ := X.pl.symm.surjective v
    have := (inferInstance : SigmaFinite (νl' τ))
    rw [← hνl τ] at this
    exact this
  have hpiν : Measure.pi νl = (Measure.pi νl').map Rq := by
    rw [← (measurePreserving_piCongrLeft νl X.pl.symm).map_eq]
    congr 2
    funext τ
    exact hνl τ
  have hpiG : Formalism.L2.SG.ProjRows.muInf X.B.I =
      (Measure.pi fun τ : D.what₂.Tau => Formalism.REAL.muG (X.B.I.ε (vOf X τ))).map Rq :=
    ((measurePreserving_piCongrLeft (fun v => Formalism.REAL.muG (X.B.I.ε v)) X.pl.symm).map_eq).symm
  set E : (∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) → D.what₂.Tau → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS :=
    fun p τ => eM C τ (p τ) with hEdef
  have hE : MeasurableEmbedding E := by
    refine MeasurableEmbedding.of_measurable_inverse
      (g := fun y τ => Function.extend (eM C τ) id (fun _ => (1 : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))) (y τ))
      (measurable_pi_lambda _ fun τ => (eM_emb C τ).measurable.comp (measurable_pi_apply τ)) ?_
      (measurable_pi_lambda _ fun τ =>
        ((eM_emb C τ).measurable_extend measurable_id measurable_const).comp (measurable_pi_apply τ)) ?_
    · have : Set.range E = Set.univ.pi fun τ => Set.range (eM C τ) := by
        ext y
        simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro ⟨p, rfl⟩ τ
          exact ⟨p τ, rfl⟩
        · intro hy
          choose p hp using hy
          exact ⟨p, funext hp⟩
      rw [this]
      exact MeasurableSet.univ_pi fun τ => (eM_emb C τ).measurableSet_range
    · intro p
      funext τ
      exact (eM_emb C τ).injective.extend_apply id _ (p τ)
  have hpiμ : Measure.pi μ = (Measure.pi μl).map E := by
    haveI : ∀ τ, SigmaFinite ((μl τ).map (eM C τ)) := fun τ => by rw [hmap τ]; infer_instance
    rw [Measure.pi_map_pi (μ := μl) (f := fun τ => eM C τ) (fun τ => (eM_emb C τ).measurable.aemeasurable)]
    congr 1
    funext τ
    exact (hmap τ).symm
  refine ⟨(Measure.pi μl).map Rq, νl, hsνl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Rq.sigmaFinite_map
  · intro h0
    have h1 : Measure.pi μl = 0 := (Measure.map_eq_zero_iff Rq.measurable.aemeasurable).1 h0
    have h2 : Measure.pi μl Set.univ = 0 := by rw [h1]; rfl
    rw [Measure.pi_univ, Finset.prod_eq_zero_iff] at h2
    obtain ⟨τ, -, hτ⟩ := h2
    rw [Measure.measure_univ_eq_zero] at hτ
    apply (hH τ).2.1
    rw [← hmap τ, hτ, Measure.map_zero]
  · rw [Rq.map_apply]
    refine measure_mono_null (t := ⋃ τ, Function.eval τ ⁻¹'
      {a : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) | Matrix.of (eM C τ a) ∉ Rset D.R.k D.R.rS (GlobalTheory.TypeAsm.gamT C t τ)⁻¹}) ?_
      (measure_iUnion_null fun τ => Measure.pi_eval_preimage_null _ ?_)
    · intro p hp
      have hp' : Rq p ∉ Formalism.L2.SG.TermOp.Vanish.Rset t := hp
      rw [rset_iff C t] at hp'
      push_neg at hp'
      obtain ⟨τ, hτ⟩ := hp'
      rw [hRq_apply] at hτ
      exact Set.mem_iUnion.2 ⟨τ, hτ⟩
    · show ((μ τ).comap (eM C τ)) _ = 0
      rw [(eM_emb C τ).comap_apply]
      refine measure_mono_null ?_ (hH τ).2.2.1
      rintro _ ⟨a, ha, rfl⟩
      exact ha
  · intro s hs
    have hinvs : ∀ τ, (μl τ).map (fun a => Rq.symm s τ * a) = μl τ := by
      intro τ
      refine inv_muL C t τ (hH τ) _ ?_
      rw [hRq_symm]
      exact (rset_iff C t s).1 hs τ
    haveI : ∀ τ, SigmaFinite ((μl τ).map (fun a => Rq.symm s τ * a)) := fun τ => by rw [hinvs τ]; infer_instance
    have hpm := Measure.pi_map_pi (μ := μl) (f := fun τ a => Rq.symm s τ * a)
      (fun τ => (measurable_const_mul _).aemeasurable)
    have hcomp : (fun x => s * x) ∘ Rq = Rq ∘ (fun (p : ∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
        (i : D.what₂.Tau) => Rq.symm s i * p i) := by
      funext p
      show s * Rq p = Rq (Rq.symm s * p)
      rw [hRq_mul, Rq.apply_symm_apply]
    have hmeas : Measurable (fun (p : ∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
        (i : D.what₂.Tau) => Rq.symm s i * p i) :=
      measurable_pi_lambda _ fun τ => (measurable_const_mul _).comp (measurable_pi_apply τ)
    rw [Measure.map_map (measurable_const_mul s) Rq.measurable, hcomp,
      ← Measure.map_map Rq.measurable hmeas, hpm]
    congr 2
    funext τ
    exact hinvs τ
  · intro f hf
    rw [hpiG, hpiν, lintegral_map_equiv, lintegral_map_equiv]
    simp_rw [lintegral_map_equiv, ← hRq_mul]
    exact weil_pi (fun τ => Formalism.REAL.muG (X.B.I.ε (vOf X τ))) μl νl'
      (fun τ g hg => weil_loc C t τ (hH τ) (hC τ) (hQ τ) g hg) (fun p => f (Rq p)) (hf.comp Rq.measurable)
  · intro K _
    rw [Rq.map_apply, hpiμ, hE.map_apply]
    congr 1
    ext p
    constructor
    · intro hp
      refine ⟨Rq p, hp, funext fun τ => ?_⟩
      show eM C τ (Rq p (vOf X τ)) = eM C τ (p τ)
      rw [hRq_apply]
    · rintro ⟨x, hx, hxE⟩
      have hpx : p = Rq.symm x := funext fun τ => by
        rw [hRq_symm]
        exact ((eM_emb C τ).injective (congrFun hxE τ)).symm
      show Rq p ∈ K
      rw [hpx, Rq.apply_symm_apply]
      exact hx
  · intro τ
    rw [hνl τ]
    exact map_nuL C t τ (hC τ)
end GlobalTheory.PullbackComparison
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.localHaarMeasures_pullback_realGroup : GlobalTheory.TypeAsm.PullC := by
  first | exact @GlobalTheory.PullbackComparison.pullC_holds | exact GlobalTheory.PullbackComparison.pullC_holds | (intros; apply GlobalTheory.PullbackComparison.pullC_holds <;> assumption)
end
section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitW
open Formalism.L2.SG.Pf.AmpWinLoc Formalism.L2.SG.Pf.Choice
theorem map_trI_H {D : D7} {X : HidaSetting D} (C : Choice X 1) (u : D.what₂.Word) :
    (Measure.pi (Formalism.L2.SG.Pf.AmpWinGlob.muHv C u)).map (trI C) = Measure.pi (C.muW u) := by
  have hPemb : MeasurableEmbedding
      (Pi.map (fun τ => eT C τ (X.pl.symm τ)) : (∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (X.pl.symm τ))) → _) :=
    (Topology.IsClosedEmbedding.piMap fun τ =>
      Formalism.L2.SG.Pf.BaseOf.trG_closedEmb (n_eq' X) (X.B.I.ε (X.pl.symm τ)) (C.isT τ).2.1).measurableEmbedding
  have htr : trI C = (Pi.map (fun τ => eT C τ (X.pl.symm τ)) :
      (∀ τ : D.what₂.Tau, Formalism.REAL.UJ (X.B.I.ε (X.pl.symm τ))) → _) ∘
      (MeasurableEquiv.piCongrLeft (fun v => Formalism.REAL.UJ (X.B.I.ε v)) X.pl.symm).symm := by
    funext x τ
    rfl
  haveI : ∀ v, SigmaFinite (Formalism.L2.SG.Pf.AmpWinGlob.muHv C u v) := fun v => by
    have key : ∀ (τ : D.what₂.Tau) (w : InfinitePlace X.B.I.F), vOf X τ = w → SigmaFinite (muHl C u τ w) := by
      rintro τ w rfl; exact sf_muHl C u τ
    exact key (X.pl v) v (X.pl.symm_apply_apply v)
  rw [htr, ← Measure.map_map hPemb.measurable (MeasurableEquiv.measurable _)]
  have h1 : (Measure.pi (Formalism.L2.SG.Pf.AmpWinGlob.muHv C u)).map
      (MeasurableEquiv.piCongrLeft (fun v => Formalism.REAL.UJ (X.B.I.ε v)) X.pl.symm).symm =
      Measure.pi (fun τ => Formalism.L2.SG.Pf.AmpWinGlob.muHv C u (X.pl.symm τ)) :=
    ((measurePreserving_piCongrLeft (Formalism.L2.SG.Pf.AmpWinGlob.muHv C u) X.pl.symm).symm _).map_eq
  have h2 : (fun τ => Formalism.L2.SG.Pf.AmpWinGlob.muHv C u (X.pl.symm τ)) = fun τ => muHl C u τ (X.pl.symm τ) := by
    funext τ
    show muHl C u (X.pl (X.pl.symm τ)) (X.pl.symm τ) = muHl C u τ (X.pl.symm τ)
    rw [Equiv.apply_symm_apply]
  rw [h1, h2]
  have hmap : ∀ τ, (muHl C u τ (X.pl.symm τ)).map (eT C τ (X.pl.symm τ)) = C.muW u τ := fun τ => map_muHl C u τ
  have : ∀ τ, SigmaFinite ((muHl C u τ (X.pl.symm τ)).map (eT C τ (X.pl.symm τ))) := fun τ => by
    rw [hmap τ]; exact (C.muW_haar u τ).1
  refine (Measure.pi_map_pi (μ := fun τ => muHl C u τ (X.pl.symm τ)) (f := fun τ => eT C τ (X.pl.symm τ))
    (fun τ => (eT_emb C τ (X.pl.symm τ)).measurable.aemeasurable)).trans ?_
  simp_rw [hmap]
end GlobalTheory.UnitW
end
section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitW
open Formalism.L2.SG.Pf.AmpWinLoc Formalism.L2.SG.Pf.Choice
theorem prod_l2SG_eq : ∀ (D : D7) (X : HidaSetting D) (C : Choice X 1) (hB : WuBessel C), GoodLoc C hB →
    ∀ (u : D.what₂.Word) (cN cH : ℝ≥0∞), cN ≠ 0 → cN ≠ ⊤ → cH ≠ 0 → cH ≠ ⊤ →
    (∀ A : Set X.B.I.Ginf, MeasurableSet A → X.muN u A = cN * Measure.pi (fun _ : D.what₂.Tau => muNB D 1) (trI C '' A)) →
    (∀ A : Set X.B.I.Ginf, MeasurableSet A → X.muH u A = cH * Measure.pi (C.muW u) (trI C '' A)) →
    ∏ τ, l2SG (C.nuS u τ) (wT C u τ) = cN * cH := by
  intro D X C hB _ u cN cH hN0 hNt hH0 hHt hN hH
  have hv : ∀ v, vOf X (X.pl v) = v := fun v => X.pl.symm_apply_apply v
  have loc := fun v => loc_at C u (X.pl v) v (hv v)
  choose hsN hsH hconc β hβm hβ1 hβl using loc
  set μN : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v)) := fun v => muNl C (X.pl v) v with hμN
  set μH : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v)) := fun v => muHl C u (X.pl v) v with hμH
  haveI : ∀ v, SigmaFinite (μN v) := hsN
  haveI : ∀ v, SigmaFinite (μH v) := hsH
  haveI : SigmaFinite (muNB D 1) := (muNB_haar (D := D) one_pos).1
  haveI : ∀ τ, SigmaFinite (C.muW u τ) := fun τ => (C.muW_haar u τ).1
  obtain ⟨hemb0, hmapN⟩ := Formalism.L2.SG.Pf.AmpWinGlob.map_trInf C (fun v => hsN v) one_pos
  have hemb : MeasurableEmbedding (trI C) := hemb0
  have hmapH := map_trI_H C u
  have eN : X.muN u = cN • Measure.pi μN := by
    ext A hA
    have hc : Measure.pi (fun _ : D.what₂.Tau => muNB D 1) (trI C '' A) = Measure.pi μN A := by
      rw [← show (Measure.pi μN).map (trI C) = Measure.pi (fun _ : D.what₂.Tau => muNB D 1) from hmapN,
        hemb.map_apply, Set.preimage_image_eq _ hemb.injective]
    rw [hN A hA, hc, Measure.smul_apply, smul_eq_mul]
  have eH : X.muH u = cH • Measure.pi μH := by
    ext A hA
    have hc : Measure.pi (C.muW u) (trI C '' A) = Measure.pi μH A := by
      rw [← show (Measure.pi μH).map (trI C) = Measure.pi (C.muW u) from hmapH,
        hemb.map_apply, Set.preimage_image_eq _ hemb.injective]
    rw [hH A hA, hc, Measure.smul_apply, smul_eq_mul]
  set F : ∀ v, Formalism.REAL.UJ (X.B.I.ε v) → ℝ≥0∞ := fun v y => ‖X.Wloc u v y‖ₑ ^ 2 with hFdef
  have hFm : ∀ v, Measurable (F v) := fun v => (X.Wloc_cont u v).enorm.measurable.pow_const 2
  set f : X.B.I.Ginf → ℝ≥0∞ := fun x => ∏ v, β v (x v) * F v (x v) with hfdef
  have hfm : Measurable f :=
    Finset.measurable_prod _ fun v _ =>
      ((hβm v).comp (measurable_pi_apply v)).mul ((hFm v).comp (measurable_pi_apply v))
  have key := X.nuQ_weil u f hfm
  have hL1 : ∫⁻ x, f x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = ∏ τ, l2SG (C.nuS u τ) (wT C u τ) := by
    rw [hfdef, Formalism.L2.SG.ProjRows.muInf,
      QPK.lintegral_fintype_prod (fun v y => β v y * F v y) (fun v => (hβm v).mul (hFm v))]
    rw [← Fintype.prod_equiv X.pl (fun v => l2SG (C.nuS u (X.pl v)) (wT C u (X.pl v))) _ (fun v => rfl)]
    exact Finset.prod_congr rfl fun v _ => hβl v
  have hin : ∀ x, ∫⁻ s, f (s * x) ∂((X.muN u).prod (X.muH u)).map (fun p => p.1 * p.2) =
      (cN * cH) * ‖X.Wu u x‖ₑ ^ 2 := by
    intro x
    rw [lintegral_map (f := fun s => f (s * x))
      (show Measurable (fun s => f (s * x)) from hfm.comp (measurable_mul_const x)) measurable_mul,
      eN, eH, Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure,
      lintegral_smul_measure]
    have h1 : ∀ p : X.B.I.Ginf × X.B.I.Ginf,
        f (p.1 * p.2 * x) = ∏ v, (fun v z => β v (z * x v) * F v (z * x v)) v (p.1 v * p.2 v) :=
      fun p => rfl
    simp_rw [h1]
    rw [QPK.lintegral_pi_prod_mul μN μH (fun v z => β v (z * x v) * F v (z * x v))
      (fun v => ((hβm v).comp (measurable_mul_const _)).mul ((hFm v).comp (measurable_mul_const _)))]
    have h2 : ∀ v, ∫⁻ s, β v (s * x v) * F v (s * x v) ∂(QPK.mulMap (μN v) (μH v)) = F v (x v) := by
      intro v
      have hae : ∀ᵐ s ∂(QPK.mulMap (μN v) (μH v)),
          s ∈ QPK.prodSet (Formalism.L2.SG.Pf.WuDec.Nloc X u v) (Formalism.L2.SG.Pf.WuDec.Hfix X u v) :=
        mem_ae_iff.mpr (hconc v)
      rw [lintegral_congr_ae (g := fun s => β v (s * x v) * F v (x v)) (hae.mono fun s hs => by
        obtain ⟨m, hm, h, hh, rfl⟩ := hs
        have hh' : h ∈ Formalism.L2.SG.Pf.WuDec.Hloc X u v := by rw [Formalism.L2.SG.Pf.WuDec.Hloc_eq]; exact hh
        have hs : m * h ∈ Formalism.L2.SG.Pf.WuDec.Sloc X u v :=
          Formalism.L2.SG.Pf.WuDec.mul_mem_Sloc X u _ (Formalism.L2.SG.Pf.WuDec.Nloc_sub X u _ hm)
            (Formalism.L2.SG.Pf.WuDec.Hloc_sub X u _ hh')
        show β v (m * h * x v) * ‖X.Wloc u v (m * h * x v)‖ₑ ^ 2 = β v (m * h * x v) * ‖X.Wloc u v (x v)‖ₑ ^ 2
        rw [← enorm_norm (X.Wloc u v (m * h * x v)), Formalism.L2.SG.Pf.WuDec.norm_Wloc_inv X u _ hs, enorm_norm])]
      rw [lintegral_mul_const _ (show Measurable (fun s => β v (s * x v)) from
        (hβm v).comp (measurable_mul_const _)), hβ1 v, one_mul]
    simp_rw [h2]
    have h3 : ∏ v, F v (x v) = ‖X.Wu u x‖ₑ ^ 2 := by
      rw [Formalism.L2.SG.Pf.WuDec.enorm_Wu X u x, Finset.prod_pow]
    rw [h3, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hin] at key
  have hW1 : ∫⁻ x, ‖X.Wu u x‖ₑ ^ 2 ∂(X.nuQ u) = 1 := (X.Wu_spec u).2.2.2.2
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hNt hHt), hW1, mul_one, hL1] at key
  exact key
end GlobalTheory.UnitW
end
section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.prod_localQuotientMass_eq_measureRatio : ∀ (D : D7) (X : HidaSetting D) (C : Choice X 1) (hB : WuBessel C), GoodLoc C hB → ∀ (u : D.what₂.Word) (cN cH : ℝ≥0∞), cN ≠ 0 → cN ≠ ⊤ → cH ≠ 0 → cH ≠ ⊤ → (∀ A : Set X.B.I.Ginf, MeasurableSet A → X.muN u A = cN * Measure.pi (fun _ : D.what₂.Tau => muNB D 1) (trI C '' A)) → (∀ A : Set X.B.I.Ginf, MeasurableSet A → X.muH u A = cH * Measure.pi (C.muW u) (trI C '' A)) → ∏ τ, l2SG (C.nuS u τ) (wT C u τ) = cN * cH := by
  first | exact @GlobalTheory.UnitW.prod_l2SG_eq | exact GlobalTheory.UnitW.prod_l2SG_eq | (intros; apply GlobalTheory.UnitW.prod_l2SG_eq <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
  Formalism.L2.SG.Pf.AmpWinLoc Formalism.L2.SG.Pf.WuDec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
theorem muN_eq_const_mul_pi_trI : ∀ (D : D7) (X : HidaSetting D) (C : Choice X 1) (hB : WuBessel C), GoodLoc C hB →
    ∀ u : D.what₂.Word, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ A : Set X.B.I.Ginf, MeasurableSet A →
      X.muN u A = c * Measure.pi (fun _ : D.what₂.Tau => muNB D 1) (trI C '' A) := by
  intro D X C hB hG u
  choose hsfN hsfH hN hH hH1 hconc β hβm hβ1 hloc using
    Formalism.L2.SG.Pf.AmpWinGlob.place_all C u hG.1 hB
  have hpiN : Set.pi Set.univ (Nloc X u) = X.NinfU u := by
    ext s; simp only [Set.mem_pi, Set.mem_univ, true_implies]; exact Iff.rfl
  obtain ⟨h1, h2, h3, h4⟩ := X.muN_haar u
  obtain ⟨cN, hcN0, hcNt, hcN⟩ := QPK.haar_measure_uniqueness X.B.I.Ginf (Set.pi Set.univ (Nloc X u))
    (isClosed_set_pi fun v _ => (place_facts X u v).1) (QPK.isGrp_pi _ fun v => (place_facts X u v).2.2.1)
    (X.muN u) (Measure.pi (Formalism.L2.SG.Pf.AmpWinGlob.muNv C)) ⟨h1, h2, by rw [hpiN]; exact h3, by rw [hpiN]; exact h4⟩
    (QPK.invOn_pi _ _ hN)
  obtain ⟨hemb, hmapT⟩ := Formalism.L2.SG.Pf.AmpWinGlob.map_trInf C (fun v => hsfN v) one_pos
  refine ⟨cN, hcN0, hcNt, fun A _ => ?_⟩
  have htr : trI C = Formalism.L2.SG.LoopTerm.trInf C := rfl
  have hcov : Measure.pi (Formalism.L2.SG.Pf.AmpWinGlob.muNv C) A =
      Measure.pi (fun _ : D.what₂.Tau => muNB D 1) (trI C '' A) := by
    rw [htr, show Measure.pi (fun _ : D.what₂.Tau => muNB D 1) = Formalism.L2.SG.LoopTerm.dnB D 1 from rfl, ← hmapT,
      hemb.map_apply, Set.preimage_image_eq _ hemb.injective]
  rw [hcN, Measure.smul_apply, smul_eq_mul, hcov]
end GlobalTheory
end
end
section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unipotentHaar_eq_const_mul_transported_product : ∀ (D : D7) (X : HidaSetting D) (C : Choice X 1) (hB : WuBessel C), GoodLoc C hB → ∀ u : D.what₂.Word, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ A : Set X.B.I.Ginf, MeasurableSet A → X.muN u A = c * Measure.pi (fun _ : D.what₂.Tau => muNB D 1) (trI C '' A) := by
  first | exact @GlobalTheory.muN_eq_const_mul_pi_trI | exact GlobalTheory.muN_eq_const_mul_pi_trI | (intros; apply GlobalTheory.muN_eq_const_mul_pi_trI <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalConst
theorem constC : ConstC := by
  intro D X Y u C hB hG hcov
  have hS : ∀ τ, GoodS D (lamD D τ) (locS hB u u τ) := fun τ => (hG.2 u τ).2
  have hc : ∀ τ, 0 < cOf hB u τ := fun τ => (hS τ).2.2.2.2.2.2.2.1
  set d : D.what₂.Tau → ℝ := fun τ => (Module.finrank ℂ (X.Vloc u (vOf X τ)) : ℝ) with hd
  set L : D.what₂.Tau → ℝ := fun τ => (l2SG (C.nuS u τ) (phiOf hB u τ)).toReal with hL
  have hcL : ∀ τ, cOf hB u τ = L τ / d τ := fun τ => rfl
  have hdpos : ∀ τ, 0 < d τ := by
    intro τ
    rcases (show (0:ℝ) ≤ d τ by positivity).lt_or_eq with h | h
    · exact h
    · have := hc τ; rw [hcL, ← h, div_zero] at this; exact absurd this (lt_irrefl 0)
  have hLpos : ∀ τ, 0 < L τ := by
    intro τ
    rcases (show (0:ℝ) ≤ L τ from ENNReal.toReal_nonneg).lt_or_eq with h | h
    · exact h
    · have := hc τ; rw [hcL, ← h, zero_div] at this; exact absurd this (lt_irrefl 0)
  refine ⟨fun τ => ⟨hc τ, ?_⟩, ?_⟩
  · have e : cOf hB u τ * (Module.finrank ℂ (X.Vloc u (vOf X τ)) : ℝ) /
        (l2SG (C.nuS u τ) (phiOf hB u τ)).toReal = 1 := by
      change L τ / d τ * d τ / L τ = 1
      field_simp [(hdpos τ).ne', (hLpos τ).ne']
    unfold sclOf
    rw [e, Real.sqrt_one, Complex.ofReal_one]
  ·
    obtain ⟨cN, hN0, hNT, hN⟩ := GlobalTheory.T.unipotentHaar_eq_const_mul_transported_product D X C hB hG u
    obtain ⟨cH, hH0, hHT, hHu, hH⟩ := GlobalTheory.T.haarMeasure_besselUnitary_eq_pullback_product D X C hB hG u
    have hP := GlobalTheory.T.prod_localQuotientMass_eq_measureRatio D X C hB hG u cN cH hN0 hNT hH0 hHT hN hH
    have hP' : ∏ τ, l2SG (C.nuS u τ) (phiOf hB u τ) = cN * cH := by
      rw [← hP]; exact Finset.prod_congr rfl fun τ _ => GlobalTheory.T.l2SG_phiOf_eq_l2SG_wT_of_goodLoc D X C hB hG u τ
    have hFN : MeasurableSet (Y.FN u) := (Y.FN_fund u).1
    have hmN : (X.muN u (Y.FN u)).toReal = cN.toReal * (covN C Y u).toReal := by
      rw [hN _ hFN, ENNReal.toReal_mul]; rfl
    have hmH : (X.muH u Set.univ).toReal = cH.toReal := by rw [hHu]
    have hkey : (∏ τ, L τ) * (covN C Y u).toReal =
        (X.muN u (Y.FN u)).toReal * (X.muH u Set.univ).toReal := by
      have : (∏ τ, L τ) = (∏ τ, l2SG (C.nuS u τ) (phiOf hB u τ)).toReal := by
        rw [ENNReal.toReal_prod]
      rw [this, hP', ENNReal.toReal_mul, hmN, hmH]; ring
    have hdd : (Module.finrank ℂ (X.Vpi u) : ℝ) = ∏ τ, d τ := by
      rw [Formalism.L2.SG.Pf.finrank_Vpi X u, Nat.cast_prod]
      exact (Fintype.prod_equiv X.pl.symm (fun τ => d τ) _ fun τ => rfl).symm
    have hprod : ∏ τ, cOf hB u τ = (∏ τ, L τ) / ∏ τ, d τ := by
      rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun τ _ => hcL τ
    unfold Formalism.L2.SG.TermOp.scl Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X
    rw [hprod, ← hdd]
    set mN := (X.muN u (Y.FN u)).toReal
    set mH := (X.muH u Set.univ).toReal
    set dd := (Module.finrank ℂ (X.Vpi u) : ℝ)
    set V := X.volK2
    set cv := (covN C Y u).toReal
    have hdd0 : 0 < dd := by rw [hdd]; exact Finset.prod_pos fun τ _ => hdpos τ
    have hmN0 : 0 ≤ mN := ENNReal.toReal_nonneg
    have hmH0 : 0 ≤ mH := ENNReal.toReal_nonneg
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hc0 : 0 ≤ V * mN * mH / dd := by positivity
    rw [Real.sqrt_mul_self hc0]
    by_cases h0 : V * mN * mH = 0
    · rw [h0, zero_div, _root_.inv_zero]; simp
    · have hV : V ≠ 0 := by intro h; apply h0; rw [h]; ring
      have hmN : mN ≠ 0 := by intro h; apply h0; rw [h]; ring
      have hmH : mH ≠ 0 := by intro h; apply h0; rw [h]; ring
      have e : (V * mN * mH / dd)⁻¹ * V * ((∏ τ, L τ) / dd) * cv = 1 := by
        field_simp
        linear_combination hkey
      rw [e]
end GlobalTheory.LocalConst
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.normalisingConstantsProductHyp_proof : GlobalTheory.TypeAsm.ConstC := by
  first | exact @GlobalTheory.LocalConst.constC | exact GlobalTheory.LocalConst.constC | (intros; apply GlobalTheory.LocalConst.constC <;> assumption)
end
section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem factC_of (hP : PullC) (hTn : TensC) (hC : ConstC) : FactC := by
  intro D X Y u C hB hG hcov t hrel μ ν K hμν hK
  obtain ⟨μR, νl, hνl, hH, hQ, hμR, hmap⟩ := hP D X Y u C t μ ν hμν
  have hFA := Formalism.L2.SG.Pf.formAllC_holds D X Y u u t μR (Measure.pi νl) K
    (Formalism.L2.SG.Pf.RelChar.relCharC_holds D X Y u u t hrel) hH hQ hK.1 hK.2
  have hT := hTn D X u t.pt.1 νl hνl
  obtain ⟨hc, hconst⟩ := hC D X Y u C hB hG hcov
  have hloc : ∀ τ, Real.sqrt (hsNormSq ((locS hB u u τ).J (ν τ) (gamT C t τ))) =
      (cOf hB u τ)⁻¹ * Real.sqrt (hsNormSq (haveI := FiniteDimensional.complete ℂ (X.Vloc u (vOf X τ))
        Formalism.L2.SG.RealObj.Jv (νl (vOf X τ)) (X.Wloc u (vOf X τ)) (X.Wloc u (vOf X τ)) (t.pt.1 (vOf X τ)))) := by
    intro τ
    rw [← hmap τ]
    unfold gamT
    rw [Formalism.L2.SG.Pf.LocJEq.locJ_map_eq' C hB u u τ]
    refine (congrArg Real.sqrt (Formalism.L2.SG.Pf.LTL.hsNormSq_smul _ _)).trans ?_
    rw [(hc τ).2, mul_one, map_inv₀, Complex.normSq_ofReal, Real.sqrt_mul', Real.sqrt_inv,
      Real.sqrt_mul_self (hc τ).1.le]
    · rfl
    · exact Formalism.L2.SG.Pf.LTL.hsNormSq_nonneg _
  have hv : ‖(Y.tO u u).vec t‖ = wt t * ‖Formalism.L2.SG.PackageTie.hsEmb
      (ampN (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) t)‖ := by
    show ‖Formalism.L2.SG.TermOp.vec (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) t‖ = _
    unfold Formalism.L2.SG.TermOp.vec
    rw [← norm_smul_of_nonneg (show 0 ≤ wt t from Real.sqrt_nonneg _) (Formalism.L2.SG.PackageTie.hsEmb
      (ampN (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) t)), ← Complex.coe_smul]
    refine Eq.trans ?_ (PiLp.norm_toLp_single 2
      (fun _ : {Λ // Λ ∈ Y.what₂ u} × {Λ' // Λ' ∈ Y.what₂ u} => Formalism.L2.SG.PackageTie.HS (X.Vpi u) (X.Vpi u))
      ((⟨t.lam, t.mem⟩, ⟨t.lam', t.mem'⟩) : {Λ // Λ ∈ Y.what₂ u} × {Λ' // Λ' ∈ Y.what₂ u}) _)
    congr 2
    funext q
    simp only [Pi.single_apply]
  have hs0 : 0 ≤ scl (Y.FN u) (Y.FN u) (X := X) (u := u) (u' := u) * X.volK2 := by
    unfold scl HidaSetting.volK2
    positivity
  have hamp : ‖Formalism.L2.SG.PackageTie.hsEmb (ampN (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) t)‖ =
      (scl (Y.FN u) (Y.FN u) (X := X) (u := u) (u' := u) * X.volK2) * ((μR K).toReal *
        ‖Formalism.L2.SG.PackageTie.hsEmb (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
          OO (Measure.pi νl) Set.univ (X.Wu u) (X.Wu u) t.pt.1)‖) := by
    unfold ampN
    rw [map_smul, map_smul, norm_smul, norm_smul, Formalism.L2.SG.Pf.FibreCounting.norm_chiN, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs0, hFA, ← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hprod : ∏ τ, Real.sqrt (hsNormSq ((locS hB u u τ).J (ν τ) (gamT C t τ))) =
      (∏ τ, cOf hB u τ)⁻¹ * ∏ v, Real.sqrt (hsNormSq (haveI := FiniteDimensional.complete ℂ (X.Vloc u v)
        Formalism.L2.SG.RealObj.Jv (νl v) (X.Wloc u v) (X.Wloc u v) (t.pt.1 v))) := by
    rw [Finset.prod_congr rfl fun τ _ => hloc τ, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    congr 1
    exact Fintype.prod_equiv X.pl.symm _ _ (fun τ => rfl)
  have hPc : 0 < ∏ τ, cOf hB u τ := Finset.prod_pos fun τ _ => (hc τ).1
  rw [hv, hamp, ← hμR K hK.1, hprod]
  set N := ‖Formalism.L2.SG.PackageTie.hsEmb (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
          OO (Measure.pi νl) Set.univ (X.Wu u) (X.Wu u) t.pt.1)‖ with hN
  set Pv := ∏ v, Real.sqrt (hsNormSq (haveI := FiniteDimensional.complete ℂ (X.Vloc u v)
        Formalism.L2.SG.RealObj.Jv (νl v) (X.Wloc u v) (X.Wloc u v) (t.pt.1 v))) with hPv
  set Pc := ∏ τ, cOf hB u τ with hPcd
  set s := scl (Y.FN u) (Y.FN u) (X := X) (u := u) (u' := u) * X.volK2 with hsd
  set a := wt t with had
  set m := (μR K).toReal with hmd
  set cv := (covN C Y u).toReal with hcv
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hcv0 : 0 ≤ cv := ENNReal.toReal_nonneg
  have hPv0 : 0 ≤ Pv := Finset.prod_nonneg fun v _ => Real.sqrt_nonneg _
  have hNP : N ≤ Pv := hT
  have hSJ : 0 ≤ Pc⁻¹ * Pv := mul_nonneg (inv_nonneg.2 hPc.le) hPv0
  calc a * (s * (m * N)) * cv = (a * m * cv * s) * N := by ring
    _ ≤ (a * m * cv * s) * (Pc * (Pc⁻¹ * Pv)) := by
        rw [mul_inv_cancel_left₀ hPc.ne']
        exact mul_le_mul_of_nonneg_left hNP (by positivity)
    _ = (a * (m * (Pc⁻¹ * Pv))) * (s * Pc * cv) := by ring
    _ ≤ (a * (m * (Pc⁻¹ * Pv))) * 1 := mul_le_mul_of_nonneg_left hconst (by positivity)
    _ = a * (m * (Pc⁻¹ * Pv)) := mul_one _
end GlobalTheory.TypeAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : FactC := by
  exact factC_of GlobalTheory.T.localHaarMeasures_pullback_realGroup GlobalTheory.T.orbitalIntegralTensorBoundHyp_proof GlobalTheory.T.normalisingConstantsProductHyp_proof

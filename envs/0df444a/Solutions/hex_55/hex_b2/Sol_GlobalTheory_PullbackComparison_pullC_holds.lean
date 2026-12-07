-- Prove2me | solution 1 for GlobalTheory.PullbackComparison.pullC_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:54:30.755564+00:00
-- url     : https://prove2.me/submissions/8c03ea40-1e04-407e-8784-1b2b0e3f687a

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHaarMeasuresPullbackRealGroup
import Theorems.hex_47.hex_82.Thm_GlobalTheory_PullbackComparison_eM_emb
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_PullbackComparison_inv_muL
import Theorems.hex_11.hex_d3.Thm_GlobalTheory_PullbackComparison_map_muL
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_PullbackComparison_map_nuL
import Theorems.hex_20.hex_51.Thm_GlobalTheory_PullbackComparison_rset_iff
import Theorems.hex_97.hex_eb.Thm_GlobalTheory_PullbackComparison_sf_muL
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_PullbackComparison_sf_nuL
import Theorems.hex_98.hex_34.Thm_GlobalTheory_PullbackComparison_weil_loc
import Theorems.hex_b3.hex_f3.Thm_GlobalTheory_PullbackComparison_weil_pi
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
  Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : GlobalTheory.TypeAsm.PullC := by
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

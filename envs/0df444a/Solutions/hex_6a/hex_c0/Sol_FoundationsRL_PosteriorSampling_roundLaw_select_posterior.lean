-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.roundLaw_select_posterior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:29:05.579524+00:00
-- url     : https://prove2.me/submissions/afee0d7d-4955-46e1-b77e-848f1f798dec

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior
import Theorems.hex_b5.hex_78.Thm_FoundationsRL_PosteriorSampling_roundJoint_eq
import Theorems.hex_fa.hex_b6.Thm_FoundationsRL_PosteriorSampling_roundJoint_fst

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace PSB

lemma postJoint_eq {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    (jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ))))
      = histLaw μ π t ⊗ₘ posterior μ sel π t := by
  have hm : Measurable (fun p : BanditModel A × BanditHistory A t =>
      (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ)))) :=
    measurable_snd.prodMk ((sel.measurable.comp measurable_fst).prodMk
      (measurable_meanVec.comp measurable_fst))
  have hfst : ((jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1,
      (fun a => meanReward p.1 a : Fin A → ℝ))))).fst = histLaw μ π t := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; rfl
  set ρ := (jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1,
      (fun a => meanReward p.1 a : Fin A → ℝ)))) with hρ
  have hd : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
  rw [← hd]
  rw [hfst]; rfl

lemma roundJoint_disint {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    roundJoint μ sel π t = histLaw μ π t ⊗ₘ roundLaw μ sel π t := by
  have hd := Measure.disintegrate (roundJoint μ sel π t) (roundJoint μ sel π t).condKernel
  rw [roundJoint_fst] at hd
  exact hd.symm

/-- The key computation: the law of `(H, (π, W))` is `histLaw ⊗ₘ (K ×ₖ posterior)`. -/
lemma roundJoint_map_select {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    (roundJoint μ sel π t).map (Prod.map id (fun z : RoundOutcome A => (z.1, z.2.2))) =
      histLaw μ π t ⊗ₘ (π.select t ×ₖ posterior μ sel π t) := by
  set W : BanditModel A → Fin A × (Fin A → ℝ) :=
    fun M => (sel.toFun M, (fun a => meanReward M a : Fin A → ℝ)) with hW
  have hWm : Measurable W := sel.measurable.prodMk measurable_meanVec
  set ψ : BanditModel A × BanditHistory A t → BanditHistory A t × (Fin A × (Fin A → ℝ)) :=
    fun p => (p.2, W p.1) with hψ
  have hψm : Measurable ψ := measurable_snd.prodMk (hWm.comp measurable_fst)
  have hpj : (jointLaw μ π t).map ψ = histLaw μ π t ⊗ₘ posterior μ sel π t := postJoint_eq μ sel π t
  have hg : Measurable (fun z : RoundOutcome A => (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [roundJoint_eq, Measure.map_map (measurable_id.prodMap hg)]
  swap
  · exact (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).prodMk
        ((sel.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_meanVec.comp (measurable_fst.comp measurable_fst)))))
  ext s hs
  set φ : (BanditModel A × BanditHistory A t) × (Fin A × ℝ) →
      BanditHistory A t × (Fin A × (Fin A × (Fin A → ℝ))) := fun x => (x.1.2, (x.2.1, W x.1.1))
    with hφ
  have hφm : Measurable φ := (measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (hWm.comp (measurable_fst.comp measurable_fst)))
  have hcomp : (Prod.map id (fun z : RoundOutcome A => (z.1, z.2.2)) ∘ fun x :
      (BanditModel A × BanditHistory A t) × (Fin A × ℝ) =>
      (x.1.2, (x.2.1, x.2.2, sel.toFun x.1.1, (fun a => meanReward x.1.1 a : Fin A → ℝ)))) = φ := by
    funext x; rfl
  rw [hcomp, Measure.map_apply hφm hs, Measure.compProd_apply (hφm hs)]
  -- set of (x, a) with (x.1, (a, x.2)) ∈ s
  set s' : Set ((BanditHistory A t × (Fin A × (Fin A → ℝ))) × Fin A) :=
    {y | (y.1.1, (y.2, y.1.2)) ∈ s} with hs'
  have hs'm : MeasurableSet s' :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))) hs
  set F : BanditHistory A t × (Fin A × (Fin A → ℝ)) → ℝ≥0∞ :=
    fun x => (π.select t).comap Prod.fst measurable_fst x (Prod.mk x ⁻¹' s') with hF
  have hFm : Measurable F := Kernel.measurable_kernel_prodMk_left hs'm
  have hstep : ∀ p : BanditModel A × BanditHistory A t,
      stepKernel (π.select t) p (Prod.mk p ⁻¹' (φ ⁻¹' s)) = F (ψ p) := by
    intro p
    have : Prod.mk p ⁻¹' (φ ⁻¹' s) = Prod.fst ⁻¹' {a | (p.2, (a, W p.1)) ∈ s} := by
      ext y; rfl
    rw [this]
    change stepKernel (π.select t) p {q | q.1 ∈ {a | (p.2, (a, W p.1)) ∈ s}} = _
    rw [← Kernel.fst_apply' _ _ (MeasurableSet.of_discrete)]
    rw [stepKernel, Kernel.fst_compProd, Kernel.comap_apply]
    simp only [hF, Kernel.comap_apply, hψ]
    rfl
  simp_rw [hstep]
  rw [← lintegral_map hFm hψm, hpj, Measure.compProd_apply hs, Measure.lintegral_compProd hFm]
  congr 1
  funext h
  rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hs)]
  rfl

end PSB

open PSB in
theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t,
      (roundLaw μ sel π t h).map (fun z => (z.1, z.2.2)) = (π.select t h).prod (posterior μ sel π t h) := by
  have hg : Measurable (fun z : RoundOutcome A => (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h1 : histLaw μ π t ⊗ₘ (roundLaw μ sel π t).map (fun z : RoundOutcome A => (z.1, z.2.2)) =
      histLaw μ π t ⊗ₘ (π.select t ×ₖ posterior μ sel π t) := by
    rw [Measure.compProd_map hg, ← roundJoint_disint, roundJoint_map_select]
  filter_upwards [Kernel.ae_eq_of_compProd_eq h1] with h hh
  rw [← Kernel.map_apply _ hg, hh, Kernel.prod_apply]

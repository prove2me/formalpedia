-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.roundLaw_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:18.306055+00:00
-- url     : https://prove2.me/submissions/6a7ec58b-f141-4812-93f4-b56c105c4a7e

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior
import Theorems.hex_fa.hex_b6.Thm_FoundationsRL_PosteriorSampling_roundJoint_fst

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling.CChain

/-- Appending a round as a measurable equivalence. -/
def appendEquiv (A n : ℕ) : BanditHistory A n × (Fin A × ℝ) ≃ᵐ BanditHistory A (n + 1) where
  toFun x := appendRound x.1 x.2
  invFun h := (Fin.init h, h (Fin.last n))
  left_inv x := by
    rcases x with ⟨h, z⟩
    simp [appendRound, Fin.init_snoc, Fin.snoc_last]
  right_inv h := by
    simp [appendRound, Fin.snoc_init_self]
  measurable_toFun := measurable_appendRound
  measurable_invFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply _)
    exact measurable_pi_lambda _ (fun i => measurable_pi_apply _)

lemma compProd_comap_equiv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (e : α ≃ᵐ β) (ν : Measure α) [SFinite ν] (η : Kernel β γ)
    [IsSFiniteKernel η] :
    ν ⊗ₘ (η.comap e e.measurable) = ((ν.map e) ⊗ₘ η).map (Prod.map e.symm id) := by
  ext s hs
  have hm : Measurable (Prod.map e.symm (id : γ → γ)) := e.symm.measurable.prodMap measurable_id
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    lintegral_map _ e.measurable]
  · congr with a
    rw [Kernel.comap_apply]
    congr 1
    ext c
    simp
  · exact Kernel.measurable_kernel_prodMk_left (hm hs)

end FoundationsRL.PosteriorSampling.CChain

open FoundationsRL.PosteriorSampling FoundationsRL.PosteriorSampling.CChain

theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t,
      (roundLaw μ sel π t h).map (fun z => ((z.1, z.2.1), z.2.2)) =
        ((roundLaw μ sel π t h).map (fun z => (z.1, z.2.1))) ⊗ₘ
          ((posterior μ sel π (t + 1)).comap (fun y => appendRound h y)
            (measurable_appendRound.comp (measurable_const.prodMk measurable_id))) := by
  set ρ := roundJoint μ sel π t with hρdef
  set RL := roundLaw μ sel π t with hRL
  set Yf : RoundOutcome A → Fin A × ℝ := fun z => (z.1, z.2.1) with hYf
  set F : RoundOutcome A → (Fin A × ℝ) × (Fin A × (Fin A → ℝ)) :=
    fun z => ((z.1, z.2.1), z.2.2) with hF
  have hYm : Measurable Yf := by fun_prop
  have hFm : Measurable F := by fun_prop
  set e := appendEquiv A t
  set η : Kernel (BanditHistory A t × (Fin A × ℝ)) (Fin A × (Fin A → ℝ)) :=
    (posterior μ sel π (t + 1)).comap e e.measurable with hη
  have hρ : histLaw μ π t ⊗ₘ RL = ρ := by
    rw [← roundJoint_fst μ sel π t]; exact ρ.disintegrate ρ.condKernel
  -- the joint law of (H^{t+1}, W)
  set σ := (jointLaw μ π (t + 1)).map
    (fun p => (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ)))) with hσ
  have hWm : Measurable (fun p : BanditModel A × BanditHistory A (t + 1) =>
      (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ)))) :=
    measurable_snd.prodMk ((sel.measurable.comp measurable_fst).prodMk
      (measurable_meanVec.comp measurable_fst))
  have hGm : Measurable (fun p : BanditModel A × BanditHistory A (t + 1) =>
      (fun s : Fin t => p.2 s.castSucc,
        ((p.2 (Fin.last t)).1, (p.2 (Fin.last t)).2, sel.toFun p.1,
          (fun a => meanReward p.1 a : Fin A → ℝ)))) := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_lambda _ (fun i => (measurable_pi_apply _).comp measurable_snd)
    · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
      · exact measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)
      · exact (sel.measurable.comp measurable_fst).prodMk
          (measurable_meanVec.comp measurable_fst)
  have hσfst : σ.fst = histLaw μ π (t + 1) := by
    rw [hσ, Measure.fst, Measure.map_map measurable_fst hWm]; rfl
  have hσd : histLaw μ π (t + 1) ⊗ₘ posterior μ sel π (t + 1) = σ := by
    rw [← hσfst]; exact σ.disintegrate σ.condKernel
  -- ν1 = law of (H^t, Y)
  have hν1 : histLaw μ π t ⊗ₘ RL.map Yf = ρ.map (Prod.map id Yf) := by
    rw [Measure.compProd_map hYm, hρ]
  have hν1e : (ρ.map (Prod.map id Yf)).map e = histLaw μ π (t + 1) := by
    rw [Measure.map_map e.measurable (measurable_id.prodMap hYm), hρdef, roundJoint,
      Measure.map_map ((e.measurable.comp (measurable_id.prodMap hYm))) hGm, histLaw]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_apply, id_eq, e, appendEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hYf]
    simp [appendRound]
    exact Fin.snoc_init_self p.2
  have hkey : histLaw μ π t ⊗ₘ (RL.map F) = histLaw μ π t ⊗ₘ (RL.map Yf ⊗ₖ η) := by
    rw [← Measure.compProd_assoc', hν1, compProd_comap_equiv, hν1e, hσd, Measure.compProd_map hFm,
      hρ, hρdef, roundJoint, hσ,
      Measure.map_map (measurable_id.prodMap hFm) hGm,
      Measure.map_map (e.symm.measurable.prodMap measurable_id) hWm,
      Measure.map_map (by fun_prop) ((e.symm.measurable.prodMap measurable_id).comp hWm)]
    congr 1
  have hae := Kernel.ae_eq_of_compProd_eq hkey
  filter_upwards [hae] with h hh
  rw [Kernel.map_apply _ hFm] at hh
  rw [hh, Kernel.compProd_apply_eq_compProd_sectR, Kernel.map_apply _ hYm]
  rfl

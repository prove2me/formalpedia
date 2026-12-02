-- Prove2me | solution 1 for DynPrincipalAgent.HJB.quit_drop_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:35:28.713158+00:00
-- url     : https://prove2.me/submissions/b29686c7-32bc-4e50-935f-336a6bdbb31c

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Q61f

variable {Ω : Type}

/-- A hitting time of `(-∞, 0]` before the horizon is attained, for paths continuous on `[a, T]`. -/
lemma hit_le_zero {F : ℝ≥0 → Ω → ℝ} {a T : ℝ≥0} {ω : Ω}
    (hlt : hittingBtwn F (Iic 0) a T ω < T) (hc : ContinuousOn (fun s => F s ω) (Icc a T)) :
    F (hittingBtwn F (Iic 0) a T ω) ω ≤ 0 := by
  classical
  obtain ⟨j, hj, hjF⟩ := (hittingBtwn_lt_iff (u := F) (s := Iic (0:ℝ)) (n := a) (ω := ω) T le_rfl).1 hlt
  have hex : ∃ j ∈ Icc a T, F j ω ∈ Iic (0:ℝ) := ⟨j, Ico_subset_Icc_self hj, hjF⟩
  have hcl : IsClosed (Icc a T ∩ (fun s => F s ω) ⁻¹' Iic (0:ℝ)) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem := hcl.csInf_mem ⟨j, Ico_subset_Icc_self hj, hjF⟩ (OrderBot.bddBelow _)
  simp only [hittingBtwn, if_pos hex]
  exact hmem.2

end Q61f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61g

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The primitive `s ↦ ∫_{[a,s]} d` is continuous on `[a, b]` for `d` integrable on `[a, b]`. -/
lemma primitive_contOn {d : ℝ → ℝ} {a b : ℝ≥0} (hd : IntegrableOn d (Icc (a : ℝ) b)) :
    ContinuousOn (fun s : ℝ≥0 => ∫ r in Icc (a : ℝ) s, d r) (Icc a b) := by
  set G : ℝ → ℝ := (Icc (a : ℝ) b).indicator d with hG
  have hGi : Integrable G := hd.integrable_indicator measurableSet_Icc
  have hΦ : Continuous (fun x : ℝ => ∫ r in (a : ℝ)..x, G r) :=
    intervalIntegral.continuous_primitive (fun _ _ => hGi.intervalIntegrable) _
  refine (hΦ.comp NNReal.continuous_coe).continuousOn.congr fun s hs => ?_
  have has : (a : ℝ) ≤ s := by exact_mod_cast hs.1
  have hsb : (s : ℝ) ≤ b := by exact_mod_cast hs.2
  simp only [Function.comp]
  rw [intervalIntegral.integral_of_le has, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  exact (indicator_of_mem (show r ∈ Icc (a : ℝ) b from ⟨hr.1.le, hr.2.trans hsb⟩) d).symm

variable {Θ : Type} (M : Model Θ)

lemma Lund_contOn [MeasurableSpace Θ] (hM : M.Standing) (θ : Θ) :
    ContinuousOn (fun s : ℝ≥0 => M.Lund θ s) (Icc 0 M.T) := by
  have hL : LipschitzOnWith M.Λ₁.toNNReal (M.Lund θ) (Icc (0:ℝ) M.T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM.a31.Λ₁_pos.le]
    exact hM.a31.Lund_lip θ x hx y hy
  refine hL.continuousOn.comp NNReal.continuous_coe.continuousOn fun s hs => ?_
  exact ⟨by positivity, by exact_mod_cast hs.2⟩

/-- The drop of the forward utility between a rehiring time `σ` (started at `R^θ_σ`) and the next
quitting time `ρ < T`: `∫_σ^ρ Z dB − ∫_σ^ρ drift ≤ −1/Λ₀ + Λ₁ (ρ − σ)`. -/
lemma drop_path [MeasurableSpace Θ] (hM : M.Standing) (θ : Θ) (σ : ℝ≥0) (x : ℝ)
    (hx : x = M.R θ σ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hlt : hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω < M.T)
    (hJc : ContinuousOn (fun s => J s ω) (Icc σ M.T))
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (σ : ℝ) M.T)) :
    J (hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω) ω -
        J σ ω - ∫ r in Icc (σ : ℝ)
          ((hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω
            : ℝ≥0) : ℝ),
          M.drift θ η Z ω r ≤
      -(1 / M.Λ₀) + M.Λ₁ * (((hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' -
        M.Lund θ s) (Iic 0) σ M.T ω : ℝ≥0) : ℝ) - σ) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s)
      (Iic 0) σ M.T ω := ⟨_, rfl⟩
  rw [← hρ] at hlt ⊢
  have hσT : σ ≤ M.T := by
    by_contra h
    have := hittingBtwn_of_lt (u := fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s)
      (s := Iic (0:ℝ)) (ω := ω) (not_le.1 h)
    rw [← hρ] at this
    exact (lt_irrefl _ (this ▸ hlt))
  have hσρ : σ ≤ ρ := hρ ▸ le_hittingBtwn hσT ω
  have hcont : ContinuousOn (fun s => M.fwd θ σ x η Z J s ω - M.Lund θ s) (Icc σ M.T) := by
    unfold Model.fwd
    refine ((continuousOn_const.sub (primitive_contOn hd)).add (hJc.sub continuousOn_const)).sub
      ((Lund_contOn M hM θ).mono fun s hs => ⟨bot_le, hs.2⟩)
  have hle := Q61f.hit_le_zero (F := fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s)
    (hρ ▸ hlt) hcont
  rw [← hρ] at hle
  simp only [Model.fwd] at hle
  have hσ0 : (σ : ℝ) ∈ Icc (0:ℝ) M.T := ⟨by positivity, by exact_mod_cast hσT⟩
  have hρ0 : (ρ : ℝ) ∈ Icc (0:ℝ) M.T := ⟨by positivity, by exact_mod_cast hlt.le⟩
  have hlip := hM.a31.Lund_lip θ ρ hρ0 σ hσ0
  have hc := hM.a31.c_ge θ σ hσ0
  have hab : |(ρ : ℝ) - σ| = (ρ : ℝ) - σ := abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hσρ))
  rw [hab] at hlip
  have hL : M.Lund θ σ = M.R θ σ - M.c θ σ := rfl
  have h1 := (abs_le.1 hlip).2
  linarith

end Q61g
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.Standing) (θ : Θ) (σ : ℝ≥0) (x : ℝ)
    (hx : x = M.R θ σ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hlt : hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω < M.T)
    (hJc : ContinuousOn (fun s => J s ω) (Icc σ M.T))
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (σ : ℝ) M.T)) :
    J (hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω) ω -
        J σ ω - ∫ r in Icc (σ : ℝ)
          ((hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω
            : ℝ≥0) : ℝ),
          M.drift θ η Z ω r ≤
      -(1 / M.Λ₀) + M.Λ₁ * (((hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' -
        M.Lund θ s) (Iic 0) σ M.T ω : ℝ≥0) : ℝ) - σ) :=
  DynPrincipalAgent.HJB.Q61g.drop_path M hM θ σ x hx η Z J ω hlt hJc hd

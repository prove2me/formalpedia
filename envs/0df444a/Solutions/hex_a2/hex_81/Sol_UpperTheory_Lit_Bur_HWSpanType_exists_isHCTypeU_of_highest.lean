-- Prove2me | solution 1 for UpperTheory.Lit.Bur.HWSpanType.exists_isHCTypeU_of_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:52:54.495172+00:00
-- url     : https://prove2.me/submissions/d99fe7fa-8b57-466c-89d5-c8d4a702fac6

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_d6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsWtOnIffOfTorus
import Definitions.hex_0c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SetIntegralDifferentiability
import Definitions.hex_48.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HWSpan
import Theorems.hex_76.hex_40.Thm_UpperTheory_Lit_Bur_HWSpanType_Derived_Jm_allPos
import Theorems.hex_b1.hex_0e.Thm_UpperTheory_Lit_Bur_HWSpanType_Derived_exists_derived_action
import Theorems.hex_cf.hex_2d.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_Jm_allPos
import Theorems.hex_61.hex_95.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_isWeight_of_isWtOn
import Theorems.hex_61.hex_e4.Thm_UpperTheory_Lit_Bur_HWSpanType_exists_type_of_highest
import Theorems.hex_65.hex_09.Thm_UpperTheory_Lit_Bur_HWSpanType_root_kills
import Theorems.hex_e1.hex_21.Thm_GlobalTheory_KTypeCompare_lowK_allPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.HWSpanType
open PI.UpqRep UpperTheory.Lit.Bur.HWSpanType.Wt
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin k) (Fin k) ℂ → (W →L[ℂ] W)}
namespace UpperTheory.Lit.Bur.HWSpanType
theorem _root_.solution : ∀ (k : ℕ) (ν : Fin k → ℤ) (u : Fin k → ℝ) (I : Type) [Fintype I] [DecidableEq I] (ρ : Matrix (Fin k) (Fin k) ℂ → Matrix I I ℂ) (v0 : I → ℂ), (∀ a, u a = ν a + (((k : ℝ) - 1) / 2 - (a : ℕ))) → ρ 1 = 1 → (∀ A B, ρ (A * B) = ρ A * ρ B) → (∀ A, ρ Aᴴ = (ρ A)ᴴ) → (∀ A : Fin k → Fin k → ℂ, (Matrix.of A).det ≠ 0 → ∀ i j, DifferentiableAt ℂ (fun B : Fin k → Fin k → ℂ => ρ (Matrix.of B) i j) A) → v0 ≠ 0 → (∀ b : Matrix (Fin k) (Fin k) ℂ, b.BlockTriangular id → b.det ≠ 0 → ρ b *ᵥ v0 = (∏ a, b a a ^ ν a) • v0) → ∃ (Wp : Type) (_ : NormedAddCommGroup Wp) (_ : InnerProductSpace ℂ Wp) (_ : CompleteSpace Wp) (_ : FiniteDimensional ℂ Wp) (π₀ : Matrix (Fin k) (Fin k) ℂ → (Wp →L[ℂ] Wp)), PI.UpqRep.IsHCTypeU k u π₀ := by
  intro k ν u I _ _ ρ v0 hu h1 hmul hadj hdiff hv0 hB
  set π : Matrix (Fin k) (Fin k) ℂ → (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
    fun g => Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (ρ g) with hπdef
  have hU : ∀ g ∈ UJset (allPos k), gᴴ * g = 1 := fun g hg => by
    have h : gᴴ * Jm (allPos k) * g = Jm (allPos k) := hg
    rwa [Jm_allPos, Matrix.mul_one] at h
  have horb : ∀ (v : EuclideanSpace ℂ I) (A : Fin k → Fin k → ℂ), (Matrix.of A).det ≠ 0 →
      DifferentiableAt ℂ (fun B : Fin k → Fin k → ℂ => π (Matrix.of B) v) A := by
    intro v A hA
    rw [differentiableAt_euclidean]
    intro i
    simp only [hπdef, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun j _ => (hdiff A hA i j).mul_const _
  have hπ : IsURepOn (UJset (allPos k)) π := by
    refine ⟨⟨by simp [hπdef, h1], fun a _ b _ => ?_⟩, fun g hg => ?_, fun v g hg => ?_⟩
    · simp only [hπdef, hmul, map_mul]
      rfl
    · refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 ?_
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, hπdef]
      simp only
      rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, ← hadj, ← hmul, hU g hg, h1, map_one]
    · have hdet : (Matrix.of (Matrix.of.symm g)).det ≠ 0 := by
        intro h0
        have := congrArg Matrix.det (hU g hg)
        rw [Matrix.det_mul, show g.det = 0 from h0] at this
        simp at this
      exact (horb v _ hdet).continuousAt.continuousWithinAt
  obtain ⟨E, hgl, hun, hE⟩ := Derived.exists_derived_action k _ π hπ
  set x : EuclideanSpace ℂ I := WithLp.toLp 2 v0 with hx
  have hx0 : x ≠ 0 := fun h => hv0 (by simpa [hx] using h)
  have hBx : ∀ b : Matrix (Fin k) (Fin k) ℂ, b.BlockTriangular id → (∀ a, b a a ≠ 0) →
      π b x = (∏ a, b a a ^ ν a) • x := by
    intro b hb hb0
    have := hB b hb (by rw [Matrix.det_of_upperTriangular hb]; exact Finset.prod_ne_zero_iff.2 fun a _ => hb0 a)
    simp only [hπdef, hx, Matrix.toEuclideanCLM_toLp, this, WithLp.toLp_smul]
  have hlow : lowK (allPos k) u = fun a => (ν a : ℝ) := by
    rw [GlobalTheory.KTypeCompare.lowK_allPos]
    funext a
    simp [GlobalTheory.IndefiniteRowSideFullHecke.HarishChandraRootData.rhoU, hu a]
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, _,
    exists_type_of_highest hπ E hgl hun hE u x hx0 ⟨?_, fun a b hab _ => ?_⟩⟩
  · rw [hlow]
    refine isWeight_of_isWtOn E hE _ x fun θ _ => ?_
    rw [hBx _ (Matrix.blockTriangular_diagonal _) (fun a => by simp)]
    congr 1
    simp only [Matrix.diagonal_apply_eq, ← Complex.exp_int_mul, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  · refine root_kills E hE x (horb x _ (by simp)) a b fun t => ?_
    have hdiag : ∀ c, (1 + (t : ℂ) • Matrix.single a b (1 : ℂ) : Matrix (Fin k) (Fin k) ℂ) c c = 1 := by
      intro c
      have : ¬ (a = c ∧ b = c) := fun h => hab.ne (h.1.trans h.2.symm)
      simp [Matrix.single, this]
    rw [hBx _ ?_ (fun c => by rw [hdiag]; exact one_ne_zero)]
    · rw [Finset.prod_eq_one (fun c _ => by rw [hdiag, _root_.one_zpow]), one_smul]
    · intro i j hij
      have hij' : j < i := hij
      have : ¬ (a = i ∧ b = j) := fun h => absurd hab (by rw [h.1, h.2]; exact hij'.le.not_gt)
      simp [Matrix.single, this, Matrix.one_apply_ne hij'.ne']
end UpperTheory.Lit.Bur.HWSpanType

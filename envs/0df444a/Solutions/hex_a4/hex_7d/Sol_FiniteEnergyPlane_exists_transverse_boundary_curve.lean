-- Prove2me | solution 1 for FiniteEnergyPlane.exists_transverse_boundary_curve
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:48:25.502324+00:00
-- url     : https://prove2.me/submissions/3c84d867-4299-4b71-b8ca-5ad414d57bc8

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_54.hex_e8.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_nonconstant
import Theorems.hex_cf.hex_7c.Thm_FiniteEnergyPlane_contDiffOn_of_apply_eq_of_injective_fderiv



/-! Child B of P fb9b3dbb: the boundary curve of a disk with boundary on `e(K)`. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem gbpb_ccwLoop_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  have : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((this.mul contDiff_const).cexp)

theorem gbpb_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop]
  rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

theorem gbpb_ccwLoop_add_one (t : ℝ) : ccwLoop 1 (t + 1) = ccwLoop 1 t := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem exists_transverse_boundary_curve_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (u : ℂ → V 1)
    (hsm : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hne0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K)
    (hnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂) :
    ∃ C : ℝ → ℂ, ContDiff ℝ 1 C ∧ Function.Periodic C 1 ∧ (∀ s, C s ∈ K) ∧
      (∀ s, u (ccwLoop 1 s) = e (C s)) ∧
      (∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) ∧
      ∀ c : ℝ → ℂ, (∀ s, c s ∈ K ∧ u (ccwLoop 1 s) = e (c s)) → c = C := by
  classical
  obtain ⟨hesm, hρ, hmaps, hinj, hfinj⟩ := he
  have hsph : ∀ s : ℝ, ccwLoop 1 s ∈ sphere (0 : ℂ) 1 := fun s =>
    mem_sphere_zero_iff_norm.2 (gbpb_norm_ccwLoop s)
  -- the boundary loop
  set w : ℝ → V 1 := fun s => u (ccwLoop 1 s) with hwdef
  have hwsm : ContDiff ℝ ∞ w :=
    hsm.comp_contDiff gbpb_ccwLoop_contDiff fun s => sphere_subset_closedBall (hsph s)
  have hwK : ∀ s, w s ∈ e '' K := fun s => hb _ (hsph s)
  set C : ℝ → ℂ := fun s => Function.invFunOn e K (w s) with hC
  have hCK : ∀ s, C s ∈ K := fun s => Function.invFunOn_mem (hwK s)
  have hCe : ∀ s, e (C s) = w s := fun s => Function.invFunOn_eq (hwK s)
  have hinjK : Set.InjOn e K := hinj.mono hKρ
  have huniq : ∀ c : ℝ → ℂ, (∀ s, c s ∈ K ∧ u (ccwLoop 1 s) = e (c s)) → c = C := by
    intro c hc
    funext s
    exact hinjK (hc s).1 (hCK s) (by rw [hCe s, ← (hc s).2])
  -- continuity of `C`
  have hCc : Continuous C := by
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
    set eK : K → V 1 := fun x => e x with heK
    have heKc : Continuous eK := hesm.continuous.comp continuous_subtype_val
    have heKi : Function.Injective eK := fun x y h => Subtype.ext (hinjK x.2 y.2 h)
    have hemb := heKc.isClosedEmbedding heKi
    set Ck : ℝ → K := fun s => ⟨C s, hCK s⟩ with hCk
    have : Continuous Ck := by
      rw [hemb.isInducing.continuous_iff]
      have : eK ∘ Ck = w := funext fun s => hCe s
      rw [this]; exact hwsm.continuous
    exact continuous_subtype_val.comp this
  have hCρ : ∀ s, C s ∈ ball (0 : ℂ) ρ := fun s => hKρ (hCK s)
  -- smoothness of `C`
  have hC1 : ContDiff ℝ 1 C := by
    have := contDiffOn_of_apply_eq_of_injective_fderiv (E := V 1) (l := 1) le_rfl isOpen_univ
      (F := fun p : ℝ × ℂ => e p.2) (g := w) (ρ := C)
      ((hesm.of_le (by exact_mod_cast le_top)).comp contDiff_snd).contDiffOn
      (hwsm.of_le (by exact_mod_cast le_top)).contDiffOn hCc.continuousOn
      (fun t _ => hCe t) (fun t _ => hfinj _ (hCρ t))
    exact contDiffOn_univ.1 this
  have hderiv : ∀ t, deriv w t = fderiv ℝ e (C t) (deriv C t) := by
    intro t
    have hweq : w = fun t => e (C t) := funext fun t => (hCe t).symm
    rw [hweq]
    have h1 : HasDerivAt C (deriv C t) t :=
      ((hC1.differentiable one_ne_zero) t).hasDerivAt
    have h2 : HasFDerivAt e (fderiv ℝ e (C t)) (C t) :=
      ((hesm.differentiable (by simp)) (C t)).hasFDerivAt
    exact (h2.comp_hasDerivAt t h1).deriv
  -- periodicity
  have hper : Function.Periodic C 1 := by
    intro s
    refine hinjK (hCK _) (hCK _) ?_
    rw [hCe, hCe]
    simp only [hwdef, gbpb_ccwLoop_add_one]
  -- transversality
  have hSu : ∀ z ∈ sphere (0 : ℂ) 1, H (u z) = 1 := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hb z hz
    rw [← hyz]
    exact hmaps (hKρ hy)
  have hpos := (aCoord_neg_and_boundary_pos_of_nonconstant H hH J hJ u hsm hne0 hhol hSu hnc).2
  refine ⟨C, hC1, hper, hCK, fun s => (hCe s).symm, fun s => ?_, huniq⟩
  have h := hpos s
  rw [show (fun s => u (ccwLoop 1 s)) = w from rfl, hderiv s] at h
  rw [hCe s]
  exact h

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (u : ℂ → V 1)
    (hsm : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hne0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K)
    (hnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂) :
    ∃ C : ℝ → ℂ, ContDiff ℝ 1 C ∧ Function.Periodic C 1 ∧ (∀ s, C s ∈ K) ∧
      (∀ s, u (ccwLoop 1 s) = e (C s)) ∧
      (∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) ∧
      ∀ c : ℝ → ℂ, (∀ s, c s ∈ K ∧ u (ccwLoop 1 s) = e (c s)) → c = C :=
  exists_transverse_boundary_curve_aux H hH J hJ e ρ he K hK hKρ u hsm hne0 hhol hb hnc

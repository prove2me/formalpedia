-- Prove2me | solution 1 for NonconvexSplitting.ADMMKL.theorem3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:44.914381+00:00
-- url     : https://prove2.me/submissions/bf540fa2-4605-437f-b9c3-4ed47d8d8f7c

import Mathlib
import Definitions.hex_e4.hex_d9.Def_NonconvexSplitting_Shared_StandingAssumptions
import Definitions.hex_12.hex_b1.Def_NonconvexSplitting_Shared_Assumption1
import Definitions.hex_c0.hex_4d.Def_NonconvexSplitting_Shared_IsProxADMMSeq
import Definitions.hex_09.hex_98.Def_NonconvexSplitting_Shared_LimitingSubdiff
import Definitions.hex_97.hex_af.Def_NonconvexSplitting_Shared_IsStationary
import Definitions.hex_26.hex_64.Def_NonconvexSplitting_ADMMKL_Semialgebraic
import Definitions.hex_04.hex_dc.Def_NonconvexSplitting_ADMMKL_AugLagProd
import Definitions.hex_5e.hex_ae.Def_NonconvexSplitting_ADMMKL_KLProperty
import Theorems.hex_f9.hex_6a.Thm_NonconvexSplitting_ADMMKL_remark4_kl_convergence
import Theorems.hex_a5.hex_c7.Thm_NonconvexSplitting_ADMMKL_augLag_semialgebraic
import Theorems.hex_4a.hex_d9.Thm_NonconvexSplitting_ADMMKL_semialgebraic_isKL

open NonconvexSplitting.Shared NonconvexSplitting.ADMMKL
open Filter Topology
open scoped InnerProductSpace

namespace GCMain

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem regSub_comp (e : E ≃ₗᵢ[ℝ] F) (f : F → EReal) {y u : F}
    (h : IsRegularSubgrad f y u) : IsRegularSubgrad (f ∘ e) (e.symm y) (e.symm u) := by
  refine ⟨by simpa using h.1, fun ε hε => ?_⟩
  have h2 := h.2 ε hε
  have hc : Tendsto e (𝓝 (e.symm y)) (𝓝 y) := by
    simpa using e.continuous.tendsto (e.symm y)
  filter_upwards [hc.eventually h2] with z hz
  have h1 : ⟪e.symm u, z - e.symm y⟫_ℝ = ⟪u, e z - y⟫_ℝ := by
    rw [← e.inner_map_map]; simp
  have h3 : ‖z - e.symm y‖ = ‖e z - y‖ := by
    rw [← e.norm_map]; simp
  simpa [Function.comp, h1, h3] using hz

theorem limSub_comp (e : E ≃ₗᵢ[ℝ] F) (f : F → EReal) {y u : F}
    (h : u ∈ LimitingSubdiff f y) : e.symm u ∈ LimitingSubdiff (f ∘ e) (e.symm y) := by
  obtain ⟨hy, xs, vs, hxs, hfx, hvs, hreg⟩ := h
  refine ⟨by simpa using hy, fun t => e.symm (xs t), fun t => e.symm (vs t),
    (e.symm.continuous.tendsto y).comp hxs, ?_, (e.symm.continuous.tendsto u).comp hvs,
    fun t => regSub_comp e f (hreg t)⟩
  simpa [Function.comp] using hfx

theorem isKL_of_comp (e : E ≃ₗᵢ[ℝ] F) (f : F → EReal) (h : IsKLFunction (f ∘ e)) :
    IsKLFunction f := by
  obtain ⟨⟨hbot, y0, hy0⟩, hlsc, hKL⟩ := h
  refine ⟨⟨fun y => by simpa using hbot (e.symm y), e y0, hy0⟩, ?_, ?_⟩
  · have : f = (f ∘ e) ∘ e.symm := by funext y; simp
    rw [this]; exact hlsc.comp e.symm.continuous
  · intro xhat ⟨u, hu⟩
    obtain ⟨η, hη, V, hV, φ, hφ, hineq⟩ := hKL (e.symm xhat) ⟨_, limSub_comp e f hu⟩
    refine ⟨η, hη, e.symm ⁻¹' V, ?_, φ, hφ, ?_⟩
    · exact e.symm.continuous.continuousAt.preimage_mem_nhds hV
    · intro x hx h1 h2 v hv
      have := hineq (e.symm x) hx (by simpa using h1) (by simpa using h2) (e.symm v)
        (limSub_comp e f hv)
      simpa using this

/-! The coordinate isometry `ℝ^{n+m+m} ≃ XYZ n m`. -/

variable {n m : ℕ}

theorem xyz_add (v w : EuclideanSpace ℝ (Fin (n + m + m))) :
    xyzOfCoords (v + w) = xyzOfCoords v + xyzOfCoords w := by
  simp only [xyzOfCoords, pack]
  rfl

theorem xyz_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + m + m))) :
    xyzOfCoords (c • v) = c • xyzOfCoords v := by
  simp only [xyzOfCoords, pack]
  rfl

theorem xyz_inner (v w : EuclideanSpace ℝ (Fin (n + m + m))) :
    ⟪xyzOfCoords v, xyzOfCoords w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp only [xyzOfCoords, pack, WithLp.prod_inner_apply, PiLp.inner_apply]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  try simp only [RCLike.inner_apply, conj_trivial]
  try ring

/-- inverse coordinates -/
def coordsOf (w : XYZ n m) : EuclideanSpace ℝ (Fin (n + m + m)) :=
  WithLp.toLp 2 (fun k : Fin (n + m + m) =>
    Fin.addCases (fun k' : Fin (n + m) =>
      Fin.addCases (fun i : Fin n => (WithLp.ofLp w).1 i)
        (fun j : Fin m => (WithLp.ofLp (WithLp.ofLp w).2).1 j) k')
      (fun j : Fin m => (WithLp.ofLp (WithLp.ofLp w).2).2 j) k)

theorem xyz_coordsOf (w : XYZ n m) : xyzOfCoords (coordsOf w) = w := by
  simp only [xyzOfCoords, pack, coordsOf, Fin.addCases_left, Fin.addCases_right]
  try rfl

noncomputable def xyzE : EuclideanSpace ℝ (Fin (n + m + m)) ≃ₗᵢ[ℝ] XYZ n m :=
  LinearIsometryEquiv.ofSurjective
    { toFun := xyzOfCoords
      map_add' := xyz_add
      map_smul' := xyz_smul
      norm_map' := fun v => by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), norm_eq_sqrt_re_inner (𝕜 := ℝ)]
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [xyz_inner] }
    (fun w => ⟨coordsOf w, xyz_coordsOf w⟩)

theorem xyzE_apply (v : EuclideanSpace ℝ (Fin (n + m + m))) : xyzE v = xyzOfCoords v := rfl

end GCMain

open GCMain

theorem solution {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin m) → EReal)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (hstd : StandingAssumptions h P (fun _ => 0) β)
    (σ δ γ : ℝ) (Q1 Q2 T2 Q3 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : Assumption1 h (fun _ => 0) M β σ Q1 Q2 0 T2 δ Q3 γ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y z : ℕ → EuclideanSpace ℝ (Fin m))
    (hseq : IsProxADMMSeq h P (fun _ => 0) M β x y z)
    (hh : IsSemialgebraicFn (fun u : EuclideanSpace ℝ (Fin n) => ((h u : ℝ) : EReal)))
    (hP : IsSemialgebraicFn P)
    (xs : EuclideanSpace ℝ (Fin n)) (ys zs : EuclideanSpace ℝ (Fin m))
    (hclu : ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => (x (s i), y (s i), z (s i))) atTop (𝓝 (xs, ys, zs))) :
    Tendsto x atTop (𝓝 xs) ∧ Tendsto y atTop (𝓝 ys) ∧ Tendsto z atTop (𝓝 zs) ∧
      IsStationary h P M xs ∧ Summable (fun t => ‖x (t + 1) - x t‖) := by
  -- the augmented Lagrangian written as `P y + (real continuous part)`
  have hform : ∀ w : XYZ n m, augLagX h P M β w =
      P (WithLp.ofLp (WithLp.ofLp w).2).1 +
        (((h (WithLp.ofLp w).1 +
          (-⟪(WithLp.ofLp (WithLp.ofLp w).2).2,
              M (WithLp.ofLp w).1 - (WithLp.ofLp (WithLp.ofLp w).2).1⟫_ℝ +
            β / 2 * ‖M (WithLp.ofLp w).1 - (WithLp.ofLp (WithLp.ofLp w).2).1‖ ^ 2)) : ℝ) :
          EReal) := by
    intro w
    simp only [augLagX, augLag, EReal.coe_add]
    ac_rfl
  have hPbot := hstd.P_proper.1
  obtain ⟨y0, hy0⟩ := hstd.P_proper.2
  have hcont_h : Continuous h := hstd.h_contDiff.continuous
  have hlscL : LowerSemicontinuous (augLagX h P M β) := by
    have : augLagX h P M β = fun w : XYZ n m => P (WithLp.ofLp (WithLp.ofLp w).2).1 +
        (((h (WithLp.ofLp w).1 +
          (-⟪(WithLp.ofLp (WithLp.ofLp w).2).2,
              M (WithLp.ofLp w).1 - (WithLp.ofLp (WithLp.ofLp w).2).1⟫_ℝ +
            β / 2 * ‖M (WithLp.ofLp w).1 - (WithLp.ofLp (WithLp.ofLp w).2).1‖ ^ 2)) : ℝ) :
          EReal) := funext hform
    rw [this]
    refine LowerSemicontinuous.add' ?_ ?_ ?_
    · exact hstd.P_closed.comp (by fun_prop)
    · refine Continuous.lowerSemicontinuous ?_
      exact continuous_coe_real_ereal.comp (by fun_prop)
    · intro w
      exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hprop : IsProperFn (fun v : EuclideanSpace ℝ (Fin (n + m + m)) =>
      augLagX h P M β (xyzOfCoords v)) := by
    refine ⟨fun v => ?_, coordsOf (pack 0 y0 0), ?_⟩
    · show augLagX h P M β (xyzOfCoords v) ≠ ⊥
      rw [hform]
      exact EReal.add_ne_bot_iff.2 ⟨hPbot _, EReal.coe_ne_bot _⟩
    · show augLagX h P M β (xyzOfCoords (coordsOf (pack 0 y0 0))) ≠ ⊤
      rw [xyz_coordsOf, hform]
      simp only [pack]
      exact EReal.add_ne_top_iff_ne_top₂ (hPbot _) (EReal.coe_ne_bot _) |>.2 ⟨hy0, EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous (fun v : EuclideanSpace ℝ (Fin (n + m + m)) =>
      augLagX h P M β (xyzOfCoords v)) :=
    hlscL.comp (xyzE (n := n) (m := m)).continuous
  have hsa := NonconvexSplitting.ADMMKL.augLag_semialgebraic h P M β hh hP
  have hKL0 := (NonconvexSplitting.ADMMKL.semialgebraic_isKL _ hprop hlsc hsa).1
  have hKL : IsKLFunction (augLagX h P M β) :=
    isKL_of_comp (xyzE (n := n) (m := m)) (augLagX h P M β) hKL0
  exact NonconvexSplitting.ADMMKL.remark4_kl_convergence h P M β hstd σ δ γ Q1 Q2 T2 Q3 hA x y z
    hseq hKL xs ys zs hclu

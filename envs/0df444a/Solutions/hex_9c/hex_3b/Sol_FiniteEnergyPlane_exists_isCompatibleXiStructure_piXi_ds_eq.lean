-- Prove2me | solution 1 for FiniteEnergyPlane.exists_isCompatibleXiStructure_piXi_ds_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:41:28.486183+00:00
-- url     : https://prove2.me/submissions/c8bb5008-fe27-4081-8533-5537d94b172b

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.hex_01.hex_62.Thm_FiniteEnergyPlane_isInXi_piXi_and_omega0_piXi
import Theorems.hex_a9.hex_49.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.hex_e9.hex_3d.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.hex_53.hex_0a.Thm_FiniteEnergyPlane_bijective_smul_add_smul_hamVF
import Theorems.hex_d0.hex_a2.Thm_FiniteEnergyPlane_exists_isCompatibleXiStructure_xiCoordC_eq
import Theorems.hex_d2.hex_2b.Thm_FiniteEnergyPlane_exists_contDiff_mem_convex_eq_comp_of_injOn
import Mathlib.Analysis.Complex.Convex



/-! Linear algebra of Hryniewicz's global frame `Z₁, Z₂` of `ξ` (copied from the
`exists_prime_periodicOrbit_cover` solution, renamed `r26_*`). -/

namespace HryniewiczCriterion

open scoped ContDiff

lemma r26_clm_apply_eq_sum (L : R4 →L[ℝ] ℝ) (v : R4) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) +
      v 2 * L (Pi.single 2 1) + v 3 * L (Pi.single 3 1) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_smul, Fin.sum_univ_four, smul_eq_mul]

lemma r26_omega0_X_right (H : R4 → ℝ) (y p : R4) :
    omega0 p (hamiltonianVectorField H y) = fderiv ℝ H y p := by
  rw [r26_clm_apply_eq_sum (fderiv ℝ H y) p]
  simp [omega0, hamiltonianVectorField, partialDeriv]

lemma r26_omega0_antisymm (u v : R4) : omega0 u v = -omega0 v u := by
  simp [omega0]; ring

lemma r26_omega0_self (u : R4) : omega0 u u = 0 := by
  simp [omega0]; ring

lemma r26_omega0_lin_right (u a b c d : R4) (p q r s : ℝ) :
    omega0 u (p • a + q • b + r • c + s • d) =
      p * omega0 u a + q * omega0 u b + r * omega0 u c + s * omega0 u d := by
  simp [omega0]; ring

lemma r26_omega0_lin_left (u a b : R4) (p q : ℝ) :
    omega0 (p • a + q • b) u = p * omega0 a u + q * omega0 b u := by
  simp [omega0]; ring

lemma r26_omega0_lin_right2 (u a b : R4) (p q : ℝ) :
    omega0 u (p • a + q • b) = p * omega0 u a + q * omega0 u b := by
  simp [omega0]; ring

lemma r26_omega0_smul_left (u v : R4) (p : ℝ) : omega0 (p • u) v = p * omega0 u v := by
  simp [omega0]; ring

lemma r26_omega0_smul_right (u v : R4) (p : ℝ) : omega0 u (p • v) = p * omega0 u v := by
  simp [omega0]; ring

lemma r26_eq_frame_of_omega0 (Z₁ Z₂ a b v : R4) (h12 : omega0 Z₁ Z₂ = 1)
    (h1a : omega0 Z₁ a = 0) (h1b : omega0 Z₁ b = 0) (h2a : omega0 Z₂ a = 0)
    (h2b : omega0 Z₂ b = 0) (hab : omega0 a b ≠ 0)
    (hva : omega0 v a = 0) (hvb : omega0 v b = 0) :
    v = omega0 v Z₂ • Z₁ + omega0 Z₁ v • Z₂ := by
  set w : Fin 4 → R4 := ![Z₁, Z₂, a, b] with hw
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    replace hg : g 0 • Z₁ + g 1 • Z₂ + g 2 • a + g 3 • b = 0 := by
      simpa [Fin.sum_univ_four, hw] using hg
    have e1 := congrArg (omega0 Z₁) hg
    have e2 := congrArg (omega0 Z₂) hg
    have e3 := congrArg (omega0 a) hg
    have e4 := congrArg (omega0 b) hg
    rw [r26_omega0_lin_right] at e1 e2 e3 e4
    have z : ∀ u : R4, omega0 u 0 = 0 := fun u => by simp [omega0]
    rw [z] at e1 e2 e3 e4
    rw [r26_omega0_self, h12, h1a, h1b] at e1
    rw [r26_omega0_antisymm Z₂ Z₁, h12, r26_omega0_self, h2a, h2b] at e2
    rw [r26_omega0_antisymm a Z₁, r26_omega0_antisymm a Z₂, h1a, h2a, r26_omega0_self] at e3
    rw [r26_omega0_antisymm b Z₁, r26_omega0_antisymm b Z₂, r26_omega0_antisymm b a, h1b, h2b,
      r26_omega0_self] at e4
    have g1 : g 1 = 0 := by linarith
    have g0 : g 0 = 0 := by linarith
    have g3 : g 3 = 0 := by
      have : g 3 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    have g2 : g 2 = 0 := by
      have : g 2 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    intro i; fin_cases i <;> assumption
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range w) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  replace hc : c 0 • Z₁ + c 1 • Z₂ + c 2 • a + c 3 • b = v := by
    simpa [Fin.sum_univ_four, hw] using hc
  have ea : omega0 v a = c 0 * omega0 Z₁ a + c 1 * omega0 Z₂ a + c 2 * omega0 a a +
      c 3 * omega0 b a := by
    rw [← hc, r26_omega0_antisymm, r26_omega0_lin_right]
    rw [r26_omega0_antisymm a Z₁, r26_omega0_antisymm a Z₂, r26_omega0_antisymm a b,
      r26_omega0_self]; ring
  have eb : omega0 v b = c 0 * omega0 Z₁ b + c 1 * omega0 Z₂ b + c 2 * omega0 a b +
      c 3 * omega0 b b := by
    rw [← hc, r26_omega0_antisymm, r26_omega0_lin_right]
    rw [r26_omega0_antisymm b Z₁, r26_omega0_antisymm b Z₂, r26_omega0_antisymm b a,
      r26_omega0_self]; ring
  rw [h1a, h2a, r26_omega0_self, r26_omega0_antisymm b a, hva] at ea
  rw [h1b, h2b, r26_omega0_self, hvb] at eb
  have c3 : c 3 = 0 := by
    have : c 3 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have c2 : c 2 = 0 := by
    have : c 2 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have hv2 : v = c 0 • Z₁ + c 1 • Z₂ := by rw [← hc, c2, c3]; simp
  have k0 : omega0 v Z₂ = c 0 := by
    rw [hv2, r26_omega0_lin_left, r26_omega0_self, h12]; ring
  have k1 : omega0 Z₁ v = c 1 := by
    rw [hv2, r26_omega0_antisymm, r26_omega0_lin_left, r26_omega0_self,
      r26_omega0_antisymm Z₂ Z₁, h12]; ring
  rw [k0, k1]; exact hv2

variable {H : R4 → ℝ}

lemma r26_ne_zero_of_dH_pos {y : R4} (hy : 0 < fderiv ℝ H y y) : y ≠ 0 := by
  rintro rfl; simp at hy

lemma r26_dot4_pos {y : R4} (hy : y ≠ 0) : 0 < dot4 y y := by
  by_contra h
  push_neg at h
  apply hy
  have hs : ∀ i, y i * y i = 0 := by
    intro i
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ y j * y j := fun j _ => mul_self_nonneg _
    have hsum : ∑ j, y j * y j = 0 := le_antisymm h (Finset.sum_nonneg hnn)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ _)
  ext i; simpa using hs i

lemma r26_euclidNorm_sq (y : R4) : euclidNorm y * euclidNorm y = dot4 y y := by
  have : 0 ≤ dot4 y y := Finset.sum_nonneg fun j _ => mul_self_nonneg (y j)
  exact Real.mul_self_sqrt this

lemma r26_dH_xiFrameRaw {y : R4} (hy : 0 < fderiv ℝ H y y) (Q : R4 → R4) :
    fderiv ℝ H y (xiFrameRaw H Q y) = 0 := by
  simp only [xiFrameRaw, map_sub, map_smul, smul_eq_mul]
  field_simp; ring

lemma r26_omega0_xiFrameRaw_self (Q : R4 → R4) (hQ : ∀ y, omega0 y (Q y) = 0) (y : R4) :
    omega0 y (xiFrameRaw H Q y) = 0 := by
  have := hQ y
  simp only [xiFrameRaw, omega0] at this ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination this

lemma r26_omega0_quatQ1 (y : R4) : omega0 y (quatQ1 y) = 0 := by
  simp [omega0, quatQ1]; ring

lemma r26_omega0_quatQ2 (y : R4) : omega0 y (quatQ2 y) = 0 := by
  simp [omega0, quatQ2]; ring

lemma r26_omega0_raw21 (y : R4) :
    omega0 (xiFrameRaw H quatQ2 y) (xiFrameRaw H quatQ1 y) = dot4 y y := by
  simp [xiFrameRaw, omega0, quatQ1, quatQ2, dot4, Fin.sum_univ_four]; ring

lemma r26_omega0_xiFrame12 {y : R4} (hy : 0 < fderiv ℝ H y y) :
    omega0 (xiFrame1 H y) (xiFrame2 H y) = 1 := by
  have hpos := r26_dot4_pos (r26_ne_zero_of_dH_pos hy)
  have hn := r26_euclidNorm_sq y
  have hne : euclidNorm y ≠ 0 := by
    intro h; rw [h] at hn; linarith
  rw [xiFrame1, xiFrame2, r26_omega0_smul_left, r26_omega0_smul_right, r26_omega0_raw21, ← hn]
  field_simp

/-- `ω₀(y, Zᵢ) = 0`. -/
lemma r26_omega0_y_xiFrame (Q : R4 → R4) (hQ : ∀ y, omega0 y (Q y) = 0) (y : R4) :
    omega0 y ((euclidNorm y)⁻¹ • xiFrameRaw H Q y) = 0 := by
  rw [r26_omega0_smul_right, r26_omega0_xiFrameRaw_self Q hQ y, mul_zero]

/-- `dH(Zᵢ) = 0`. -/
lemma r26_dH_xiFrame {y : R4} (hy : 0 < fderiv ℝ H y y) (Q : R4 → R4) :
    fderiv ℝ H y ((euclidNorm y)⁻¹ • xiFrameRaw H Q y) = 0 := by
  rw [map_smul, r26_dH_xiFrameRaw hy, smul_zero]

lemma r26_cd_omega0 {p q : ℝ → R4} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun τ => omega0 (p τ) (q τ)) := by
  have h := fun i => contDiff_pi.1 hp i
  have k := fun i => contDiff_pi.1 hq i
  simp only [omega0]
  exact ((((h 0).mul (k 1)).sub ((h 1).mul (k 0))).add ((h 2).mul (k 3))).sub
    ((h 3).mul (k 2))

lemma r26_cd_dH (hH : ContDiff ℝ ∞ H) {c v : ℝ → R4} (hc : ContDiff ℝ ∞ c)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun τ => fderiv ℝ H (c τ) (v τ)) :=
  ((hH.fderiv_right le_rfl).comp hc).clm_apply hv

lemma r26_cd_quatQ1 {c : ℝ → R4} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun τ => quatQ1 (c τ)) := by
  have h := fun i => contDiff_pi.1 hc i
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [quatQ1] <;> first | exact h _ | exact (h _).neg

lemma r26_cd_quatQ2 {c : ℝ → R4} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun τ => quatQ2 (c τ)) := by
  have h := fun i => contDiff_pi.1 hc i
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [quatQ2] <;> first | exact h _ | exact (h _).neg

lemma r26_cd_xiFrame (hH : ContDiff ℝ ∞ H) {c : ℝ → R4} (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ τ, 0 < fderiv ℝ H (c τ) (c τ)) (Q : R4 → R4)
    (hQ : ContDiff ℝ ∞ (fun τ => Q (c τ))) :
    ContDiff ℝ ∞ (fun τ => (euclidNorm (c τ))⁻¹ • xiFrameRaw H Q (c τ)) := by
  have hraw : ContDiff ℝ ∞ (fun τ => xiFrameRaw H Q (c τ)) :=
    hQ.sub (((r26_cd_dH hH hc hQ).div (r26_cd_dH hH hc hc) fun τ => (hpos τ).ne').smul hc)
  have hdot : ContDiff ℝ ∞ (fun τ => dot4 (c τ) (c τ)) := by
    have h := fun i => contDiff_pi.1 hc i
    simp only [dot4, Fin.sum_univ_four]
    exact ((((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))).add
      ((h 3).mul (h 3))
  have hdne : ∀ τ, dot4 (c τ) (c τ) ≠ 0 := fun τ =>
    (r26_dot4_pos (r26_ne_zero_of_dH_pos (hpos τ))).ne'
  have hnorm : ContDiff ℝ ∞ (fun τ => euclidNorm (c τ)) := hdot.sqrt hdne
  have hnne : ∀ τ, euclidNorm (c τ) ≠ 0 := fun τ h => by
    have := r26_euclidNorm_sq (c τ); rw [h] at this; exact hdne τ (by linarith)
  exact (hnorm.inv hnne).smul hraw

end HryniewiczCriterion

/-! Plumbing for the `LJE_*` modules: `ω₀` on `V 1` in coordinates. -/

namespace FiniteEnergyPlane

lemma lje_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

lemma lje_omega0_hamVF (H : V 1 → ℝ) (x p : V 1) :
    HryniewiczCriterion.omega0 p (hamVF H x) = fderiv ℝ H x p := by
  rw [HryniewiczCriterion.r26_clm_apply_eq_sum (fderiv ℝ H x) p]
  simp [HryniewiczCriterion.omega0, hamVF, j0, grad]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Topology Filter Set Metric
open scoped ContDiff

/-! ### Plumbing -/

lemma ljm_contDiff_j0 : ContDiff ℝ ∞ (j0 : V 1 → V 1) := by
  refine contDiff_pi.2 fun k => ?_
  unfold j0
  by_cases h : (k : ℕ) % 2 = 0
  · simp only [h, dite_true]
    exact (contDiff_apply ℝ ℝ _).neg
  · simp only [h, dite_false]
    exact contDiff_apply ℝ ℝ _

lemma ljm_contDiff_hamVF (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamVF H) := by
  have hg : ContDiff ℝ ∞ (grad H) := by
    refine contDiff_pi.2 fun k => ?_
    exact (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ljm_contDiff_j0.comp hg

lemma ljm_cd_omega0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → V 1}
    {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun y => omega0 (f y) (g y)) s := by
  have hfi := fun i => contDiffOn_pi.1 hf i
  have hgi := fun i => contDiffOn_pi.1 hg i
  simp only [lje_omega0_eq, HryniewiczCriterion.omega0]
  exact ((((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).add ((hfi 2).mul (hgi 3))).sub
    ((hfi 3).mul (hgi 2))

lemma ljm_om_comb (Z₁ Z₂ : V 1) (h12 : omega0 Z₁ Z₂ = 1) (a b c d : ℝ) :
    omega0 (a • Z₁ + b • Z₂) (c • Z₁ + d • Z₂) = a * d - b * c := by
  rw [lje_omega0_eq] at h12 ⊢
  rw [HryniewiczCriterion.r26_omega0_lin_left, HryniewiczCriterion.r26_omega0_lin_right2,
    HryniewiczCriterion.r26_omega0_lin_right2, HryniewiczCriterion.r26_omega0_self,
    HryniewiczCriterion.r26_omega0_self, HryniewiczCriterion.r26_omega0_antisymm Z₂ Z₁, h12]
  ring

lemma ljm_xiCoordC (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v =
      ⟨omega0 v (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x))),
        omega0 (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x))) v⟩ := by
  simp only [xiCoordC, HryniewiczCriterion.xiCoords, lje_omega0_eq]
  rfl


lemma ljm_alg (a₁ a₂ b₁ b₂ : ℝ) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hQ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) :
    (a₁ * a₂ + b₁ * b₂) / (a₁ * b₂ - a₂ * b₁) * a₁ -
        (1 + ((a₁ * a₂ + b₁ * b₂) / (a₁ * b₂ - a₂ * b₁)) ^ 2) /
          ((a₂ ^ 2 + b₂ ^ 2) / (a₁ * b₂ - a₂ * b₁)) * a₂ = b₁ ∧
      (a₂ ^ 2 + b₂ ^ 2) / (a₁ * b₂ - a₂ * b₁) * a₁ -
        (a₁ * a₂ + b₁ * b₂) / (a₁ * b₂ - a₂ * b₁) * a₂ = b₂ := by
  constructor
  · field_simp
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hD]
    ring

/-! ### The target -/

theorem exists_isCompatibleXiStructure_piXi_ds_eq_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V 1) (R : ℝ) (hR : 1 < R)
    (hw : ContDiff ℝ ∞ w) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hinj : Set.InjOn w (ball 0 R))
    (hpos : ∀ z ∈ ball (0 : ℂ) R, 0 < omega0 (ds w z) (dt w z)) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, J₀ (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z) := by
  have hHd : ContDiff ℝ ∞ H := hH.1
  set B : Set ℂ := ball (0 : ℂ) R with hB
  -- tangency of `∂ₛw`, `∂ₜw` to `S`
  have htan : ∀ z ∈ B, ∀ e : ℂ, fderiv ℝ H (w z) (fderiv ℝ w z e) = 0 := by
    intro z hz e
    have hloc : (fun y => H (w y)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hS hy
    have h1 : fderiv ℝ (fun y => H (w y)) z = 0 := by rw [hloc.fderiv_eq]; simp
    have h2 : fderiv ℝ (fun y => H (w y)) z = (fderiv ℝ H (w z)).comp (fderiv ℝ w z) :=
      fderiv_comp z (hHd.differentiable (by simp) _) (hw.differentiable (by simp) z)
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L e) (h2.symm.trans h1)
    simpa using this
  have hds : ∀ z ∈ B, fderiv ℝ H (w z) (ds w z) = 0 := fun z hz => htan z hz 1
  have hdt : ∀ z ∈ B, fderiv ℝ H (w z) (dt w z) = 0 := fun z hz => htan z hz Complex.I
  -- the frame
  set Ω : Set (V 1) := {y | 0 < fderiv ℝ H y y} with hΩ
  obtain ⟨hZ1, hZ2, hZ⟩ := xiFrame_contDiffOn_isInXi_omega0_eq_one H hHd
  set Z₁ : V 1 → V 1 := fun y => ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y))
    with hZ₁
  set Z₂ : V 1 → V 1 := fun y => ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))
    with hZ₂
  have hwΩ : Set.MapsTo w B Ω := fun z hz => hH.2.2 _ (hS hz)
  -- smoothness of the ingredients along `w`
  have hdsC : ContDiff ℝ ∞ (fun z => ds w z) :=
    (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdtC : ContDiff ℝ ∞ (fun z => dt w z) :=
    (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hXw : ContDiff ℝ ∞ (fun z => hamVF H (w z)) := (ljm_contDiff_hamVF H hHd).comp hw
  have hLw : ContDiffOn ℝ ∞ (fun z => liouville (w z) (hamVF H (w z))) B := by
    simp only [liouville]
    exact (ljm_cd_omega0 hw.contDiffOn hXw.contDiffOn).div_const _
  have hRw : ContDiffOn ℝ ∞ (fun z => reeb H (w z)) B := by
    simp only [reeb]
    exact (hLw.inv fun z hz => ((reeb_spec H hH _ (hS hz)).1).ne').smul hXw.contDiffOn
  have hpiC : ∀ {e : ℂ → V 1}, ContDiff ℝ ∞ e →
      ContDiffOn ℝ ∞ (fun z => piXi H (w z) (e z)) B := by
    intro e he
    simp only [piXi, liouville]
    exact he.contDiffOn.sub
      (((ljm_cd_omega0 hw.contDiffOn he.contDiffOn).div_const _).smul hRw)
  have hZ1w : ContDiffOn ℝ ∞ (fun z => Z₁ (w z)) B := hZ1.comp hw.contDiffOn hwΩ
  have hZ2w : ContDiffOn ℝ ∞ (fun z => Z₂ (w z)) B := hZ2.comp hw.contDiffOn hwΩ
  -- frame coordinates of `π ∂ₛw` and `π ∂ₜw`
  set a₁ : ℂ → ℝ := fun z => omega0 (piXi H (w z) (ds w z)) (Z₂ (w z)) with ha₁
  set a₂ : ℂ → ℝ := fun z => omega0 (Z₁ (w z)) (piXi H (w z) (ds w z)) with ha₂
  set b₁ : ℂ → ℝ := fun z => omega0 (piXi H (w z) (dt w z)) (Z₂ (w z)) with hb₁
  set b₂ : ℂ → ℝ := fun z => omega0 (Z₁ (w z)) (piXi H (w z) (dt w z)) with hb₂
  have ha₁C : ContDiffOn ℝ ∞ a₁ B := ljm_cd_omega0 (hpiC hdsC) hZ2w
  have ha₂C : ContDiffOn ℝ ∞ a₂ B := ljm_cd_omega0 hZ1w (hpiC hdsC)
  have hb₁C : ContDiffOn ℝ ∞ b₁ B := ljm_cd_omega0 (hpiC hdtC) hZ2w
  have hb₂C : ContDiffOn ℝ ∞ b₂ B := ljm_cd_omega0 hZ1w (hpiC hdtC)
  -- decompositions in the frame
  have hdec : ∀ z ∈ B, ∀ v : V 1, IsInXi H (w z) v →
      v = omega0 v (Z₂ (w z)) • Z₁ (w z) + omega0 (Z₁ (w z)) v • Z₂ (w z) := by
    intro z hz v hv
    have := eq_xiCoordC_smul_xiFrame H hH (hS hz) hv
    rw [ljm_xiCoordC] at this
    exact this
  have hξs : ∀ z ∈ B, IsInXi H (w z) (piXi H (w z) (ds w z)) :=
    fun z hz => (isInXi_piXi_and_omega0_piXi H hH _ (hS hz) _ _ (hds z hz) (hds z hz)).1
  have hξt : ∀ z ∈ B, IsInXi H (w z) (piXi H (w z) (dt w z)) :=
    fun z hz => (isInXi_piXi_and_omega0_piXi H hH _ (hS hz) _ _ (hdt z hz) (hdt z hz)).1
  have hD : ∀ z ∈ B, 0 < a₁ z * b₂ z - a₂ z * b₁ z := by
    intro z hz
    have h12 := (hZ (w z) (hwΩ hz)).2.2
    have e2 : omega0 (piXi H (w z) (ds w z)) (piXi H (w z) (dt w z)) =
        a₁ z * b₂ z - a₂ z * b₁ z := by
      conv_lhs => rw [hdec z hz _ (hξs z hz), hdec z hz _ (hξt z hz)]
      exact ljm_om_comb _ _ h12 _ _ _ _
    rw [← e2, (isInXi_piXi_and_omega0_piXi H hH _ (hS hz) _ _ (hds z hz) (hdt z hz)).2]
    exact hpos z hz
  -- the target slope `τ*`
  set τs : ℂ → ℂ := fun z =>
    (((a₁ z * a₂ z + b₁ z * b₂ z) / (a₁ z * b₂ z - a₂ z * b₁ z) : ℝ) : ℂ) +
      (((a₂ z ^ 2 + b₂ z ^ 2) / (a₁ z * b₂ z - a₂ z * b₁ z) : ℝ) : ℂ) * Complex.I with hτs
  have hτsC : ContDiffOn ℝ ∞ τs B := by
    have hDC : ContDiffOn ℝ ∞ (fun z => a₁ z * b₂ z - a₂ z * b₁ z) B :=
      (ha₁C.mul hb₂C).sub (ha₂C.mul hb₁C)
    have h1 : ContDiffOn ℝ ∞ (fun z => (a₁ z * a₂ z + b₁ z * b₂ z) /
        (a₁ z * b₂ z - a₂ z * b₁ z)) B :=
      ((ha₁C.mul ha₂C).add (hb₁C.mul hb₂C)).div hDC fun z hz => (hD z hz).ne'
    have h2 : ContDiffOn ℝ ∞ (fun z => (a₂ z ^ 2 + b₂ z ^ 2) /
        (a₁ z * b₂ z - a₂ z * b₁ z)) B :=
      ((ha₂C.pow 2).add (hb₂C.pow 2)).div hDC fun z hz => (hD z hz).ne'
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn h2).mul contDiffOn_const)
  have hτs_re : ∀ z, (τs z).re = (a₁ z * a₂ z + b₁ z * b₂ z) / (a₁ z * b₂ z - a₂ z * b₁ z) := by
    intro z
    simp only [hτs, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hτs_im : ∀ z, (τs z).im = (a₂ z ^ 2 + b₂ z ^ 2) / (a₁ z * b₂ z - a₂ z * b₁ z) := by
    intro z
    simp only [hτs, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hτs_pos : ∀ z ∈ B, 0 < (τs z).im := by
    intro z hz
    rw [hτs_im]
    have hDz := hD z hz
    apply div_pos _ hDz
    by_contra hle
    push_neg at hle
    have h1 : a₂ z = 0 := by nlinarith [sq_nonneg (a₂ z), sq_nonneg (b₂ z)]
    have h2 : b₂ z = 0 := by nlinarith [sq_nonneg (a₂ z), sq_nonneg (b₂ z)]
    rw [h1, h2] at hDz; simp at hDz
  -- the chart
  set Φ : ℂ × ℂ → V 1 := fun p => w p.1 + p.2.re • hamVF H (w p.1) + p.2.im • w p.1 with hΦ
  have hΦC : ContDiff ℝ ∞ Φ :=
    ((hw.comp contDiff_fst).add ((Complex.reCLM.contDiff.comp contDiff_snd).smul
      (hXw.comp contDiff_fst))).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hw.comp contDiff_fst))
  set U : Set (ℂ × ℂ) := B ×ˢ univ with hU
  set K : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ {0} with hK
  have hKB : closedBall (0 : ℂ) 1 ⊆ B := closedBall_subset_ball hR
  have hKU : K ⊆ U := Set.prod_mono hKB (subset_univ _)
  have hΦ0 : ∀ z, Φ (z, 0) = w z := by intro z; simp [hΦ]
  have hinjK : Set.InjOn Φ K := by
    rintro ⟨z, c⟩ ⟨hz, hc⟩ ⟨z', c'⟩ ⟨hz', hc'⟩ he
    simp only [Set.mem_singleton_iff] at hc hc'
    subst hc hc'
    rw [hΦ0, hΦ0] at he
    exact Prod.ext (hinj (hKB hz) (hKB hz') he) rfl
  have hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ Φ p) := by
    rintro ⟨z, c⟩ ⟨hz, hc⟩
    simp only [Set.mem_singleton_iff] at hc
    subst hc
    have hzB := hKB hz
    have hw1 : HasFDerivAt (fun p : ℂ × ℂ => w p.1)
        ((fderiv ℝ w z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, (0 : ℂ)) :=
      (hw.differentiable (by simp) z).hasFDerivAt.comp (z, (0 : ℂ)) hasFDerivAt_fst
    have hX1 : HasFDerivAt (fun p : ℂ × ℂ => hamVF H (w p.1))
        ((fderiv ℝ (fun z => hamVF H (w z)) z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, (0 : ℂ)) :=
      HasFDerivAt.comp (g := fun z => hamVF H (w z)) (z, (0 : ℂ))
        (hXw.differentiable (by simp) z).hasFDerivAt hasFDerivAt_fst
    have hre : HasFDerivAt (fun p : ℂ × ℂ => p.2.re)
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, (0 : ℂ)) :=
      Complex.reCLM.hasFDerivAt.comp (z, (0 : ℂ)) hasFDerivAt_snd
    have him : HasFDerivAt (fun p : ℂ × ℂ => p.2.im)
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, (0 : ℂ)) :=
      Complex.imCLM.hasFDerivAt.comp (z, (0 : ℂ)) hasFDerivAt_snd
    have hΦd := (hw1.add (hre.smul hX1)).add (him.smul hw1)
    have hdw : ∀ e : ℂ, fderiv ℝ w z e = e.re • ds w z + e.im • dt w z := by
      intro e
      have he : e = e.re • (1 : ℂ) + e.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [he]
      rw [map_add, map_smul, map_smul]
      rfl
    have hfun : ⇑(fderiv ℝ Φ (z, (0 : ℂ))) = fun q : ℂ × ℂ =>
        q.1.re • ds w z + q.1.im • dt w z + q.2.re • hamVF H (w z) + q.2.im • w z := by
      have hfd : fderiv ℝ Φ (z, (0 : ℂ)) = _ := hΦd.fderiv
      rw [hfd]
      funext q
      simp [hdw]
    rw [hfun]
    exact bijective_smul_add_smul_hamVF H hH (w z) (hS hzB) (ds w z) (dt w z) (hds z hzB)
      (hdt z hzB) (hpos z hzB).ne'
  -- extend `τ*` and build `J₀`
  have hφC : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => τs p.1) U :=
    hτsC.comp contDiff_fst.contDiffOn fun p hp => hp.1
  have hφM : Set.MapsTo (fun p : ℂ × ℂ => τs p.1) U {c : ℂ | 0 < c.im} :=
    fun p hp => hτs_pos p.1 hp.1
  obtain ⟨τ, hτ, hτC, hτK⟩ := exists_contDiff_mem_convex_eq_comp_of_injOn Φ U
    (isOpen_ball.prod isOpen_univ) hΦC.contDiffOn K
    ((isCompact_closedBall _ _).prod isCompact_singleton) hKU hinjK hbij
    (fun p : ℂ × ℂ => τs p.1) hφC {c : ℂ | 0 < c.im} (convex_halfSpace_im_gt 0) hφM Complex.I
    (by simp)
  obtain ⟨J, hJ, hJc⟩ := exists_isCompatibleXiStructure_xiCoordC_eq H hH τ hτ hτC
  refine ⟨J, hJ, fun z hz => ?_⟩
  have hzB := hKB hz
  have hτz : τ (w z) = τs z := by
    have := hτK (z, 0) ⟨hz, rfl⟩
    rwa [hΦ0] at this
  have hxS := hS hzB
  have hJξ := ((hJ.2 (w z) hxS _ _ (hξs z hzB) (hξs z hzB)).1)
  have hcoord := hJc (w z) hxS _ (hξs z hzB)
  rw [hτz] at hcoord
  have hre'' : omega0 (J (w z) (piXi H (w z) (ds w z))) (Z₂ (w z)) =
      (τs z).re * a₁ z - (1 + (τs z).re ^ 2) / (τs z).im * a₂ z := by
    have := congrArg Complex.re hcoord
    simp only [ljm_xiCoordC] at this
    exact this
  have him'' : omega0 (Z₁ (w z)) (J (w z) (piXi H (w z) (ds w z))) =
      (τs z).im * a₁ z - (τs z).re * a₂ z := by
    have := congrArg Complex.im hcoord
    simp only [ljm_xiCoordC] at this
    exact this
  have hDz := (hD z hzB).ne'
  have hQ : a₂ z ^ 2 + b₂ z ^ 2 ≠ 0 := by
    have := hτs_pos z hzB
    rw [hτs_im] at this
    intro h; rw [h, zero_div] at this; exact lt_irrefl _ this
  have key := ljm_alg (a₁ z) (a₂ z) (b₁ z) (b₂ z) hDz hQ
  rw [hτs_re, hτs_im] at hre'' him''
  rw [key.1] at hre''
  rw [key.2] at him''
  rw [hdec z hzB _ hJξ, hdec z hzB (piXi H (w z) (dt w z)) (hξt z hzB), hre'', him'']

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V 1) (R : ℝ) (hR : 1 < R)
    (hw : ContDiff ℝ ∞ w) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hinj : Set.InjOn w (ball 0 R))
    (hpos : ∀ z ∈ ball (0 : ℂ) R, 0 < omega0 (ds w z) (dt w z)) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, J₀ (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z) :=
  exists_isCompatibleXiStructure_piXi_ds_eq_aux H hH w R hR hw hS hinj hpos

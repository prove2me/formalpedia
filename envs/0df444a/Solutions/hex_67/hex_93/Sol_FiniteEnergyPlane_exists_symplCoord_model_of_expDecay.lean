-- Prove2me | solution 1 for FiniteEnergyPlane.exists_symplCoord_model_of_expDecay
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:52:17.579425+00:00
-- url     : https://prove2.me/submissions/21401296-0f84-4998-a2ca-4aaf1a71c1dc

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_33.hex_0c.Def_FiniteEnergyPlane_Tube
import Theorems.hex_fc.hex_40.Thm_FiniteEnergyPlane_expDecayCInftyTube_comp_sub
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_24.hex_a7.Thm_FiniteEnergyPlane_proj_aCoord_exp_smul
import Mathlib



/-!
# Tube decay algebra (local): lifting decay on the end to the tube, pairs, zero.
-/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff

noncomputable section

namespace SMD

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The projection `(s, t, w) ↦ (s, t)`. -/
def pr : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))

@[simp] lemma pr_apply (q : ℝ × ℝ × ℂ) : pr q = (q.1, q.2.1) := rfl

lemma norm_pr_le : ‖pr‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp only [pr_apply, one_mul]
    refine max_le (norm_fst_le q) ((norm_fst_le q.2).trans (norm_snd_le q))

/-- Decay on the end lifts to the tube (constant in `w`). -/
lemma expDecayCInftyTube_of_expDecayCInfty {h : ℝ × ℝ → F} {b : ℝ} (hh : ExpDecayCInfty h b)
    (ρ : ℝ) : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => h (q.1, q.2.1)) ρ b := by
  obtain ⟨⟨s₀, hs⟩, hl⟩ := hh
  set O : Set (ℝ × ℝ) := Ioi s₀ ×ˢ univ with hO
  have hOo : IsOpen O := isOpen_Ioi.prod isOpen_univ
  have hpre : IsOpen (pr ⁻¹' O) := hOo.preimage pr.continuous
  refine ⟨⟨s₀, (hs.comp pr.contDiff.contDiffOn ?_)⟩, fun m => ?_⟩
  · rintro ⟨s, t, w⟩ ⟨hs', -, -⟩
    exact ⟨hs', trivial⟩
  obtain ⟨C, s₁, hC⟩ := hl m
  refine ⟨|C|, max s₁ (s₀ + 1), fun s hs1 t w _ => ?_⟩
  have hsO : pr (s, t, w) ∈ O := ⟨by simp; linarith [le_max_right s₁ (s₀ + 1)], trivial⟩
  have e := ContinuousLinearMap.iteratedFDerivWithin_comp_right pr hs hOo.uniqueDiffOn
    hpre.uniqueDiffOn hsO (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hsO, iteratedFDerivWithin_of_isOpen m hOo hsO] at e
  have e' : (fun q : ℝ × ℝ × ℂ => h (q.1, q.2.1)) = h ∘ pr := rfl
  rw [e', e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin m, ‖pr‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_pr_le
  have h1 := hC s (le_trans (le_max_left _ _) hs1) t
  simp only [pr_apply] at h1 ⊢
  calc ‖iteratedFDeriv ℝ m h (s, t)‖ * ∏ _i : Fin m, ‖pr‖ ≤ (|C| * Real.exp (-(b * s))) * 1 :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
          hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = |C| * Real.exp (-(b * s)) := mul_one _

/-- The zero function decays. -/
lemma expDecayCInftyTube_zero (ρ b : ℝ) :
    ExpDecayCInftyTube (fun _ : ℝ × ℝ × ℂ => (0 : F)) ρ b :=
  ⟨⟨0, contDiffOn_const⟩, fun m => ⟨0, 0, fun s _ t w _ => by
    rw [show (fun _ : ℝ × ℝ × ℂ => (0 : F)) = fun _ => (0 : F) from rfl]
    simp [iteratedFDeriv_const_of_ne, iteratedFDeriv_zero_fun]⟩⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pairs of decaying maps decay. -/
lemma expDecayCInftyTube_prod {f₁ : ℝ × ℝ × ℂ → F} {f₂ : ℝ × ℝ × ℂ → G} {ρ b : ℝ}
    (h₁ : ExpDecayCInftyTube f₁ ρ b) (h₂ : ExpDecayCInftyTube f₂ ρ b) :
    ExpDecayCInftyTube (fun q => (f₁ q, f₂ q)) ρ b := by
  obtain ⟨⟨s₁, hs₁⟩, hl₁⟩ := h₁
  obtain ⟨⟨s₂, hs₂⟩, hl₂⟩ := h₂
  set S : ℝ := max s₁ s₂
  have hsub₁ : (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) ⊆
      Ioi s₁ ×ˢ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono (Ioi_subset_Ioi (le_max_left _ _)) subset_rfl
  have hsub₂ : (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) ⊆
      Ioi s₂ ×ˢ univ ×ˢ ball (0 : ℂ) ρ :=
    prod_mono (Ioi_subset_Ioi (le_max_right _ _)) subset_rfl
  refine ⟨⟨S, (hs₁.mono hsub₁).prodMk (hs₂.mono hsub₂)⟩, fun m => ?_⟩
  obtain ⟨C₁, t₁, hC₁⟩ := hl₁ m
  obtain ⟨C₂, t₂, hC₂⟩ := hl₂ m
  refine ⟨|C₁| + |C₂|, max (max t₁ t₂) (S + 1), fun s hs t w hw => ?_⟩
  have hsS : S < s := by linarith [le_max_right (max t₁ t₂) (S + 1)]
  have hq : ((s, t, w) : ℝ × ℝ × ℂ) ∈ Ioi S ×ˢ univ ×ˢ ball (0 : ℂ) ρ := ⟨hsS, trivial, hw⟩
  have ho : IsOpen (Ioi S ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ρ : Set (ℝ × ℝ × ℂ)) := isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
  have ha₁ : ContDiffAt ℝ ∞ f₁ (s, t, w) := (hs₁.mono hsub₁).contDiffAt (ho.mem_nhds hq)
  have ha₂ : ContDiffAt ℝ ∞ f₂ (s, t, w) := (hs₂.mono hsub₂).contDiffAt (ho.mem_nhds hq)
  rw [iteratedFDeriv_prodMk ha₁ ha₂ (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  have e := (Real.exp_pos (-(b * s))).le
  have b₁ := hC₁ s (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs) t w hw
  have b₂ := hC₂ s (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs) t w hw
  have c₁ : C₁ * Real.exp (-(b * s)) ≤ |C₁| * Real.exp (-(b * s)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) e
  have c₂ : C₂ * Real.exp (-(b * s)) ≤ |C₂| * Real.exp (-(b * s)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) e
  have d₁ := mul_nonneg (abs_nonneg C₁) e
  have d₂ := mul_nonneg (abs_nonneg C₂) e
  refine max_le ?_ ?_ <;> nlinarith

end SMD

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real

namespace TUBE

lemma scale_pos (H : V 1 → ℝ) (y : V 1) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

/-- `y = e^{2a} x` for `(a, x) = symplCoord H y`. -/
lemma exp_smul_symplCoord (H : V 1 → ℝ) (y : V 1) :
    Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  have hr := scale_pos H y
  simp only [symplCoord, aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma symplCoord_exp_smul {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) (a : ℝ) {y : V 1}
    (hy : y ≠ 0) : symplCoord H (Real.exp (2 * a) • y) = (a, 0) + symplCoord H y := by
  obtain ⟨h1, h2⟩ := proj_aCoord_exp_smul H hH a y hy
  simp only [symplCoord, h1, h2]
  ext <;> simp [add_comm]

lemma contDiffAt_symplCoord {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V 1}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (symplCoord H) y :=
  (contDiffAt_aCoord_proj H hH y hy).1.prodMk (contDiffAt_aCoord_proj H hH y hy).2

/-- Transfer of a condition from `b = 0` to a uniform ball, for a `1`-periodic open condition. -/
lemma exists_uniform_ball (P : ℝ × ℂ → Prop) (hP : IsOpen {q | P q})
    (hper : ∀ t b, P (t, b) → P (t + 1, b)) (hper' : ∀ t b, P (t + 1, b) → P (t, b))
    (h0 : ∀ t, P (t, 0)) : ∃ c > 0, ∀ t b, ‖b‖ ≤ c → P (t, b) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℂ)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hP (by
    rintro ⟨t, b⟩ ⟨-, hb⟩
    rw [show b = 0 from hb]; exact h0 t)
  refine ⟨δ / 2, by positivity, fun t b hb => ?_⟩
  have hp : Function.Periodic (fun t => P (t, b)) 1 := fun t =>
    propext ⟨hper' t b, hper t b⟩
  obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ one_pos t
  have hyt' : P (t, b) = P (y, b) := hyt
  rw [hyt']
  refine hsub (mem_thickening_iff.2 ⟨(y, 0), ⟨Ico_subset_Icc_self hy, rfl⟩, ?_⟩)
  rw [Prod.dist_eq]
  simp only [dist_self, dist_zero_right]
  exact max_lt hδ (by linarith)

/-- The model in exponential form: `e^{2(d - Ts)} (x t + M t b)`. -/
noncomputable def kap (T d : ℝ) (x : ℝ → V 1) (M : ℝ → ℂ →L[ℝ] V 1) (q : ℝ × ℝ × ℂ) : V 1 :=
  Real.exp (2 * (d - T * q.1)) • (x q.2.1 + M q.2.1 q.2.2)

lemma contDiff_kap (T d : ℝ) {x : ℝ → V 1} {M : ℝ → ℂ →L[ℝ] V 1} (hx : ContDiff ℝ ∞ x)
    (hM : ContDiff ℝ ∞ M) : ContDiff ℝ ∞ (kap T d x M) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2 := contDiff_snd.comp contDiff_snd
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub
    (contDiff_const.mul contDiff_fst)))).smul ((hx.comp h1).add ((hM.comp h1).clm_apply h2))

lemma injective_fderiv_kap (T d : ℝ) (hT : T ≠ 0) {x : ℝ → V 1} {M : ℝ → ℂ →L[ℝ] V 1}
    (hx : ContDiff ℝ ∞ x) (hM : ContDiff ℝ ∞ M) (t : ℝ)
    (hind : ∀ (p q : ℝ) (b : ℂ), p • x t + q • deriv x t + M t b = 0 → p = 0 ∧ q = 0 ∧ b = 0) :
    Function.Injective (fderiv ℝ (kap T d x M) (0, t, 0)) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ))
      (0, t, 0) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
      ((0, t, 0) : ℝ × ℝ × ℂ) := (hasFDerivAt_fst).comp _ hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
      ((0, t, 0) : ℝ × ℝ × ℂ) := (hasFDerivAt_snd).comp _ hasFDerivAt_snd
  have hxd : HasDerivAt x (deriv x t) t := (hx.differentiable (by simp) t).hasDerivAt
  have hMd : HasDerivAt M (deriv M t) t := (hM.differentiable (by simp) t).hasDerivAt
  have e1 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => Real.exp (2 * (d - T * q.1))) _ (0, t, 0) :=
    (((h1.const_mul T).const_sub d).const_mul 2).exp
  have e2 := hxd.hasFDerivAt.comp ((0, t, 0) : ℝ × ℝ × ℂ) h2
  have e3 := (hMd.hasFDerivAt.comp ((0, t, 0) : ℝ × ℝ × ℂ) h2).clm_apply h3
  have e := e1.smul (e2.add e3)
  have hfd : fderiv ℝ (kap T d x M) (0, t, 0) = _ := HasFDerivAt.fderiv e
  rw [hfd]
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨σ, τ, β⟩ h
  have hE : (Real.exp (2 * d)) ≠ 0 := (Real.exp_pos _).ne'
  have h' : Real.exp (2 * d) • ((-(2 * T) * σ) • x t + τ • deriv x t + M t β) = 0 := by
    rw [← h]
    simp [smul_smul, smul_add]
    ring_nf
  obtain ⟨hp, hq, hb⟩ := hind _ _ _ ((smul_eq_zero.1 h').resolve_left hE)
  have hσ : σ = 0 := by
    rcases mul_eq_zero.1 hp with h | h
    · exact absurd h (by simpa using hT)
    · exact h
  rw [hσ, hq, hb]; rfl

end TUBE

open TUBE

theorem exists_symplCoord_model_of_expDecay_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (x : ℝ → V 1) (hx : ContDiff ℝ ∞ x)
    (hxp : Function.Periodic x 1) (M : ℝ → ℂ →L[ℝ] V 1) (hM : ContDiff ℝ ∞ M)
    (hMp : Function.Periodic M 1)
    (hind : ∀ (t p q : ℝ) (β : ℂ), p • x t + q • deriv x t + M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0)
    (α : ℝ × ℝ → ℝ) (W : ℝ × ℝ → V 1) (L : ℝ × ℝ → ℂ →L[ℝ] V 1)
    (hα : ExpDecayCInfty α b) (hW : ExpDecayCInfty (fun p : ℝ × ℝ => W p - x p.2) b)
    (hL : ExpDecayCInfty (fun p : ℝ × ℝ => L p - M p.2) b) :
    ∃ (c : ℝ) (Ψ₀ : ℝ × ℂ → ℝ × V 1), 0 < c ∧ ContDiff ℝ ∞ Ψ₀ ∧
      (∀ t : ℝ, ∀ β : ℂ, Ψ₀ (t + 1, β) = Ψ₀ (t, β)) ∧
      (∀ t : ℝ, ∀ β ∈ closedBall (0 : ℂ) c,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ =>
          ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)) (0, t, β))) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ =>
          symplCoord H (Real.exp (2 * (d - T * q.1)) •
            (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) -
            (((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1))) (s, t, β)‖ < ε) ∧
      ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        Real.exp (2 * α (s, t)) • W (s, t) + L (s, t) β ≠ 0 ∧
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ => Real.exp (2 * (d - T * q.1)) •
          (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) (s, t, β)) := by
  -- the model map `m`
  set m : ℝ × ℂ → V 1 := fun q => x q.1 + M q.1 q.2 with hm
  have hms : ContDiff ℝ ∞ m := (hx.comp contDiff_fst).add
    ((hM.comp contDiff_fst).clm_apply contDiff_snd)
  have hmp : ∀ t β, m (t + 1, β) = m (t, β) := fun t β => by simp only [hm, hxp t, hMp t]
  have hx0 : ∀ t, x t ≠ 0 := fun t h => by
    have := (hind t 1 0 0 (by simp [h])).1; norm_num at this
  obtain ⟨c₁, hc₁, hmne⟩ := exists_uniform_ball (fun q => m q ≠ 0)
    (isOpen_ne.preimage hms.continuous) (fun t β h => by rwa [hmp]) (fun t β h => by rwa [hmp] at h)
    (fun t => by simpa [hm] using hx0 t)
  -- the globally defined asymptotic model
  let B : ContDiffBump (0 : ℂ) := ⟨c₁ / 2, c₁, by positivity, by linarith⟩
  let ψ : ℂ → ℂ := fun β => B β • β
  have hψs : ContDiff ℝ ∞ ψ := B.contDiff.smul contDiff_id
  have hψn : ∀ β, ‖ψ β‖ ≤ c₁ := fun β => by
    rw [norm_smul, Real.norm_of_nonneg B.nonneg]
    rcases le_or_gt c₁ ‖β‖ with h | h
    · rw [B.zero_of_le_dist (by simpa [B] using h)]; simpa using hc₁.le
    · exact (mul_le_of_le_one_left (norm_nonneg _) B.le_one).trans h.le
  have hψe : ∀ β, ‖β‖ ≤ c₁ / 2 → ψ β = β := fun β h => by
    show B β • β = β
    rw [B.one_of_mem_closedBall (by simpa [B] using h), one_smul]
  set Ψ₀ : ℝ × ℂ → ℝ × V 1 := fun q => (d, 0) + symplCoord H (m (q.1, ψ q.2)) with hΨ₀
  have hΨs : ContDiff ℝ ∞ Ψ₀ := contDiff_const.add (contDiff_iff_contDiffAt.2 fun q =>
    ContDiffAt.comp (g := symplCoord H) (f := fun q : ℝ × ℂ => m (q.1, ψ q.2)) q
      (contDiffAt_symplCoord hH (hmne _ _ (hψn q.2))) (hms.comp (contDiff_fst.prodMk (hψs.comp contDiff_snd))).contDiffAt)
  have hΨp : ∀ t β, Ψ₀ (t + 1, β) = Ψ₀ (t, β) := fun t β => by simp only [hΨ₀, hmp]
  set μ : ℝ × ℝ × ℂ → ℝ × V 1 := fun q =>
    ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1) with hμ
  have hμs : ContDiff ℝ ∞ μ := ((contDiff_const.mul contDiff_fst).neg.prodMk contDiff_const).add
    (hΨs.comp contDiff_snd)
  have hμshift : ∀ (s t : ℝ) (β : ℂ), fderiv ℝ μ (s, t, β) = fderiv ℝ μ (0, t, β) := by
    intro s t β
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := μ) (x := ((0, t, β) : ℝ × ℝ × ℂ)) (s, 0, 0)
    rw [show (fun z => μ (z + (s, 0, 0))) = fun z => μ z + (-(T * s), 0) from funext fun z => by
      simp only [hμ, Prod.fst_add, Prod.snd_add, add_zero]
      ext <;> simp <;> ring, fderiv_add_const] at h
    simpa using h.symm
  have hμper : ∀ (t : ℝ) (β : ℂ), fderiv ℝ μ (0, t + 1, β) = fderiv ℝ μ (0, t, β) := by
    intro t β
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := μ) (x := ((0, t, β) : ℝ × ℝ × ℂ)) (0, 1, 0)
    rw [show (fun z => μ (z + (0, 1, 0))) = μ from funext fun z => by
      simp only [hμ, Prod.fst_add, Prod.snd_add, add_zero, hΨp]] at h
    simpa using h.symm
  -- injectivity at `β = 0`
  have hinj0 : ∀ t : ℝ, Function.Injective (fderiv ℝ μ (0, t, 0)) := by
    intro t
    have hes : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Real.exp (2 * p.1) • p.2) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul contDiff_snd
    have hev : (fun q => Real.exp (2 * (μ q).1) • (μ q).2) =ᶠ[𝓝 ((0, t, 0) : ℝ × ℝ × ℂ)]
        kap T d x M := by
      have hcont : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖ := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const
        (show ‖((0, t, 0) : ℝ × ℝ × ℂ).2.2‖ < c₁ / 2 by simpa using hc₁)] with q hq
      simp only [hμ, hΨ₀, hψe q.2.2 hq.le, kap]
      conv_rhs => rw [show x q.2.1 + M q.2.1 q.2.2 = m (q.2.1, q.2.2) from rfl,
        ← exp_smul_symplCoord H (m (q.2.1, q.2.2)), smul_smul, ← Real.exp_add]
      simp only [Prod.fst_add, Prod.snd_add, zero_add]
      congr 2; ring
    have hk := injective_fderiv_kap T d hT.ne' hx hM t (hind t)
    rw [← hev.fderiv_eq, fderiv_comp' (0, t, 0) (hes.differentiable (by simp) _)
      (hμs.differentiable (by simp) _)] at hk
    exact Function.Injective.of_comp hk
  obtain ⟨c₂, hc₂, hinj⟩ := exists_uniform_ball
    (fun q : ℝ × ℂ => Function.Injective (fderiv ℝ μ (0, q.1, q.2)))
    (ContinuousLinearMap.isOpen_injective.preimage
      ((hμs.continuous_fderiv (by simp)).comp (by fun_prop)))
    (fun t β h => by simpa only [hμper] using h) (fun t β h => by simpa only [hμper] using h) hinj0
  set c : ℝ := min (c₁ / 2) c₂ with hc
  have hcpos : 0 < c := lt_min (by positivity) hc₂
  have hcc₁ : c ≤ c₁ / 2 := min_le_left _ _
  -- the data on the end
  let E := ℝ × V 1 × (ℂ →L[ℝ] V 1) × ℂ
  let G₁ : E → V 1 := fun y => Real.exp (2 * y.1) • y.2.1 + y.2.2.1 y.2.2.2
  have hG₁ : ContDiff ℝ ∞ G₁ := by
    have a1 : ContDiff ℝ ∞ fun y : E => y.2.1 := contDiff_fst.comp contDiff_snd
    have a2 : ContDiff ℝ ∞ fun y : E => y.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have a3 : ContDiff ℝ ∞ fun y : E => y.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul a1).add
      (a2.clm_apply a3)
  let g : ℝ × ℂ → E := fun q => (0, x q.1, M q.1, q.2)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk ((hx.comp contDiff_fst).prodMk
    ((hM.comp contDiff_fst).prodMk contDiff_snd))
  have hgp : ∀ t β, g (t + 1, β) = g (t, β) := fun t β => by simp only [g, hxp t, hMp t]
  have hGg : ∀ q, G₁ (g q) = m q := fun q => by simp [G₁, g, hm]
  let f : ℝ × ℝ × ℂ → E := fun q => (α (q.1, q.2.1), W (q.1, q.2.1), L (q.1, q.2.1), q.2.2)
  have hfg : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => f q - g (q.2.1, q.2.2)) c₁ b := by
    have h := SMD.expDecayCInftyTube_prod (SMD.expDecayCInftyTube_of_expDecayCInfty hα c₁)
      (SMD.expDecayCInftyTube_prod (SMD.expDecayCInftyTube_of_expDecayCInfty hW c₁)
        (SMD.expDecayCInftyTube_prod (SMD.expDecayCInftyTube_of_expDecayCInfty hL c₁)
          (SMD.expDecayCInftyTube_zero (F := ℂ) c₁ b)))
    refine (show (fun q : ℝ × ℝ × ℂ => f q - g (q.2.1, q.2.2)) = _ from funext fun q => ?_) ▸ h
    show ((α (q.1, q.2.1), W (q.1, q.2.1), L (q.1, q.2.1), q.2.2) :
      ℝ × V 1 × (ℂ →L[ℝ] V 1) × ℂ) - (0, x q.2.1, M q.2.1, q.2.2) = _
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_self]
  set Y : ℝ × ℝ × ℂ → V 1 := fun q => G₁ (f q) with hY
  -- smoothness of `f` for large `s`
  obtain ⟨s₀, hs₀⟩ := hfg.1
  have hO : IsOpen (Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) c₁ : Set (ℝ × ℝ × ℂ)) :=
    isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)
  have hfs : ContDiffOn ℝ ∞ f (Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) c₁) := by
    have h := hs₀.add (hg.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℂ))).contDiffOn
    exact h.congr fun q _ => by simp
  have hYs : ∀ s > s₀, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c₁, ContDiffAt ℝ ∞ Y (s, t, β) :=
    fun s hs t β hβ => hG₁.contDiffAt.comp _ (hfs.contDiffAt (hO.mem_nhds ⟨hs, trivial, hβ⟩))
  -- `Y` is nonzero for large `s`
  have hYm := (expDecayCInftyTube_comp_sub G₁ univ isOpen_univ hG₁.contDiffOn c₁ b hc₁ hb g
    hg.contDiffOn hgp (fun _ _ _ => trivial) f hfg).2 0
  obtain ⟨r₀, hr₀, hr₀m⟩ : ∃ r₀ > 0, ∀ t β, ‖β‖ ≤ c₁ → r₀ ≤ ‖m (t, β)‖ := by
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) c₁) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨(0, 0), by simp [hc₁.le]⟩
      hms.continuous.norm.continuousOn
    refine ⟨‖m p‖, norm_pos_iff.2 (hmne p.1 p.2 (by simpa using hp.2)), fun t β hβ => ?_⟩
    have hper : Function.Periodic (fun t => m (t, β)) 1 := fun t => hmp t β
    obtain ⟨y, hy, hyt⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [show m (t, β) = m (y, β) from hyt]
    exact hmin ⟨Ico_subset_Icc_self hy, by simpa using hβ⟩
  -- exponentials are eventually small
  have hsmall : ∀ (C ε : ℝ), 0 < ε → ∃ S : ℝ, ∀ s ≥ S, C * Real.exp (-(b * s)) < ε := by
    intro C ε hε
    have ht : Tendsto (fun s : ℝ => C * Real.exp (-(b * s))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hb)).const_mul C
    rw [mul_zero] at ht
    exact eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  obtain ⟨C₀, s₁, hC₀⟩ := hYm
  obtain ⟨S₁, hS₁⟩ := hsmall C₀ r₀ hr₀
  set S₂ : ℝ := max (max s₁ S₁) (s₀ + 1)
  have hYne : ∀ s ≥ S₂, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c₁, Y (s, t, β) ≠ 0 := by
    intro s hs t β hβ h0
    have h1 := hC₀ s ((le_max_left _ _).trans ((le_max_left _ _).trans hs)) t β hβ
    have h2 := hS₁ s ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
    rw [norm_iteratedFDeriv_zero] at h1
    have h3 : G₁ (f (s, t, β)) = 0 := h0
    rw [h3, hGg, zero_sub, norm_neg] at h1
    have h4 := hr₀m t β (mem_ball_zero_iff.1 hβ).le
    linarith
  -- comparison of the symplectization coordinates with the model
  have hdec := expDecayCInftyTube_comp_sub (fun y => symplCoord H (G₁ y)) {y | G₁ y ≠ 0}
    (isOpen_ne.preimage hG₁.continuous)
    (fun y hy => ((contDiffAt_symplCoord hH hy).comp y hG₁.contDiffAt).contDiffWithinAt)
    c₁ b hc₁ hb g hg.contDiffOn hgp (fun t β hβ => by
      show G₁ (g (t, β)) ≠ 0
      rw [hGg]; exact hmne t β (by simpa using hβ)) f hfg
  set F : ℝ × ℝ × ℂ → V 1 := fun q => Real.exp (2 * (d - T * q.1)) • Y q with hF
  have hcball : ∀ β ∈ ball (0 : ℂ) c, β ∈ ball (0 : ℂ) c₁ := fun β hβ =>
    ball_subset_ball (by linarith) hβ
  have hFev : ∀ s > S₂, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
      (fun q => symplCoord H (F q) - μ q) =ᶠ[𝓝 (s, t, β)]
        fun q => symplCoord H (G₁ (f q)) - symplCoord H (G₁ (g (q.2.1, q.2.2))) := by
    intro s hs t β hβ
    have hN : (Ioi S₂ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) c : Set (ℝ × ℝ × ℂ)) ∈ 𝓝 (s, t, β) :=
      (isOpen_Ioi.prod (isOpen_univ.prod isOpen_ball)).mem_nhds ⟨hs, trivial, hβ⟩
    filter_upwards [hN] with q hq
    have hq2 : ‖q.2.2‖ < c := by simpa using hq.2.2
    have hne := hYne q.1 (le_of_lt hq.1) q.2.1 q.2.2 (hcball _ hq.2.2)
    simp only [hF, hμ, hΨ₀, hψe q.2.2 (hq2.le.trans hcc₁), hGg]
    rw [symplCoord_exp_smul hH _ hne]
    simp only [hY]
    ext <;> simp <;> ring
  have hconv : ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
      ‖iteratedFDeriv ℝ k (fun q => symplCoord H (F q) - μ q) (s, t, β)‖ < ε := by
    intro k ε hε
    obtain ⟨C, s₂, hC⟩ := hdec.2 k
    obtain ⟨S₃, hS₃⟩ := hsmall C ε hε
    refine ⟨max (max s₂ S₃) (S₂ + 1), fun s hs t β hβ => ?_⟩
    have hs2 : S₂ < s := by linarith [le_max_right (max s₂ S₃) (S₂ + 1)]
    rw [((hFev s hs2 t β hβ).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    exact (hC s ((le_max_left _ _).trans ((le_max_left _ _).trans hs)) t β (hcball _ hβ)).trans_lt
      (hS₃ s ((le_max_right _ _).trans ((le_max_left _ _).trans hs)))
  refine ⟨c, Ψ₀, hcpos, hΨs, hΨp, fun t β hβ => hinj t β ?_, hconv, ?_⟩
  · exact (by simpa using hβ : ‖β‖ ≤ c).trans (min_le_right _ _)
  -- uniform injectivity
  have hKc : IsCompact ((fun q : ℝ × ℂ => fderiv ℝ μ (0, q.1, q.2)) ''
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) c)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      ((hμs.continuous_fderiv (by simp)).comp (by fun_prop))
  obtain ⟨δ, hδ, hδs⟩ := hKc.exists_thickening_subset_open ContinuousLinearMap.isOpen_injective (by
    rintro _ ⟨q, hq, rfl⟩
    exact hinj q.1 q.2 ((by simpa using hq.2 : ‖q.2‖ ≤ c).trans (min_le_right _ _)))
  obtain ⟨S₄, hS₄⟩ := hconv 1 δ hδ
  refine ⟨max S₄ (S₂ + 1), fun s hs t β hβ => ?_⟩
  have hs2 : S₂ < s := by linarith [le_max_right S₄ (S₂ + 1)]
  have hs0 : s₀ < s := by linarith [le_max_right (max s₁ S₁) (s₀ + 1)]
  have hne := hYne s hs2.le t β (hcball _ hβ)
  refine ⟨hne, ?_⟩
  have hFs : ContDiffAt ℝ ∞ F (s, t, β) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul contDiff_fst)))).contDiffAt.smul (hYs s hs0 t β (hcball _ hβ))
  have hFne : F (s, t, β) ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hne
  have hsF : DifferentiableAt ℝ (symplCoord H) (F (s, t, β)) :=
    (contDiffAt_symplCoord hH hFne).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F (s, t, β) := hFs.differentiableAt (by simp)
  have hcomp : fderiv ℝ (fun q => symplCoord H (F q)) (s, t, β) =
      (fderiv ℝ (symplCoord H) (F (s, t, β))).comp (fderiv ℝ F (s, t, β)) :=
    fderiv_comp' _ hsF hFd
  have h1 := hS₄ s ((le_max_left _ _).trans hs) t β hβ
  rw [norm_iteratedFDeriv_one] at h1
  have hinjF : Function.Injective (fderiv ℝ (fun q => symplCoord H (F q)) (s, t, β)) := by
    refine hδs (mem_thickening_iff.2 ?_)
    have hp : Function.Periodic (fun t => fderiv ℝ μ (0, t, β)) 1 := fun t => hμper t β
    obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ one_pos t
    refine ⟨_, ⟨(y, β), ⟨Ico_subset_Icc_self hy, ball_subset_closedBall hβ⟩, rfl⟩, ?_⟩
    show dist _ (fderiv ℝ μ (0, y, β)) < δ
    rw [← show fderiv ℝ μ (0, t, β) = fderiv ℝ μ (0, y, β) from hyt, ← hμshift s t β,
      dist_eq_norm]
    have e : fderiv ℝ (fun q => symplCoord H (F q) - μ q) (s, t, β) =
        fderiv ℝ (fun q => symplCoord H (F q)) (s, t, β) - fderiv ℝ μ (s, t, β) :=
      fderiv_fun_sub (f := fun q => symplCoord H (F q)) (hsF.comp _ hFd)
        (hμs.differentiable (by simp) _)
    rw [← e]; exact h1
  rw [hcomp] at hinjF
  exact Function.Injective.of_comp (f := fderiv ℝ (symplCoord H) (F (s, t, β))) hinjF

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (x : ℝ → V 1) (hx : ContDiff ℝ ∞ x)
    (hxp : Function.Periodic x 1) (M : ℝ → ℂ →L[ℝ] V 1) (hM : ContDiff ℝ ∞ M)
    (hMp : Function.Periodic M 1)
    (hind : ∀ (t p q : ℝ) (β : ℂ), p • x t + q • deriv x t + M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0)
    (α : ℝ × ℝ → ℝ) (W : ℝ × ℝ → V 1) (L : ℝ × ℝ → ℂ →L[ℝ] V 1)
    (hα : ExpDecayCInfty α b) (hW : ExpDecayCInfty (fun p : ℝ × ℝ => W p - x p.2) b)
    (hL : ExpDecayCInfty (fun p : ℝ × ℝ => L p - M p.2) b) :
    ∃ (c : ℝ) (Ψ₀ : ℝ × ℂ → ℝ × V 1), 0 < c ∧ ContDiff ℝ ∞ Ψ₀ ∧
      (∀ t : ℝ, ∀ β : ℂ, Ψ₀ (t + 1, β) = Ψ₀ (t, β)) ∧
      (∀ t : ℝ, ∀ β ∈ closedBall (0 : ℂ) c,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ =>
          ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)) (0, t, β))) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ =>
          symplCoord H (Real.exp (2 * (d - T * q.1)) •
            (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) -
            (((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1))) (s, t, β)‖ < ε) ∧
      ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        Real.exp (2 * α (s, t)) • W (s, t) + L (s, t) β ≠ 0 ∧
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ => Real.exp (2 * (d - T * q.1)) •
          (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) (s, t, β)) :=
  exists_symplCoord_model_of_expDecay_aux H hH T d b hT hb x hx hxp M hM hMp hind α W L hα hW hL

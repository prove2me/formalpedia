-- Prove2me | solution 1 for LeblSCV.CR.complexification_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:10:42.696342+00:00
-- url     : https://prove2.me/submissions/d17e5d77-751d-4e20-ad01-57afb59838a4

import Mathlib
import Definitions.hex_c6.hex_38.Def_LeblSCV_CR_IsRealAnalyticOn
import Theorems.hex_ab.hex_f5.Thm_LeblSCV_CR_eqOn_of_eqOn_diagonal
import Theorems.hex_71.hex_da.Thm_LeblSCV_CR_complexification_local

set_option autoImplicit false

open scoped Topology
open ComplexConjugate

namespace LeblSCV.CR.Cx315

variable {n : ℕ}

/-- coordinatewise conjugation. -/
def cj (u : Fin n → ℂ) : Fin n → ℂ := fun k => conj (u k)

lemma dist_cj (u v : Fin n → ℂ) : dist (cj u) (cj v) = dist u v := by
  simp only [dist_pi_def]
  congr 1
  refine Finset.sup_congr rfl (fun k _ => ?_)
  apply NNReal.eq
  simp only [coe_nndist, cj, Complex.dist_eq]
  rw [← map_sub, Complex.norm_conj]

lemma cj_cj (u : Fin n → ℂ) : cj (cj u) = u := by ext k; simp [cj]

/-- real coordinates of a point of `ℂⁿ`. -/
def rcY (z : Fin n → ℂ) : Fin n × Bool → ℝ := fun i => if i.2 then (z i.1).im else (z i.1).re

/-- inverse of `rcY`. -/
noncomputable def fromRC : (Fin n × Bool → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun l =>
    Complex.ofRealCLM ∘L ContinuousLinearMap.proj (l, false) +
      Complex.I • (Complex.ofRealCLM ∘L ContinuousLinearMap.proj (l, true))

lemma fromRC_rcY (z : Fin n → ℂ) : fromRC (rcY z) = z := by
  ext l; apply Complex.ext <;> simp [fromRC, rcY]

/-- `(z, ζ) ↦ ((z + ζ)/2, (z - ζ)/(2i))`, the complexified real coordinates. -/
noncomputable def Acx : ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin n × Bool → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    if i.2 then (1 / (2 * Complex.I)) • ((ContinuousLinearMap.proj i.1) ∘L
        ContinuousLinearMap.fst ℂ _ _ - (ContinuousLinearMap.proj i.1) ∘L
        ContinuousLinearMap.snd ℂ _ _)
    else (1 / 2 : ℂ) • ((ContinuousLinearMap.proj i.1) ∘L ContinuousLinearMap.fst ℂ _ _ +
        (ContinuousLinearMap.proj i.1) ∘L ContinuousLinearMap.snd ℂ _ _)

lemma Acx_diag (w : Fin n → ℂ) : Acx (w, cj w) = fun i => ((rcY w i : ℝ) : ℂ) := by
  ext ⟨l, b⟩
  cases b
  · simp only [Acx, rcY, Bool.false_eq_true, if_false, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, cj, smul_eq_mul]
    rw [Complex.add_conj]; push_cast; ring
  · simp only [Acx, rcY, if_true, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, cj, smul_eq_mul]
    rw [Complex.sub_conj]
    field_simp
    push_cast; ring

lemma dist_diag (w z : Fin n → ℂ) : dist (w, cj w) (z, cj z) = dist w z := by
  rw [Prod.dist_eq, dist_cj, max_self]

/-- the involution fixing the diagonal. -/
def tau (x : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) := (cj x.2, cj x.1)

lemma dist_tau (x : (Fin n → ℂ) × (Fin n → ℂ)) (z : Fin n → ℂ) :
    dist (tau x) (z, cj z) = dist x (z, cj z) := by
  obtain ⟨a, b⟩ := x
  simp only [tau, Prod.dist_eq]
  rw [show dist (cj b) z = dist b (cj z) by rw [← dist_cj, cj_cj], dist_cj, max_comm]

lemma local_data (U : Set (Fin n → ℂ)) (hU : IsOpen U) (f : (Fin n → ℂ) → ℂ)
    (hf : LeblSCV.CR.IsRealAnalyticOn U f) (z : Fin n → ℂ) (hz : z ∈ U) :
    ∃ r > 0, ∃ F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball (z, cj z) r) ∧
      Metric.ball z r ⊆ U ∧
      ∀ w : Fin n → ℂ, dist w z < r → F (w, cj w) = f w := by
  have ha : AnalyticAt ℝ (fun y => f (fromRC y)) (rcY z) := by
    have : AnalyticAt ℝ f (fromRC (rcY z)) := by rw [fromRC_rcY]; exact hf.2 z hz
    exact this.comp (fromRC.analyticAt _)
  obtain ⟨V, F, hVo, -, hzV, hF, hFR⟩ := LeblSCV.CR.complexification_local _ (rcY z) ha
  have hzV' : (z, cj z) ∈ Acx ⁻¹' V := by
    show Acx (z, cj z) ∈ V; rw [Acx_diag]; exact hzV
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.mp (hVo.preimage Acx.continuous) _ hzV'
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x => F (Acx x), ?_, ?_, ?_⟩
  · intro x hx
    exact (hF _ (hr₁V (Metric.ball_subset_ball (min_le_left _ _) hx))).comp (Acx.analyticAt x)
  · exact (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂U
  · intro w hw
    have hmem : (w, cj w) ∈ Metric.ball (z, cj z) r₁ := by
      rw [Metric.mem_ball, dist_diag]; exact lt_of_lt_of_le hw (min_le_left _ _)
    have h2 := hr₁V hmem
    simp only [Set.mem_preimage, Acx_diag] at h2
    show F (Acx (w, cj w)) = f w
    rw [Acx_diag, hFR _ h2, fromRC_rcY]

end LeblSCV.CR.Cx315

open LeblSCV.CR LeblSCV.CR.Cx315 in
theorem solution {n : ℕ} (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (hUc : IsConnected U) (f : (Fin n → ℂ) → ℂ) (hf : IsRealAnalyticOn U f) :
    ∃ V : Set ((Fin n → ℂ) × (Fin n → ℂ)), IsOpen V ∧ IsConnected V ∧
      {x : (Fin n → ℂ) × (Fin n → ℂ) | x.2 = (fun k => conj (x.1 k)) ∧ x.1 ∈ U} ⊆ V ∧
      ∃ F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F V ∧
        (∀ z ∈ U, F (z, fun k => conj (z k)) = f z) ∧
        ∀ G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ, DifferentiableOn ℂ G V →
          (∀ z ∈ U, G (z, fun k => conj (z k)) = f z) → Set.EqOn G F V := by
  classical
  have hloc := fun z (hz : z ∈ U) => local_data U hU f hf z hz
  choose r hr Fz hFz hrU hFzR using hloc
  let B : U → Set ((Fin n → ℂ) × (Fin n → ℂ)) := fun z => Metric.ball (z.1, cj z.1) (r z.1 z.2)
  set V := ⋃ z : U, B z with hV
  have hVo : IsOpen V := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hBV : ∀ z : U, B z ⊆ V := fun z => Set.subset_iUnion B z
  have hcenter : ∀ z : U, (z.1, cj z.1) ∈ B z := fun z => Metric.mem_ball_self (hr z.1 z.2)
  have hBdiag : ∀ (z : U) (w : Fin n → ℂ), (w, cj w) ∈ B z → dist w z.1 < r z.1 z.2 := by
    intro z w hw
    have : dist (w, cj w) (z.1, cj z.1) < r z.1 z.2 := hw
    rwa [dist_diag] at this
  -- a diagonal point `x` is `(x.1, cj x.1)`
  have hdiag_eq : ∀ x : (Fin n → ℂ) × (Fin n → ℂ), x.2 = (fun k => conj (x.1 k)) →
      x = (x.1, cj x.1) := fun x hx => Prod.ext rfl hx
  have hagree : ∀ (x y : U), Set.EqOn (Fz x.1 x.2) (Fz y.1 y.2) (B x ∩ B y) := by
    intro x y
    by_cases hne : (B x ∩ B y).Nonempty
    · obtain ⟨a, hax, hay⟩ := hne
      have hconv : Convex ℝ (B x ∩ B y) := (convex_ball _ _).inter (convex_ball _ _)
      have htau : ∀ c : U, a ∈ B c → tau a ∈ B c := by
        intro c hc; show dist _ _ < _; rw [dist_tau]; exact hc
      set m : Fin n → ℂ := (1/2 : ℝ) • a.1 + (1/2 : ℝ) • cj a.2 with hm
      have hmid : (m, cj m) = (1/2 : ℝ) • a + (1/2 : ℝ) • tau a := by
        obtain ⟨a1, a2⟩ := a
        ext k
        · simp [hm, tau]
        · simp only [hm, cj, tau, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
            map_add, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
          ring
      have hmB : (m, cj m) ∈ B x ∩ B y := by
        rw [hmid]
        exact hconv ⟨hax, hay⟩ ⟨htau x hax, htau y hay⟩ (by norm_num) (by norm_num)
          (by norm_num)
      refine LeblSCV.CR.eqOn_of_eqOn_diagonal (B x ∩ B y)
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        ⟨⟨_, hmB⟩, hconv.isPreconnected⟩ ⟨_, rfl, hmB⟩ _ _
        (fun z hz => (hFz x.1 x.2 z hz.1).differentiableAt.differentiableWithinAt)
        (fun z hz => (hFz y.1 y.2 z hz.2).differentiableAt.differentiableWithinAt) ?_
      rintro w ⟨hw, h1, h2⟩
      rw [hdiag_eq w hw] at h1 h2 ⊢
      rw [hFzR x.1 x.2 _ (hBdiag x _ h1), hFzR y.1 y.2 _ (hBdiag y _ h2)]
    · intro z hz; exact absurd ⟨z, hz⟩ hne
  have hcover : ∀ w ∈ V, ∃ z : U, w ∈ B z := fun w hw => Set.mem_iUnion.mp hw
  let F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ := fun w =>
    if h : w ∈ V then Fz (Classical.choose (hcover w h)).1 (Classical.choose (hcover w h)).2 w
    else 0
  have hFeq : ∀ (z : U), Set.EqOn F (Fz z.1 z.2) (B z) := by
    intro z w hw
    have hwV : w ∈ V := hBV z hw
    simp only [F, dif_pos hwV]
    exact hagree _ z ⟨Classical.choose_spec (hcover w hwV), hw⟩
  have hFd : DifferentiableOn ℂ F V := by
    intro w hw
    obtain ⟨z, hz⟩ := hcover w hw
    have h1 : F =ᶠ[𝓝 w] Fz z.1 z.2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv using hFeq z hv
    exact (h1.differentiableAt_iff.mpr (hFz z.1 z.2 w hz).differentiableAt).differentiableWithinAt
  have hDsub : {x : (Fin n → ℂ) × (Fin n → ℂ) | x.2 = (fun k => conj (x.1 k)) ∧ x.1 ∈ U} ⊆ V := by
    rintro x ⟨hx, hxU⟩
    rw [hdiag_eq x hx]
    exact hBV ⟨x.1, hxU⟩ (hcenter ⟨x.1, hxU⟩)
  have hFR : ∀ z ∈ U, F (z, fun k => conj (z k)) = f z := by
    intro z hz
    show F (z, cj z) = f z
    rw [hFeq ⟨z, hz⟩ (hcenter ⟨z, hz⟩)]
    exact hFzR z hz z (by simpa using hr z hz)
  have hVdiag : ∀ x ∈ {x : (Fin n → ℂ) × (Fin n → ℂ) | x.2 = fun k => conj (x.1 k)} ∩ V,
      x.1 ∈ U ∧ x = (x.1, cj x.1) := by
    rintro x ⟨hx, hxV⟩
    obtain ⟨z, hz⟩ := hcover x hxV
    rw [hdiag_eq x hx] at hz
    exact ⟨hrU z.1 z.2 (hBdiag z _ hz), hdiag_eq x hx⟩
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  set S := (fun z : Fin n → ℂ => (z, cj z)) '' U with hS
  have hSV : S ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩; exact hBV ⟨z, hz⟩ (hcenter ⟨z, hz⟩)
  have hSc : IsPreconnected S := by
    refine hUc.isPreconnected.image _ ?_
    refine (continuous_id.prodMk ?_).continuousOn
    exact continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
  have hVc : IsConnected V := by
    refine ⟨⟨_, hSV ⟨z₀, hz₀, rfl⟩⟩, ?_⟩
    refine isPreconnected_of_forall (z₀, cj z₀) (fun w hw => ?_)
    obtain ⟨z, hz⟩ := hcover w hw
    refine ⟨S ∪ B z, Set.union_subset hSV (hBV z), Or.inl ⟨z₀, hz₀, rfl⟩, Or.inr hz, ?_⟩
    exact hSc.union (z.1, cj z.1) ⟨z.1, z.2, rfl⟩ (hcenter z) (convex_ball _ _).isPreconnected
  refine ⟨V, hVo, hVc, hDsub, F, hFd, hFR, ?_⟩
  intro G hG hGR
  refine LeblSCV.CR.eqOn_of_eqOn_diagonal V hVo hVc ⟨(z₀, cj z₀), rfl, hSV ⟨z₀, hz₀, rfl⟩⟩
    G F hG hFd ?_
  intro x hx
  obtain ⟨hxU, hxe⟩ := hVdiag x hx
  rw [hxe]
  exact (hGR x.1 hxU).trans (hFR x.1 hxU).symm

-- Prove2me | solution 1 for MinDilationTree.Sublinear.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:18:58.127276+00:00
-- url     : https://prove2.me/submissions/bb770d71-6fd8-454b-b0b0-82bc705f5cf6

import Mathlib
import Definitions.hex_cd.hex_cd.Def_MinDilationTree_Sublinear_Supplement_Support
import Definitions.hex_ed.hex_d8.Def_MinDilationTree_Sublinear_Supplement_Polygon

section
set_option autoImplicit false

open Complex Set Metric

namespace MinDilationTree.Sublinear.Dev.Core

/-! ### Nonvanishing maps on ℂ and logarithms -/

theorem exists_lift (F : ℂ → ℂ) (hF : Continuous F) (h0 : ∀ z, F z ≠ 0) :
    ∃ H : ℂ → ℂ, Continuous H ∧ ∀ z, Complex.exp (H z) = F z := by
  have cov := Complex.isCoveringMapOn_exp
  let f : C(ℂ, ({0}ᶜ : Set ℂ)) := ⟨fun z => ⟨F z, h0 z⟩, by exact hF.subtype_mk _⟩
  have hcov : IsCoveringMap (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : ({0}ᶜ : Set ℂ))) :=
    Complex.isCoveringMap_exp
  have he : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : ({0}ᶜ : Set ℂ)))
      (Complex.log (F 0)) = f 0 := by
    apply Subtype.ext
    exact Complex.exp_log (h0 0)
  obtain ⟨H, ⟨_, hH⟩, _⟩ := hcov.existsUnique_continuousMap_lifts f 0 (Complex.log (F 0)) he
  refine ⟨H, H.continuous, fun z => ?_⟩
  have := congrFun hH z
  exact congrArg Subtype.val this

/-- A continuous function with `exp` identically one on a preconnected set is constant. -/
theorem const_of_exp_eq_one {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    (f : X → ℂ) (hf : ContinuousOn f s) (h : ∀ x ∈ s, Complex.exp (f x) = 1)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  have hk : ∀ x ∈ s, ∃ k : ℤ, f x = k * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.1 (h x hx)
  have hg : ContinuousOn (fun x => (f x).im / (2 * Real.pi)) s :=
    (Complex.continuous_im.comp_continuousOn hf).div_const _
  have hval : ∀ x ∈ s, ∀ k : ℤ, f x = k * (2 * Real.pi * I) → (f x).im / (2 * Real.pi) = k := by
    intro x _ k hk
    rw [hk]
    have : ((k : ℂ) * (2 * Real.pi * I)).im = k * (2 * Real.pi) := by
      simp [Complex.mul_im]
    rw [this]
    field_simp
  obtain ⟨ka, hka⟩ := hk a ha
  obtain ⟨kb, hkb⟩ := hk b hb
  have hab : ka = kb := by
    by_contra hne
    have him := hs.image _ hg
    have hoc := him.ordConnected
    have hA : (ka : ℝ) ∈ (fun x => (f x).im / (2 * Real.pi)) '' s := ⟨a, ha, hval a ha ka hka⟩
    have hB : (kb : ℝ) ∈ (fun x => (f x).im / (2 * Real.pi)) '' s := ⟨b, hb, hval b hb kb hkb⟩
    have key : ∀ m : ℤ, ((m : ℝ) + 1 / 2) ∈ Set.uIcc (ka : ℝ) kb → False := by
      intro m hm
      have := hoc.uIcc_subset hA hB hm
      obtain ⟨x, hx, hxm⟩ := this
      obtain ⟨k, hk'⟩ := hk x hx
      have e := hval x hx k hk'
      have e2 : (k : ℝ) = m + 1 / 2 := e.symm.trans hxm
      have e3 : (2 * k : ℤ) = 2 * m + 1 := by
        have : (2 * (k : ℝ)) = 2 * m + 1 := by rw [e2]; ring
        exact_mod_cast this
      omega
    rcases lt_or_gt_of_ne hne with h1 | h1
    · apply key ka
      have : (ka : ℝ) + 1 ≤ kb := by exact_mod_cast h1
      rw [Set.mem_uIcc]; left; constructor <;> linarith
    · apply key kb
      have : (kb : ℝ) + 1 ≤ ka := by exact_mod_cast h1
      rw [Set.mem_uIcc]; right; constructor <;> linarith
  rw [hka, hkb, hab]

/-- Eilenberg: if `x` lies in a bounded component of the complement of a compact set `K`,
then `z - x` has no continuous logarithm on `K`. -/
theorem no_log (K : Set ℂ) (hK : IsCompact K) (x : ℂ) (hx : x ∉ K)
    (hb : Bornology.IsBounded (connectedComponentIn Kᶜ x))
    (g : ℂ → ℂ) (hg : ContinuousOn g K) (he : ∀ z ∈ K, Complex.exp (g z) = z - x) : False := by
  classical
  set U := connectedComponentIn Kᶜ x with hU
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hfr : frontier U ⊆ K := by
    intro z hz
    by_contra hzK
    have hzo : IsOpen (connectedComponentIn Kᶜ z) := hK.isClosed.isOpen_compl.connectedComponentIn
    have hzm : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hzK
    have hzc : z ∈ closure U := frontier_subset_closure hz
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hzc _ hzo hzm
    have h1 := connectedComponentIn_eq hy1
    have h2 := connectedComponentIn_eq hy2
    have : z ∈ U := by
      have e : U = connectedComponentIn Kᶜ z := h2.trans h1.symm
      rw [e]; exact hzm
    exact hz.2 (hUo.interior_eq.symm ▸ this)
  -- extend g
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ) hK.isClosed
    ⟨K.restrict g, hg.restrict⟩
  have hGK : ∀ z ∈ K, G z = g z := by
    intro z hz
    exact DFunLike.congr_fun hG ⟨z, hz⟩
  set F : ℂ → ℂ := fun z => if z ∈ U then Complex.exp (G z) else z - x with hF
  have hFc : Continuous F := by
    apply continuous_if
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have := hfr hz'
      rw [hGK z this, he z this]
    · exact (Complex.continuous_exp.comp G.continuous).continuousOn
    · exact (continuous_id.sub continuous_const).continuousOn
  have hF0 : ∀ z, F z ≠ 0 := by
    intro z
    simp only [hF]
    split_ifs with h
    · exact Complex.exp_ne_zero _
    · intro h0
      rw [sub_eq_zero] at h0
      exact h (h0 ▸ hxU)
  obtain ⟨H, hHc, hH⟩ := exists_lift F hFc hF0
  obtain ⟨M, hM⟩ := hb.subset_closedBall x
  set N : ℝ := |M| + 1 with hN
  have hNpos : 0 < N := by positivity
  set c : ℝ → ℂ := fun t => x + N * Complex.exp (t * I) with hc
  have hcU : ∀ t, c t ∉ U := by
    intro t h
    have := hM h
    rw [mem_closedBall, dist_eq_norm] at this
    have e : ‖c t - x‖ = N := by
      simp [hc, Complex.norm_exp_ofReal_mul_I, abs_of_pos hNpos]
    rw [e] at this
    have := le_abs_self M
    linarith
  set d : ℝ → ℂ := fun t => H (c t) - (Real.log N + t * I) with hd
  have hdc : Continuous d := by
    have : Continuous c := by fun_prop
    exact (hHc.comp this).sub (by fun_prop)
  have hd1 : ∀ t, Complex.exp (d t) = 1 := by
    intro t
    simp only [hd]
    rw [Complex.exp_sub, hH, Complex.exp_add]
    simp only [hF, if_neg (hcU t)]
    rw [← Complex.ofReal_exp, Real.exp_log hNpos]
    have : c t - x = N * Complex.exp (t * I) := by simp [hc]
    rw [this, div_self]
    exact mul_ne_zero (by exact_mod_cast hNpos.ne') (Complex.exp_ne_zero _)
  have := const_of_exp_eq_one isPreconnected_univ d hdc.continuousOn (fun t _ => hd1 t)
    (a := 0) (b := 2 * Real.pi) (mem_univ _) (mem_univ _)
  have hper : c (2 * Real.pi) = c 0 := by
    simp [hc, Complex.exp_two_pi_mul_I]
  simp only [hd, hper] at this
  have h2 := congrArg Complex.im this
  simp at h2
  linarith [Real.pi_pos]

/-! ### Increments of the argument along segments -/

noncomputable def δ (x u v : ℂ) : ℂ := by
  classical
  exact if x ∈ segment ℝ u v then 0 else Complex.log ((v - x) / (u - x))

theorem ne_left_of_notMem {x u v : ℂ} (h : x ∉ segment ℝ u v) : u - x ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  exact h (h0 ▸ left_mem_segment ℝ u v)

theorem ne_right_of_notMem {x u v : ℂ} (h : x ∉ segment ℝ u v) : v - x ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  exact h (h0 ▸ right_mem_segment ℝ u v)

theorem ratio_mem_slitPlane {x u v : ℂ} (h : x ∉ segment ℝ u v) :
    (v - x) / (u - x) ∈ Complex.slitPlane := by
  have hu := ne_left_of_notMem h
  have hv := ne_right_of_notMem h
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set t : ℝ := ((v - x) / (u - x)).re with ht
  have htr : (v - x) / (u - x) = (t : ℂ) := Complex.ext (by simp [ht]) (by simpa using him)
  have hvx : v - x = t * (u - x) := by
    rw [← htr, div_mul_cancel₀ _ hu]
  apply h
  have h1t : 0 < 1 - t := by linarith
  refine ⟨(-t) / (1 - t), 1 / (1 - t), div_nonneg (by linarith) h1t.le,
    div_nonneg zero_le_one h1t.le, by field_simp; ring, ?_⟩
  have h1t' : (1 : ℂ) - t ≠ 0 := by
    have : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    simpa using this
  have hv' : v = x + t * (u - x) := by rw [← hvx]; ring
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  rw [hv']
  field_simp
  ring

theorem exp_δ {x u v : ℂ} (h : x ∉ segment ℝ u v) :
    Complex.exp (δ x u v) = (v - x) / (u - x) := by
  unfold δ
  rw [if_neg h, Complex.exp_log]
  exact div_ne_zero (ne_right_of_notMem h) (ne_left_of_notMem h)

theorem δ_antisymm (x u v : ℂ) : δ x v u = -δ x u v := by
  unfold δ
  rw [segment_symm ℝ v u]
  split_ifs with h
  · simp
  · have hs := ratio_mem_slitPlane h
    have : (u - x) / (v - x) = ((v - x) / (u - x))⁻¹ := (inv_div _ _).symm
    rw [this, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hs)]

theorem δ_self (x u : ℂ) : δ x u u = 0 := by
  have h := δ_antisymm x u u
  linear_combination h / 2

/-- Additivity of the increment at an interior point of a segment. -/
theorem δ_split {x u v m : ℂ} (h : x ∉ segment ℝ u v) (hm : m ∈ segment ℝ u v) :
    δ x u v = δ x u m + δ x m v := by
  rw [segment_eq_image_lineMap] at hm
  obtain ⟨t0, ht0, rfl⟩ := hm
  set p : ℝ → ℂ := fun t => AffineMap.lineMap u v t with hp
  have hpm : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ segment ℝ u v := by
    intro t ht
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have h1 : ∀ t ∈ Icc (0:ℝ) 1, x ∉ segment ℝ u (p t) := by
    intro t ht hc
    exact h ((convex_segment u v).segment_subset (left_mem_segment _ _ _) (hpm t ht) hc)
  have h2 : ∀ t ∈ Icc (0:ℝ) 1, x ∉ segment ℝ (p t) v := by
    intro t ht hc
    exact h ((convex_segment u v).segment_subset (hpm t ht) (right_mem_segment _ _ _) hc)
  have hpc : Continuous p := by
    rw [hp]; exact AffineMap.lineMap_continuous
  have hu : u - x ≠ 0 := ne_left_of_notMem h
  set f : ℝ → ℂ := fun t => Complex.log ((p t - x) / (u - x)) +
    Complex.log ((v - x) / (p t - x)) - Complex.log ((v - x) / (u - x)) with hf
  have hfc : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.add
    · apply ContinuousOn.clog
      · exact ((hpc.sub continuous_const).div_const _).continuousOn
      · intro t ht
        exact ratio_mem_slitPlane (h1 t ht)
    · apply ContinuousOn.clog
      · exact continuousOn_const.div (hpc.sub continuous_const).continuousOn
          (fun t ht => ne_left_of_notMem (h2 t ht))
      · intro t ht
        exact ratio_mem_slitPlane (h2 t ht)
  have hexp : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (f t) = 1 := by
    intro t ht
    have hpt : p t - x ≠ 0 := ne_left_of_notMem (h2 t ht)
    have hv : v - x ≠ 0 := ne_right_of_notMem h
    simp only [hf]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (div_ne_zero hpt hu),
      Complex.exp_log (div_ne_zero hv hpt), Complex.exp_log (div_ne_zero hv hu)]
    field_simp
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have := const_of_exp_eq_one isPreconnected_Icc f hfc hexp ht0 h00
  have hf0 : f 0 = 0 := by
    have : p 0 = u := by simp [hp]
    simp only [hf, this, div_self hu, Complex.log_one]
    ring
  rw [hf0] at this
  have e : AffineMap.lineMap u v t0 = p t0 := rfl
  rw [e]
  unfold δ
  rw [if_neg h, if_neg (h1 t0 ht0), if_neg (h2 t0 ht0)]
  simp only [hf] at this
  linear_combination -this

/-! ### The increment on a disk that misses `x` -/

theorem disk_notMem {x c u v : ℂ} {ρ : ℝ} (hρ : ρ < ‖x - c‖) (hu : ‖u - c‖ ≤ ρ)
    (hv : ‖v - c‖ ≤ ρ) : x ∉ segment ℝ u v := by
  intro h
  have : segment ℝ u v ⊆ closedBall c ρ :=
    (convex_closedBall c ρ).segment_subset (by rwa [mem_closedBall, dist_eq_norm])
      (by rwa [mem_closedBall, dist_eq_norm])
  have := this h
  rw [mem_closedBall, dist_eq_norm] at this
  linarith

noncomputable def lam (x c z : ℂ) : ℂ := Complex.log ((z - x) / (c - x))

theorem disk_re {x c u : ℂ} {ρ : ℝ} (hρ : ρ < ‖x - c‖) (hu : ‖u - c‖ ≤ ρ) :
    0 < ((u - x) / (c - x)).re := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hu
  have hc : c - x ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hρ
    linarith
  have e : (u - x) / (c - x) = 1 + (u - c) / (c - x) := by
    field_simp
    ring
  have hn : ‖(u - c) / (c - x)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hc), norm_sub_rev c x]
    linarith
  have := (abs_le.1 (Complex.abs_re_le_norm ((u - c) / (c - x)))).1
  rw [e, Complex.add_re, Complex.one_re]
  linarith

theorem δ_disk {x c u v : ℂ} {ρ : ℝ} (hρ : ρ < ‖x - c‖) (hu : ‖u - c‖ ≤ ρ)
    (hv : ‖v - c‖ ≤ ρ) : δ x u v = lam x c v - lam x c u := by
  have hn := disk_notMem hρ hu hv
  have hc : c - x ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hρ
    have := le_trans (norm_nonneg _) hu
    linarith
  have hux := ne_left_of_notMem hn
  have hvx := ne_right_of_notMem hn
  have ru := disk_re hρ hu
  have rv := disk_re hρ hv
  set α := (u - x) / (c - x) with hα
  set β := (v - x) / (c - x) with hβ
  have hα0 : α ≠ 0 := div_ne_zero hux hc
  have hβ0 : β ≠ 0 := div_ne_zero hvx hc
  have aα : |α.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ru)
  have aβ : |β.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl rv)
  unfold δ lam
  rw [if_neg hn, ← hα, ← hβ]
  have e : (v - x) / (u - x) = β / α := by
    rw [hα, hβ]; field_simp
  rw [e]
  have key : Complex.exp (Complex.log β - Complex.log α) = β / α := by
    rw [Complex.exp_sub, Complex.exp_log hβ0, Complex.exp_log hα0]
  rw [← key, Complex.log_exp]
  · rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    have h1 := abs_lt.1 aα
    have h2 := abs_lt.1 aβ
    linarith
  · rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    have h1 := abs_lt.1 aα
    have h2 := abs_lt.1 aβ
    linarith

/-! ### Sums of increments along walks of a graph -/

section Walks

variable {V : Type*} (G : SimpleGraph V)

def wsum (f : V → V → ℂ) : ∀ {u v : V}, G.Walk u v → ℂ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ w => f u v + wsum f w

noncomputable def wlen (q : V → ℂ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ w => ‖q u - q v‖ + wlen q w

theorem wlen_nonneg (q : V → ℂ) {u v : V} (w : G.Walk u v) : 0 ≤ wlen G q w := by
  induction w with
  | nil => simp [wlen]
  | cons h w ih =>
    simp only [wlen]
    have := norm_nonneg (q ‹_› - q ‹_›)
    positivity

theorem norm_le_wlen (q : V → ℂ) {u v : V} (w : G.Walk u v) : ‖q u - q v‖ ≤ wlen G q w := by
  induction w with
  | nil => simp [wlen]
  | @cons a b c h w ih =>
    simp only [wlen]
    calc ‖q a - q c‖ ≤ ‖q a - q b‖ + ‖q b - q c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith

variable {G}

theorem wsum_concat (f : V → V → ℂ) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    wsum G f (p.concat h) = wsum G f p + f v w := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat_nil, wsum]
  | cons h' p ih =>
    simp only [SimpleGraph.Walk.concat_cons, wsum]
    rw [ih]; ring

/-- Potentials exist on a tree for antisymmetric edge functions. -/
theorem exists_potential (hG : G.IsTree) (f : V → V → ℂ) (hf : ∀ u v, f v u = -f u v) :
    ∃ Φ : V → ℂ, ∀ {u v : V} (w : G.Walk u v), wsum G f w = Φ v - Φ u := by
  classical
  obtain ⟨root⟩ := hG.connected.nonempty
  have hu := hG.existsUnique_path
  choose P hP hPu using fun v => hu root v
  refine ⟨fun v => wsum G f (P v), ?_⟩
  have hadj : ∀ u v, G.Adj u v → f u v = wsum G f (P v) - wsum G f (P u) := by
    intro u v h
    by_cases hv : v ∈ (P u).support
    · have hu' : u ∉ (P v).support := by
        have hpt : P v = (P u).takeUntil v hv := (hPu v _ ((hP u).takeUntil hv)).symm
        rw [hpt]
        exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil (hP u) hv h.ne
      have : (P v).concat h.symm = P u :=
        hPu u _ (SimpleGraph.Walk.IsPath.concat (hP v) hu' h.symm)
      rw [← this, wsum_concat, hf u v]
      ring
    · have : (P u).concat h = P v :=
        hPu v _ (SimpleGraph.Walk.IsPath.concat (hP u) hv h)
      rw [← this, wsum_concat]
      ring
  intro u v w
  induction w with
  | nil => simp [wsum]
  | @cons a b c h w ih =>
    simp only [wsum]
    rw [ih, hadj a b h]
    ring

/-- A short walk between two points far from `x` does not wind around `x`. -/
theorem short_walk (x : ℂ) (q : V → ℂ) {a b : V} (w : G.Walk a b) (R : ℝ)
    (ha : R ≤ ‖q a - x‖) (hb : R ≤ ‖q b - x‖) (hlen : wlen G q w < 2 * R) :
    x ∉ segment ℝ (q a) (q b) ∧
      wsum G (fun u v => δ x (q u) (q v)) w = δ x (q a) (q b) := by
  set L := wlen G q w with hL
  set ρ := L / 2 with hρ
  have hL0 : 0 ≤ L := wlen_nonneg G q w
  have hρR : ρ < R := by rw [hρ]; linarith
  have hρa : ρ < ‖x - q a‖ := by rw [norm_sub_rev]; linarith
  have hρb : ρ < ‖x - q b‖ := by rw [norm_sub_rev]; linarith
  have hab : ‖q a - q b‖ ≤ L := norm_le_wlen G q w
  set c : ℂ := (1/2 : ℝ) • q a + (1/2 : ℝ) • q b with hc
  have hcab : c ∈ segment ℝ (q a) (q b) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hca : ‖c - q a‖ ≤ ρ := by
    have : c - q a = (1/2 : ℝ) • (q b - q a) := by rw [hc]; module
    rw [this, norm_smul, norm_sub_rev, hρ]
    norm_num
    linarith
  have hcb : ‖c - q b‖ ≤ ρ := by
    have : c - q b = (1/2 : ℝ) • (q a - q b) := by rw [hc]; module
    rw [this, norm_smul, hρ]
    norm_num
    linarith
  have haa : ‖q a - q a‖ ≤ ρ := by simp [hρ]; linarith
  have hbb : ‖q b - q b‖ ≤ ρ := by simp [hρ]; linarith
  have hseg : x ∉ segment ℝ (q a) (q b) := by
    intro h
    have hsub : segment ℝ (q a) (q b) ⊆ segment ℝ (q a) c ∪ segment ℝ c (q b) := by
      intro z hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rcases le_total t (1/2) with h' | h'
      · left
        rw [segment_eq_image_lineMap]
        refine ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        simp only [AffineMap.lineMap_apply_module, hc]
        module
      · right
        rw [segment_eq_image_lineMap]
        refine ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        simp only [AffineMap.lineMap_apply_module, hc]
        module
    rcases hsub h with h1 | h1
    · exact disk_notMem hρa haa hca h1
    · exact disk_notMem hρb hcb hbb h1
  refine ⟨hseg, ?_⟩
  -- the second half: the walk stays in the disk around `b`
  have phase2 : ∀ {u e : V} (w' : G.Walk u e), e = b → wlen G q w' ≤ ρ →
      ‖q u - q b‖ ≤ ρ ∧
      wsum G (fun u v => δ x (q u) (q v)) w' = lam x (q b) (q e) - lam x (q b) (q u) := by
    intro u e w'
    induction w' with
    | nil => intro he _; subst he; exact ⟨hbb, by simp [wsum]⟩
    | @cons u v e h w' ih =>
      intro he hl
      simp only [wlen] at hl
      have h1 := wlen_nonneg G q w'
      have h2 := norm_nonneg (q u - q v)
      obtain ⟨i1, i2⟩ := ih he (by linarith)
      have i3 : ‖q u - q b‖ ≤ ρ := by
        have := norm_le_wlen G q (SimpleGraph.Walk.cons h w')
        simp only [wlen] at this
        rw [← he]; linarith
      refine ⟨i3, ?_⟩
      simp only [wsum]
      rw [i2, δ_disk hρb i3 i1]
      ring
  have phase1 : ∀ {u f : V} (w' : G.Walk u f), f = b → ρ < wlen G q w' → wlen G q w' ≤ L →
      ‖q u - q a‖ ≤ L - wlen G q w' →
      ∃ m : ℂ, ‖m - q a‖ ≤ ρ ∧ ‖m - q b‖ ≤ ρ ∧
        wsum G (fun u v => δ x (q u) (q v)) w' =
          (lam x (q a) m - lam x (q a) (q u)) + (lam x (q b) (q f) - lam x (q b) m) := by
    intro u f w'
    induction w' with
    | nil =>
      intro _ h _ _
      simp only [wlen] at h
      rw [hρ] at h
      linarith
    | @cons u v f h w' ih =>
      intro he hl hlL hua
      simp only [wlen] at hl hlL hua
      have h1 := wlen_nonneg G q w'
      have h2 := norm_nonneg (q u - q v)
      have hua' : ‖q u - q a‖ ≤ ρ := by rw [hρ] at hl ⊢; linarith
      have hva : ‖q v - q a‖ ≤ L - wlen G q w' := by
        have := norm_sub_le_norm_sub_add_norm_sub (q v) (q u) (q a)
        rw [norm_sub_rev (q v) (q u)] at this
        linarith
      by_cases hcase : ρ < wlen G q w'
      · obtain ⟨m, m1, m2, m3⟩ := ih he hcase (by linarith) hva
        have hva' : ‖q v - q a‖ ≤ ρ := by rw [hρ] at hcase ⊢; linarith
        refine ⟨m, m1, m2, ?_⟩
        simp only [wsum]
        rw [m3, δ_disk hρa hua' hva']
        ring
      · push Not at hcase
        obtain ⟨vb, hsum⟩ := phase2 w' he hcase
        -- split the edge `u v`
        set e := ‖q u - q v‖ with hedef
        set s := ρ - wlen G q w' with hs
        have hs0 : 0 ≤ s := by linarith
        have hse : s < e := by linarith
        have he0 : 0 < e := lt_of_le_of_lt hs0 hse
        set t : ℝ := s / e with ht
        have ht0 : 0 ≤ t := div_nonneg hs0 he0.le
        have ht1 : t ≤ 1 := (div_le_one he0).2 hse.le
        set m : ℂ := AffineMap.lineMap (q v) (q u) t with hm
        have hmseg : m ∈ segment ℝ (q u) (q v) := by
          rw [segment_symm, segment_eq_image_lineMap]
          exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hte : t * e = s := div_mul_cancel₀ _ he0.ne'
        have hmv : ‖m - q v‖ = s := by
          have : m - q v = t • (q u - q v) := by
            rw [hm, AffineMap.lineMap_apply_module]; module
          rw [this, norm_smul, Real.norm_of_nonneg ht0, ← hedef, hte]
        have hmu : ‖m - q u‖ = e - s := by
          have : m - q u = (1 - t) • (q v - q u) := by
            rw [hm, AffineMap.lineMap_apply_module]; module
          rw [this, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev, ← hedef]
          rw [sub_mul, one_mul, hte]
        clear_value t
        have mb : ‖m - q b‖ ≤ ρ := by
          have h3 := norm_sub_le_norm_sub_add_norm_sub m (q v) (q b)
          have h4 := norm_le_wlen G q w'
          rw [show q f = q b by rw [he]] at h4
          linarith
        have ma : ‖m - q a‖ ≤ ρ := by
          have h3 := norm_sub_le_norm_sub_add_norm_sub m (q u) (q a)
          rw [hρ] at hs ⊢
          linarith
        refine ⟨m, ma, mb, ?_⟩
        have hxuv : x ∉ segment ℝ (q u) (q v) := by
          intro hx
          have hsub : segment ℝ (q u) (q v) ⊆ segment ℝ (q u) m ∪ segment ℝ m (q v) := by
            intro z hz
            rw [segment_symm, segment_eq_image_lineMap] at hz
            obtain ⟨r, hr, rfl⟩ := hz
            rcases le_total r t with h' | h'
            · right
              rw [segment_symm, segment_eq_image_lineMap]
              rcases ht0.eq_or_lt with h0 | h0
              · have : r = 0 := le_antisymm (h0 ▸ h') hr.1
                refine ⟨0, by simp, by simp [this]⟩
              · refine ⟨r / t, ⟨div_nonneg hr.1 h0.le, (div_le_one h0).2 h'⟩, ?_⟩
                have hr' : r / t * t = r := div_mul_cancel₀ _ h0.ne'
                simp only [hm, AffineMap.lineMap_apply_module]
                have := h0.ne'
                match_scalars <;> field_simp <;> ring
            · left
              rw [segment_symm, segment_eq_image_lineMap]
              rcases ht1.eq_or_lt with h0 | h0
              · have : r = 1 := le_antisymm hr.2 (h0 ▸ h')
                refine ⟨1, by simp, by simp [this]⟩
              · have h0' : 0 < 1 - t := by linarith
                refine ⟨(r - t) / (1 - t), ⟨div_nonneg (by linarith) h0'.le,
                  (div_le_one h0').2 (by linarith [hr.2])⟩, ?_⟩
                have hr' : (r - t) / (1 - t) * (1 - t) = r - t := div_mul_cancel₀ _ h0'.ne'
                simp only [hm, AffineMap.lineMap_apply_module]
                have := h0'.ne'
                match_scalars <;> field_simp <;> ring
          rcases hsub hx with h5 | h5
          · exact disk_notMem hρa hua' ma h5
          · exact disk_notMem hρb mb vb h5
        simp only [wsum]
        rw [hsum, δ_split hxuv hmseg, δ_disk hρa hua' ma, δ_disk hρb mb vb]
        ring
  rcases hL0.eq_or_lt with h0 | h0
  · have hqab : q a = q b := by
      rw [← h0] at hab
      have := norm_le_zero_iff.1 hab
      exact sub_eq_zero.1 this
    have := (phase2 w rfl (by rw [← hL, hρ, ← h0]; norm_num)).2
    rw [this, hqab, δ_self]
    ring
  · obtain ⟨m, m1, m2, m3⟩ := phase1 w rfl (by rw [← hL, hρ]; linarith) (le_of_eq hL.symm)
      (by rw [← hL]; simp)
    rw [m3]
    rw [δ_split hseg hcab, δ_disk hρa haa hca, δ_disk hρb hcb hbb]
    have e1 := δ_disk hρa m1 hca
    have e2 := δ_disk hρb m2 hcb
    linear_combination e1 - e2

end Walks

/-! ### The main lemma: a plane graph whose bounded faces cover a disk -/

theorem main {n : ℕ} (q : Fin n → ℂ) (hq : Function.Injective q)
    (V : Set (Fin n)) (H : SimpleGraph (Fin n)) (hHV : ∀ a b, H.Adj a b → a ∈ V ∧ b ∈ V)
    (hplane : ∀ a b c d, H.Adj a b → H.Adj c d → s(a, b) ≠ s(c, d) →
      ∀ z, z ∈ segment ℝ (q a) (q b) → z ∈ segment ℝ (q c) (q d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = q v)
    (hvert : ∀ a ∈ V, ∀ c d, H.Adj c d → q a ∈ segment ℝ (q c) (q d) → a = c ∨ a = d)
    (K : Set ℂ) (hK : K = q '' V ∪ {z | ∃ a b, H.Adj a b ∧ z ∈ segment ℝ (q a) (q b)})
    (x : ℂ) (R : ℝ) (hR : 0 < R)
    (hfill : ∀ z ∈ closedBall x R, z ∉ K → Bornology.IsBounded (connectedComponentIn Kᶜ z))
    (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (hshort : ∀ a b, H.Adj a b → ∃ w : T.Walk a b, wlen T q w < 2 * R) : False := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_potential hT (fun u v => δ x (q u) (q v))
    (fun u v => δ_antisymm x (q u) (q v))
  set O : Set (Fin n) := {a | a ∈ V ∧ R ≤ ‖q a - x‖} with hO
  -- loops of short walks do not wind
  have hloop : ∀ a b, H.Adj a b → a ∈ O → b ∈ O →
      x ∉ segment ℝ (q a) (q b) ∧ δ x (q a) (q b) = Φ b - Φ a := by
    intro a b h ha hb
    obtain ⟨w, hw⟩ := hshort a b h
    obtain ⟨h1, h2⟩ := short_walk x q w R ha.2 hb.2 hw
    exact ⟨h1, h2.symm.trans (hΦ w)⟩
  set c : ℂ → ℂ := fun z => z - (⌊z.im / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * I) with hc
  have hcper : ∀ (z : ℂ) (k : ℤ), c (z + k * (2 * Real.pi * I)) = c z := by
    intro z k
    have him : (z + k * (2 * Real.pi * I)).im / (2 * Real.pi) = z.im / (2 * Real.pi) + k := by
      have : (z + k * (2 * Real.pi * I)).im = z.im + k * (2 * Real.pi) := by
        simp [Complex.mul_im]
      rw [this]; field_simp
    simp only [hc]
    rw [him, Int.floor_add_intCast]
    push_cast; ring
  set Λ : Fin n → ℂ := fun a => Φ a - c (Φ a - Complex.log (q a - x)) with hΛ
  have hqx : ∀ a ∈ O, q a - x ≠ 0 := by
    intro a ha h
    have := ha.2
    rw [h, norm_zero] at this
    linarith
  have hΛexp : ∀ a ∈ O, Complex.exp (Λ a) = q a - x := by
    intro a ha
    have e : Λ a = Complex.log (q a - x) +
        (⌊(Φ a - Complex.log (q a - x)).im / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * I) := by
      simp only [hΛ, hc]; ring
    rw [e, Complex.exp_add, Complex.exp_log (hqx a ha), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hΛedge : ∀ a b, H.Adj a b → a ∈ O → b ∈ O → Λ b = Λ a + δ x (q a) (q b) := by
    intro a b h ha hb
    obtain ⟨h1, h2⟩ := hloop a b h ha hb
    have : Complex.exp ((Φ b - Complex.log (q b - x)) - (Φ a - Complex.log (q a - x))) = 1 := by
      have e : (Φ b - Complex.log (q b - x)) - (Φ a - Complex.log (q a - x)) =
          δ x (q a) (q b) - Complex.log (q b - x) + Complex.log (q a - x) := by
        rw [h2]; ring
      rw [e, Complex.exp_add, Complex.exp_sub, exp_δ h1, Complex.exp_log (hqx a ha),
        Complex.exp_log (hqx b hb)]
      have := hqx a ha
      have := hqx b hb
      field_simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 this
    have : c (Φ b - Complex.log (q b - x)) = c (Φ a - Complex.log (q a - x)) := by
      have e : Φ b - Complex.log (q b - x) =
          (Φ a - Complex.log (q a - x)) + k * (2 * Real.pi * I) := by
        linear_combination hk
      rw [e, hcper]
    simp only [hΛ]
    rw [this, h2]
    ring
  set B : Set ℂ := ball x R with hB
  have houtB : ∀ z, z ∉ B ↔ R ≤ ‖z - x‖ := by
    intro z
    rw [hB, mem_ball, dist_eq_norm, not_lt]
  set K' : Set ℂ := K ∩ Bᶜ with hK'
  set J := {e : Fin n × Fin n // H.Adj e.1 e.2 ∧ e.1 ∈ O} ⊕ {a : Fin n // a ∈ O} with hJ
  set P : J → Set ℂ := fun j => match j with
    | .inl e => segment ℝ (q e.1.1) (q e.1.2) ∩ Bᶜ
    | .inr a => {q a.1} with hP
  set f : J → ℂ → ℂ := fun j z => match j with
    | .inl e => Λ e.1.1 + δ x (q e.1.1) z
    | .inr a => Λ a.1 with hf
  -- the segment from the base point to a point of the piece misses `x`
  have hmiss : ∀ a b, H.Adj a b → a ∈ O → ∀ z ∈ segment ℝ (q a) (q b), z ∉ B →
      x ∉ segment ℝ (q a) z := by
    intro a b h ha z hz hzB hx
    by_cases hb : b ∈ O
    · have := (hloop a b h ha hb).1
      exact this ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hz hx)
    · have hbB : q b ∈ B := by
        by_contra hc'
        exact hb ⟨(hHV a b h).2, (houtB _).1 hc'⟩
      have hxB : x ∈ B := by rw [hB]; exact mem_ball_self hR
      -- `z` lies between `x` and `q b`
      apply hzB
      have hzxb : z ∈ segment ℝ x (q b) := by
        have h1 : Wbtw ℝ (q a) z (q b) := mem_segment_iff_wbtw.1 hz
        have h2 : Wbtw ℝ (q a) x z := mem_segment_iff_wbtw.1 hx
        exact mem_segment_iff_wbtw.2 (h1.trans_left_right h2)
      exact (convex_ball x R).segment_subset hxB hbB hzxb
  have hcov : K' = ⋃ j, P j := by
    apply subset_antisymm
    · rintro z ⟨hzK, hzB⟩
      rw [hK] at hzK
      rw [mem_iUnion]
      rcases hzK with ⟨a, haV, rfl⟩ | ⟨a, b, hab, hz⟩
      · exact ⟨.inr ⟨a, haV, (houtB _).1 hzB⟩, rfl⟩
      · by_cases ha : a ∈ O
        · exact ⟨.inl ⟨(a, b), hab, ha⟩, hz, hzB⟩
        · by_cases hb : b ∈ O
          · refine ⟨.inl ⟨(b, a), hab.symm, hb⟩, ?_, hzB⟩
            rw [segment_symm]; exact hz
          · exfalso
            have haB : q a ∈ B := by
              by_contra h'
              exact ha ⟨(hHV a b hab).1, (houtB _).1 h'⟩
            have hbB : q b ∈ B := by
              by_contra h'
              exact hb ⟨(hHV a b hab).2, (houtB _).1 h'⟩
            exact hzB ((convex_ball x R).segment_subset haB hbB hz)
    · apply iUnion_subset
      rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩) z hz
      · refine ⟨?_, hz.2⟩
        rw [hK]
        exact Or.inr ⟨a, b, hab, hz.1⟩
      · have : z = q a := hz
        subst this
        refine ⟨?_, (houtB _).2 ha.2⟩
        rw [hK]
        exact Or.inl ⟨a, ha.1, rfl⟩
  have hsegc : ∀ a b : Fin n, IsCompact (segment ℝ (q a) (q b)) := by
    intro a b
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hPcl : ∀ j, IsClosed (P j) := by
    rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩)
    · exact (hsegc a b).isClosed.inter (by rw [hB]; exact isOpen_ball.isClosed_compl)
    · exact isClosed_singleton
  have hPcont : ∀ j, ContinuousOn (f j) (P j) := by
    rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩)
    · have heq : EqOn (fun z => Λ a + δ x (q a) z)
          (fun z => Λ a + Complex.log ((z - x) / (q a - x)))
          (segment ℝ (q a) (q b) ∩ Bᶜ) := by
        intro z hz
        have := hmiss a b hab ha z hz.1 hz.2
        simp only [δ, if_neg this]
      refine ContinuousOn.congr ?_ heq
      apply continuousOn_const.add
      apply ContinuousOn.clog
      · exact ((continuous_id.sub continuous_const).div_const _).continuousOn
      · intro z hz
        exact ratio_mem_slitPlane (hmiss a b hab ha z hz.1 hz.2)
    · exact continuousOn_const
  -- values at vertices
  have hvertex : ∀ (j : J) (v : Fin n), v ∈ O → q v ∈ P j → f j (q v) = Λ v := by
    rintro (⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩) v hv hm
    · rcases hvert v hv.1 a b hab hm.1 with rfl | rfl
      · simp only [hf, δ_self, add_zero]
      · simp only [hf]
        exact (hΛedge a v hab ha hv).symm
    · have : v = a := hq hm
      simp only [hf, this]
  have hagree : ∀ (i j : J) (z : ℂ), z ∈ P i → z ∈ P j → f i z = f j z := by
    intro i j z hi hj
    rcases i with ⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩
    · rcases j with ⟨⟨c', d⟩, hcd, hc'⟩ | ⟨c', hc'⟩
      · by_cases hsame : s(a, b) = s(c', d)
        · rcases Sym2.eq_iff.1 hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · have h1 := hΛedge a b hab ha hc'
            have hx := (hloop a b hab ha hc').1
            have h2 := δ_split hx hi.1
            simp only [hf]
            rw [h1, h2, δ_antisymm x z (q b)]
            ring
        · obtain ⟨v, v1, v2, rfl⟩ := hplane a b c' d hab hcd hsame z hi.1 hj.1
          have hvO : v ∈ O := by
            refine ⟨?_, (houtB _).1 hi.2⟩
            rcases v1 with rfl | rfl
            · exact (hHV _ _ hab).1
            · exact (hHV _ _ hab).2
          rw [hvertex (.inl ⟨(a, b), hab, ha⟩) v hvO hi,
            hvertex (.inl ⟨(c', d), hcd, hc'⟩) v hvO hj]
      · have : z = q c' := hj
        subst this
        rw [hvertex (.inl ⟨(a, b), hab, ha⟩) c' hc' hi]
    · have : z = q a := hi
      subst this
      rw [hvertex j a ha hj]
  set g : ℂ → ℂ := fun z => if h : ∃ j, z ∈ P j then f h.choose z else 0 with hg
  have hgP : ∀ j, EqOn g (f j) (P j) := by
    intro j z hz
    have h : ∃ j, z ∈ P j := ⟨j, hz⟩
    simp only [hg, dif_pos h]
    exact hagree _ _ z h.choose_spec hz
  have hgc : ContinuousOn g K' := by
    rw [hcov]
    exact (locallyFinite_of_finite P).continuousOn_iUnion hPcl
      (fun j => (hPcont j).congr (hgP j))
  have hge : ∀ z ∈ K', Complex.exp (g z) = z - x := by
    intro z hz
    rw [hcov, mem_iUnion] at hz
    obtain ⟨j, hj⟩ := hz
    rw [hgP j hj]
    rcases j with ⟨⟨a, b⟩, hab, ha⟩ | ⟨a, ha⟩
    · have hx := hmiss a b hab ha z hj.1 hj.2
      simp only [hf]
      rw [Complex.exp_add, hΛexp a ha, exp_δ hx]
      exact mul_div_cancel₀ _ (hqx a ha)
    · have : z = q a := hj
      subst this
      exact hΛexp a ha
  have hKc : IsCompact K := by
    rw [hK]
    apply IsCompact.union
    · exact (Set.toFinite (q '' V)).isCompact
    · have : {z | ∃ a b, H.Adj a b ∧ z ∈ segment ℝ (q a) (q b)} =
          ⋃ e ∈ {e : Fin n × Fin n | H.Adj e.1 e.2}, segment ℝ (q e.1) (q e.2) := by
        ext z
        simp
      rw [this]
      exact (Set.toFinite _).isCompact_biUnion (fun e _ => hsegc _ _)
  have hK'c : IsCompact K' := by
    rw [hK']
    exact hKc.inter_right (by rw [hB]; exact isOpen_ball.isClosed_compl)
  have hxK' : x ∉ K' := by
    intro h
    exact h.2 (by rw [hB]; exact mem_ball_self hR)
  refine no_log K' hK'c x hxK' ?_ g hgc hge
  -- `x` lies in a bounded component of the complement of `K'`
  obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall x
  set N : ℝ := max M R with hN
  have hsub : connectedComponentIn K'ᶜ x ⊆ closedBall x N := by
    intro w hw
    by_contra hwN
    rw [mem_closedBall, dist_eq_norm, not_le] at hwN
    set U := connectedComponentIn K'ᶜ x with hU
    have hUo : IsOpen U := hK'c.isClosed.isOpen_compl.connectedComponentIn
    have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hxK'
    have hpc := (hUo.isConnected_iff_isPathConnected).1 hUc
    have hj := hpc.joinedIn x (mem_connectedComponentIn hxK') w hw
    set γ := hj.somePath with hγ
    have hγU : ∀ t, γ t ∈ U := hj.somePath_mem
    set γ' : ℝ → ℂ := ⇑γ.extend with hγ'
    have hγ'c : Continuous γ' := γ.extend.continuous
    set S : Set ℝ := Icc 0 1 ∩ {t | ‖γ' t - x‖ ≤ R} with hS
    have hSc : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
    have hSne : S.Nonempty := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      show ‖γ' 0 - x‖ ≤ R
      rw [hγ', γ.extend_zero, sub_self, norm_zero]
      exact hR.le
    obtain ⟨t, htS, htmax⟩ := hSc.exists_isGreatest hSne
    have hγ'U : ∀ s ∈ Icc (0:ℝ) 1, γ' s ∈ U := by
      intro s hs
      rw [hγ', γ.extend_apply hs]
      exact hγU _
    have h1 : γ' 1 = w := γ.extend_one
    have hRN : R ≤ N := le_max_right _ _
    have ht1 : t < 1 := by
      rcases htS.1.2.eq_or_lt with h | h
      · have := htS.2
        simp only [mem_setOf_eq, h, h1] at this
        linarith
      · exact h
    have hafter : ∀ s ∈ Ioc t 1, R < ‖γ' s - x‖ := by
      intro s hs
      by_contra hc'
      push Not at hc'
      have : s ∈ S := ⟨⟨le_trans htS.1.1 hs.1.le, hs.2⟩, hc'⟩
      exact absurd (htmax this) (not_le.2 hs.1)
    have htR : R ≤ ‖γ' t - x‖ := by
      have hcl : IsClosed {s | R ≤ ‖γ' s - x‖} := isClosed_le continuous_const (by fun_prop)
      have : closure (Ioc t 1) ⊆ {s | R ≤ ‖γ' s - x‖} :=
        closure_minimal (fun s hs => (hafter s hs).le) hcl
      rw [closure_Ioc ht1.ne] at this
      exact this ⟨le_rfl, ht1.le⟩
    have hpath : γ' '' Icc t 1 ⊆ Kᶜ := by
      rintro z ⟨s, hs, rfl⟩ hzK
      have hsR : R ≤ ‖γ' s - x‖ := by
        rcases hs.1.eq_or_lt with h | h
        · rw [← h]; exact htR
        · exact (hafter s ⟨h, hs.2⟩).le
      have : γ' s ∈ K' := ⟨hzK, (houtB _).2 hsR⟩
      exact (connectedComponentIn_subset K'ᶜ x) (hγ'U s ⟨le_trans htS.1.1 hs.1, hs.2⟩) this
    set z := γ' t with hz
    have hzB : z ∈ closedBall x R := by
      rw [mem_closedBall, dist_eq_norm]; exact htS.2
    have hzK : z ∉ K := hpath ⟨t, ⟨le_rfl, ht1.le⟩, rfl⟩
    have hbz := hfill z hzB hzK
    -- the ray beyond `w`
    set ray : Set ℂ := (fun s : ℝ => x + s • (w - x)) '' Ici 1 with hray
    have hrayc : IsPreconnected ray :=
      isPreconnected_Ici.image _ (by fun_prop : Continuous fun s : ℝ => x + s • (w - x)).continuousOn
    have hrayK : ray ⊆ Kᶜ := by
      rintro y ⟨s, hs, rfl⟩ hyK
      have := hM hyK
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_trans zero_le_one hs)] at this
      have h2 : ‖w - x‖ ≤ s * ‖w - x‖ := le_mul_of_one_le_left (norm_nonneg _) hs
      have h3 : M ≤ N := le_max_left _ _
      linarith
    have hw_ray : w ∈ ray := ⟨1, by simp, by simp⟩
    have hconn : IsPreconnected (γ' '' Icc t 1 ∪ ray) := by
      refine IsPreconnected.union w ⟨1, ⟨ht1.le, le_rfl⟩, h1⟩ hw_ray ?_ hrayc
      exact isPreconnected_Icc.image _ hγ'c.continuousOn
    have hcomp : γ' '' Icc t 1 ∪ ray ⊆ connectedComponentIn Kᶜ z :=
      hconn.subset_connectedComponentIn (Or.inl ⟨t, ⟨le_rfl, ht1.le⟩, rfl⟩)
        (union_subset hpath hrayK)
    obtain ⟨M', hM'⟩ := hbz.subset_closedBall x
    have hwx : 0 < ‖w - x‖ := lt_of_le_of_lt (le_trans hR.le hRN) hwN
    set s : ℝ := max 1 ((|M'| + 1) / ‖w - x‖) with hs
    have hs1 : (1:ℝ) ≤ s := le_max_left _ _
    have := hM' (hcomp (Or.inr ⟨s, hs1, rfl⟩))
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_trans zero_le_one hs1)] at this
    have h2 : |M'| + 1 ≤ s * ‖w - x‖ := by
      have := le_max_right 1 ((|M'| + 1) / ‖w - x‖)
      rwa [← hs, div_le_iff₀ hwx] at this
    have := le_abs_self M'
    linarith
  exact (isBounded_closedBall).subset hsub

end MinDilationTree.Sublinear.Dev.Core
end

section
set_option autoImplicit false

open scoped ENNReal
open Set Metric

namespace MinDilationTree.Sublinear.Dev.Wrap

open MinDilationTree.Sublinear

noncomputable def φ : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem φ_norm (a b : Plane) : ‖φ a - φ b‖ = ‖a - b‖ := by
  rw [← map_sub, φ.norm_map]

theorem φ_segment (a b : Plane) : φ '' segment ℝ a b = segment ℝ (φ a) (φ b) := by
  have := image_segment ℝ (φ.toLinearEquiv.toLinearMap.toAffineMap) a b
  simpa using this

theorem φ_mem_segment {z a b : Plane} : φ z ∈ segment ℝ (φ a) (φ b) ↔ z ∈ segment ℝ a b := by
  rw [← φ_segment]
  exact φ.injective.mem_set_image

theorem wlen_eq {n : ℕ} (p : Fin n → Plane) (T : SimpleGraph (Fin n)) {a b : Fin n}
    (w : T.Walk a b) :
    walkLength p T w = ENNReal.ofReal (Core.wlen T (fun i => φ (p i)) w) := by
  induction w with
  | nil => simp [walkLength, Core.wlen]
  | cons h w ih =>
    simp only [walkLength, Core.wlen]
    rw [ih, ← φ_norm, ← ENNReal.ofReal_add (norm_nonneg _) (Core.wlen_nonneg _ _ _)]

/-- The reduction of the dilation bound to the topological core lemma. -/
theorem opt_ge {n : ℕ} (p : Fin n → Plane) (hp : Function.Injective p)
    (V : Set (Fin n)) (H : SimpleGraph (Fin n)) (hHV : ∀ a b, H.Adj a b → a ∈ V ∧ b ∈ V)
    (r : ℝ) (hr : 0 < r) (hlen : ∀ a b, H.Adj a b → ‖p a - p b‖ ≤ r)
    (hplane : ∀ a b c d, H.Adj a b → H.Adj c d → s(a, b) ≠ s(c, d) →
      ∀ z, z ∈ segment ℝ (p a) (p b) → z ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = p v)
    (hvert : ∀ a ∈ V, ∀ c d, H.Adj c d → p a ∈ segment ℝ (p c) (p d) → a = c ∨ a = d)
    (K : Set Plane) (hK : K = p '' V ∪ {z | ∃ a b, H.Adj a b ∧ z ∈ segment ℝ (p a) (p b)})
    (x : Plane) (R : ℝ)
    (hfill : ∀ z ∈ closedBall x R, z ∉ K → Bornology.IsBounded (connectedComponentIn Kᶜ z)) :
    ENNReal.ofReal (2 * R / r) ≤ opt p := by
  unfold opt
  refine le_iInf fun T => le_iInf fun hT => ?_
  rcases le_or_gt R 0 with hR | hR
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
    exact bot_le
  by_contra hc
  rw [not_le] at hc
  set q : Fin n → ℂ := fun i => φ (p i) with hq
  have hqi : Function.Injective q := φ.injective.comp hp
  have hshort : ∀ a b, H.Adj a b → ∃ w : T.Walk a b, Core.wlen T q w < 2 * R := by
    intro a b hab
    have hne : a ≠ b := hab.ne
    have hd : 0 < ‖p a - p b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hne))
    have h1 : pairDilation p T a b < ENNReal.ofReal (2 * R / r) := by
      refine lt_of_le_of_lt ?_ hc
      unfold dilation
      exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hne le_rfl))
    unfold pairDilation at h1
    rw [ENNReal.div_lt_iff (Or.inl (by simpa using hd)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : graphDistance p T a b < ENNReal.ofReal (2 * R) := by
      refine lt_of_lt_of_le h1 (ENNReal.ofReal_le_ofReal ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      exact mul_le_mul_of_nonneg_left (hlen a b hab) (by linarith)
    unfold graphDistance at h2
    obtain ⟨w, hw⟩ := iInf_lt_iff.1 h2
    rw [wlen_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hw
    exact ⟨w, hw⟩
  set K' : Set ℂ := φ '' K with hK'
  refine Core.main q hqi V H hHV ?_ ?_ K' ?_ (φ x) R hR ?_ T hT hshort
  · intro a b c d hab hcd hne z hz1 hz2
    obtain ⟨z0, rfl⟩ := φ.surjective z
    obtain ⟨v, v1, v2, v3⟩ := hplane a b c d hab hcd hne z0 (φ_mem_segment.1 hz1)
      (φ_mem_segment.1 hz2)
    exact ⟨v, v1, v2, by rw [v3]⟩
  · intro a ha c d hcd hm
    exact hvert a ha c d hcd (φ_mem_segment.1 hm)
  · rw [hK', hK, image_union, ← image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨z0, ⟨a, b, hab, hz⟩, rfl⟩
      exact ⟨a, b, hab, φ_mem_segment.2 hz⟩
    · rintro ⟨a, b, hab, hz⟩
      obtain ⟨z0, rfl⟩ := φ.surjective z
      exact ⟨z0, ⟨a, b, hab, φ_mem_segment.1 hz⟩, rfl⟩
  · intro z hz hzK
    obtain ⟨z0, rfl⟩ := φ.surjective z
    have hz0 : z0 ∈ closedBall x R := by
      rw [mem_closedBall] at hz ⊢
      rwa [φ.dist_map] at hz
    have hz0K : z0 ∉ K := fun h => hzK ⟨z0, h, rfl⟩
    have hb := hfill z0 hz0 hz0K
    have hcomp : K'ᶜ = φ '' Kᶜ := by
      rw [hK']
      exact (image_compl_eq (f := φ) ⟨φ.injective, φ.surjective⟩).symm
    have := φ.toHomeomorph.image_connectedComponentIn (s := Kᶜ) hz0K
    have e : connectedComponentIn K'ᶜ (φ z0) = φ '' connectedComponentIn Kᶜ z0 := by
      rw [hcomp]
      exact this.symm
    rw [e]
    obtain ⟨M, hM⟩ := hb.subset_closedBall x
    refine (isBounded_closedBall (x := φ x) (r := M)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall, φ.dist_map]
    exact hM hy

end MinDilationTree.Sublinear.Dev.Wrap

namespace MinDilationTree.Sublinear.Supplement

open MinDilationTree.Sublinear

end MinDilationTree.Sublinear.Supplement
end

section
set_option autoImplicit false

open scoped ENNReal
open Set Metric Complex

namespace MinDilationTree.Sublinear.Dev.Lem4

open MinDilationTree.Sublinear MinDilationTree.Sublinear.Supplement MinDilationTree.Sublinear.Dev

/-! ### Parity of ray crossings and the winding number -/

noncomputable def α (u : ℂ) : ℝ := if u.arg ≤ 0 then u.arg + 2 * Real.pi else u.arg

theorem α_range (u : ℂ) : 0 < α u ∧ α u ≤ 2 * Real.pi := by
  have h1 := Complex.neg_pi_lt_arg u
  have h2 := Complex.arg_le_pi u
  have := Real.pi_pos
  unfold α
  split_ifs with h
  · constructor <;> linarith
  · push Not at h; constructor <;> linarith

theorem α_above {u : ℂ} (h : 0 < u.im) : α u < Real.pi := by
  have h1 : 0 ≤ u.arg := Complex.arg_nonneg_iff.2 h.le
  have h2 : u.arg ≠ 0 := by
    intro h0
    rw [Complex.arg_eq_zero_iff] at h0
    linarith [h0.2]
  have h3 : u.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr h.ne')
  unfold α
  rw [if_neg (not_le.2 (lt_of_le_of_ne h1 (Ne.symm h2)))]
  exact h3

theorem α_below {u : ℂ} (h : u.im ≤ 0) (h0 : u ≠ 0) : Real.pi ≤ α u := by
  have := Real.pi_pos
  rcases h.lt_or_eq with h' | h'
  · have h1 : u.arg < 0 := Complex.arg_neg_iff.2 h'
    have h2 := Complex.neg_pi_lt_arg u
    unfold α
    rw [if_pos h1.le]; linarith
  · rcases lt_trichotomy u.re 0 with hr | hr | hr
    · have : u.arg = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hr, h'⟩
      unfold α
      rw [if_neg (by rw [this]; linarith), this]
    · exact absurd (Complex.ext hr h') h0
    · have : u.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hr.le, h'⟩
      unfold α
      rw [if_pos (by rw [this]), this]; linarith

theorem α_coe (u : ℂ) : (α u : Real.Angle) = (u.arg : Real.Angle) := by
  unfold α
  split_ifs
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  · rfl

def Crosses (a b : ℂ) : Prop :=
  ((0 < a.im ∧ b.im ≤ 0) ∨ (0 < b.im ∧ a.im ≤ 0)) ∧
    0 < a.re + (0 - a.im) / (b.im - a.im) * (b.re - a.re)

theorem edge_wind {a b : ℂ} (h : (0:ℂ) ∉ segment ℝ a b) :
    ∃ k : ℤ, (b / a).arg = α b - α a + 2 * Real.pi * k ∧
      (Crosses a b → k = 1 ∨ k = -1) ∧ (¬ Crosses a b → k = 0) := by
  have ha : a ≠ 0 := fun h0 => h (h0 ▸ left_mem_segment ℝ a b)
  have hb : b ≠ 0 := fun h0 => h (h0 ▸ right_mem_segment ℝ a b)
  have hpi := Real.pi_pos
  have hs : b / a ∈ Complex.slitPlane := by
    have := Core.ratio_mem_slitPlane (x := 0) (u := a) (v := b) h
    simpa using this
  set θ := (b / a).arg with hθ
  have θ1 : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have θ2 : θ < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hs)
  have hang : (θ : Real.Angle) = ((α b - α a : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, α_coe, α_coe, hθ, Complex.arg_div_coe_angle hb ha]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hk' : θ = α b - α a + 2 * Real.pi * k := by linarith
  refine ⟨k, hk', ?_⟩
  have ra := α_range a
  have rb := α_range b
  have kbound : -1 ≤ k ∧ k ≤ 1 := by
    constructor
    · by_contra hc
      have : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      nlinarith
    · by_contra hc
      have : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      nlinarith
  have kcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  have hcr : (b / a).im = (a.re * b.im - a.im * b.re) / Complex.normSq a := by
    rw [Complex.div_im]; ring
  have hN : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  have θneg : θ < 0 ↔ a.re * b.im - a.im * b.re < 0 := by
    rw [hθ, Complex.arg_neg_iff, hcr, div_lt_iff₀ hN, zero_mul]
  have key : Crosses a b ↔ k ≠ 0 := by
    by_cases a1 : 0 < a.im <;> by_cases b1 : 0 < b.im
    · have : ¬ Crosses a b := by
        rintro ⟨h | h, _⟩ <;> linarith [h.1, h.2]
      have h1 := α_above a1
      have h2 := α_above b1
      have : k = 0 := by
        rcases kcases with h | h | h
        · rw [h] at hk'; push_cast at hk'; linarith
        · exact h
        · rw [h] at hk'; push_cast at hk'; linarith
      simp [*]
    · push Not at b1
      have h1 := α_above a1
      have h2 := α_below b1 hb
      have hc : Crosses a b ↔ a.re * b.im - a.im * b.re < 0 := by
        have hd : b.im - a.im < 0 := by linarith
        have e : a.re + (0 - a.im) / (b.im - a.im) * (b.re - a.re) =
            (a.re * b.im - a.im * b.re) / (b.im - a.im) := by
          have := hd.ne
          field_simp
          ring
        unfold Crosses
        rw [e, ← neg_div_neg_eq, div_pos_iff_of_pos_right (by linarith : 0 < -(b.im - a.im)), neg_pos]
        simp [a1, b1]
      rw [hc, ← θneg]
      constructor
      · intro hn h0
        rw [h0] at hk'; push_cast at hk'; linarith
      · intro hn
        rcases kcases with h | h | h
        · rw [h] at hk'; push_cast at hk'; linarith
        · exact absurd h hn
        · rw [h] at hk'; push_cast at hk'; linarith
    · push Not at a1
      have h1 := α_below a1 ha
      have h2 := α_above b1
      have hc : Crosses a b ↔ 0 < a.re * b.im - a.im * b.re := by
        have hd : 0 < b.im - a.im := by linarith
        have e : a.re + (0 - a.im) / (b.im - a.im) * (b.re - a.re) =
            (a.re * b.im - a.im * b.re) / (b.im - a.im) := by
          have := hd.ne'
          field_simp
          ring
        unfold Crosses
        rw [e, div_pos_iff_of_pos_right hd]
        simp [a1, b1]
      have θpos : 0 < θ ↔ 0 < a.re * b.im - a.im * b.re := by
        constructor
        · intro ht
          have : 0 ≤ (b / a).im := Complex.arg_nonneg_iff.1 ht.le
          rw [hcr] at this
          have h0 : (b / a).im ≠ 0 := by
            intro h0
            have : θ = 0 ∨ θ = Real.pi := by
              rcases le_or_gt 0 (b/a).re with hr | hr
              · left; exact Complex.arg_eq_zero_iff.2 ⟨hr, h0⟩
              · right; exact Complex.arg_eq_pi_iff.2 ⟨hr, h0⟩
            rcases this with h | h <;> linarith
          rw [hcr] at h0
          have := lt_of_le_of_ne this (Ne.symm h0)
          exact (div_pos_iff_of_pos_right hN).1 this
        · intro hp
          have h3 : 0 < (b / a).im := by rw [hcr]; exact div_pos hp hN
          have h4 : 0 ≤ θ := Complex.arg_nonneg_iff.2 h3.le
          refine lt_of_le_of_ne h4 fun h5 => ?_
          have := (Complex.arg_eq_zero_iff.1 h5.symm).2
          linarith
      rw [hc, ← θpos]
      constructor
      · intro hn h0
        rw [h0] at hk'; push_cast at hk'; linarith
      · intro hn
        rcases kcases with h | h | h
        · rw [h] at hk'; push_cast at hk'; linarith
        · exact absurd h hn
        · rw [h] at hk'; push_cast at hk'; linarith
    · push Not at a1 b1
      have : ¬ Crosses a b := by
        rintro ⟨h | h, _⟩ <;> linarith [h.1, h.2]
      have h1 := α_below a1 ha
      have h2 := α_below b1 hb
      have k0 : k = 0 := by
        have hne : α b - α a ≠ Real.pi ∧ α a - α b ≠ Real.pi := by
          constructor
          · intro he
            have e1 : α a = Real.pi := by linarith
            have e2 : α b = 2 * Real.pi := by linarith
            have : θ = Real.pi := by
              have h6 : (θ : Real.Angle) = (Real.pi : Real.Angle) := by
                rw [hang, e1, e2]; congr 1; ring
              have h7 := congrArg Real.Angle.toReal h6
              rw [Real.Angle.toReal_pi, Real.Angle.toReal_coe_eq_self_iff.2 ⟨θ1, θ2.le⟩] at h7
              exact h7
            linarith
          · intro he
            have e1 : α b = Real.pi := by linarith
            have e2 : α a = 2 * Real.pi := by linarith
            have : θ = Real.pi := by
              have h6 : (θ : Real.Angle) = (Real.pi : Real.Angle) := by
                rw [hang, e1, e2]
                have : Real.pi - 2 * Real.pi = -Real.pi := by ring
                rw [this, Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
              have h7 := congrArg Real.Angle.toReal h6
              rw [Real.Angle.toReal_pi, Real.Angle.toReal_coe_eq_self_iff.2 ⟨θ1, θ2.le⟩] at h7
              exact h7
            linarith
        rcases kcases with h | h | h
        · rw [h] at hk'; push_cast at hk'
          exact absurd (show α b - α a = Real.pi by linarith) hne.1
        · exact h
        · rw [h] at hk'; push_cast at hk'
          exact absurd (show α a - α b = Real.pi by linarith) hne.2
      simp [*]
  constructor
  · intro hc
    have := key.1 hc
    omega
  · intro hc
    by_contra h0
    exact hc (key.2 h0)

/-- A closed polygon with odd ray-crossing number at `z` has nonzero winding sum at `z`. -/
theorem odd_wind (m : ℕ) (w : ℕ → ℂ) (hw : w m = w 0) (z : ℂ)
    (hz : ∀ i < m, z ∉ segment ℝ (w i) (w (i+1)))
    (hodd : Odd (by classical exact
      ((Finset.range m).filter fun i => Crosses (w i - z) (w (i+1) - z)).card)) :
    ∑ i ∈ Finset.range m, Core.δ z (w i) (w (i+1)) ≠ 0 := by
  classical
  intro h0
  have h0' : ∀ i < m, (0:ℂ) ∉ segment ℝ (w i - z) (w (i+1) - z) := by
    intro i hi hc
    apply hz i hi
    have := (mem_segment_translate ℝ (-z) (x := z) (b := w i) (c := w (i+1))).1
      (by simpa [sub_eq_neg_add] using hc)
    exact this
  have hk : ∀ i, ∃ k : ℤ, i < m → ((w (i+1) - z) / (w i - z)).arg =
      α (w (i+1) - z) - α (w i - z) + 2 * Real.pi * k ∧
      (Crosses (w i - z) (w (i+1) - z) → k = 1 ∨ k = -1) ∧
      (¬ Crosses (w i - z) (w (i+1) - z) → k = 0) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨k, hk⟩ := edge_wind (h0' i hi)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hk
  have him := congrArg Complex.im h0
  rw [Complex.im_sum, Complex.zero_im] at him
  have e : ∀ i ∈ Finset.range m, (Core.δ z (w i) (w (i+1))).im =
      (α (w (i+1) - z) - α (w i - z)) + 2 * Real.pi * (k i : ℝ) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    unfold Core.δ
    rw [if_neg (hz i hi'), Complex.log_im]
    exact (hk i hi').1
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun i => α (w i - z)), hw, sub_self, zero_add, ← Finset.mul_sum] at him
  have hsum : (∑ i ∈ Finset.range m, k i) = 0 := by
    have h1 : (∑ i ∈ Finset.range m, (k i : ℝ)) = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · linarith [Real.pi_pos]
      · exact h
    exact_mod_cast h1
  have hpar : (((∑ i ∈ Finset.range m, k i) : ℤ) : ZMod 2) =
      (((Finset.range m).filter fun i => Crosses (w i - z) (w (i+1) - z)).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    split_ifs with hc
    · rcases (hk i hi').2.1 hc with h | h <;> rw [h] <;> decide
    · rw [(hk i hi').2.2 hc]; simp
  rw [hsum] at hpar
  simp only [Int.cast_zero] at hpar
  have := (ZMod.natCast_eq_zero_iff_even).1 hpar.symm
  exact (Nat.not_even_iff_odd.2 hodd) this

/-- Odd crossing number puts `z` in a bounded component of the complement of the polygon. -/
theorem odd_bounded (m : ℕ) (w : ℕ → ℂ) (hw : w m = w 0) (K : Set ℂ)
    (hK : ∀ y, y ∈ K ↔ ∃ i < m, y ∈ segment ℝ (w i) (w (i+1))) (z : ℂ) (hzK : z ∉ K)
    (hodd : Odd (by classical exact
      ((Finset.range m).filter fun i => Crosses (w i - z) (w (i+1) - z)).card)) :
    Bornology.IsBounded (connectedComponentIn Kᶜ z) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ i ∈ Finset.range (m+1), ‖w i‖ ≤ ρ :=
    ⟨∑ i ∈ Finset.range (m+1), ‖w i‖, fun i hi =>
      Finset.single_le_sum (fun j _ => norm_nonneg (w j)) hi⟩
  refine (isBounded_closedBall (x := (0:ℂ)) (r := ρ)).subset fun y hy => ?_
  by_contra hyρ
  rw [mem_closedBall, dist_zero_right, not_le] at hyρ
  set Θ : ℂ → ℂ := fun x => ∑ i ∈ Finset.range m, Complex.log ((w (i+1) - x) / (w i - x)) with hΘ
  have hmiss : ∀ x ∈ Kᶜ, ∀ i < m, x ∉ segment ℝ (w i) (w (i+1)) :=
    fun x hx i hi h => hx ((hK x).2 ⟨i, hi, h⟩)
  have hΘδ : ∀ x ∈ Kᶜ, Θ x = ∑ i ∈ Finset.range m, Core.δ x (w i) (w (i+1)) := by
    intro x hx
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold Core.δ
    rw [if_neg (hmiss x hx i (Finset.mem_range.1 hi))]
  set C := connectedComponentIn Kᶜ z with hC
  have hCK : C ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hcont : ContinuousOn Θ C := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    apply ContinuousOn.clog
    · refine (continuousOn_const.sub continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        fun x hx => Core.ne_left_of_notMem (hmiss x (hCK hx) i hi')
    · intro x hx
      exact Core.ratio_mem_slitPlane (hmiss x (hCK hx) i hi')
  have hexp : ∀ x ∈ C, Complex.exp (Θ x) = 1 := by
    intro x hx
    rw [hΘ]
    simp only
    rw [Complex.exp_sum]
    have h1 : ∀ i ∈ Finset.range m, Complex.exp (Complex.log ((w (i+1) - x) / (w i - x))) =
        (w (i+1) - x) / (w i - x) := by
      intro i hi
      have := hmiss x (hCK hx) i (Finset.mem_range.1 hi)
      exact Complex.exp_log (div_ne_zero (Core.ne_right_of_notMem this)
        (Core.ne_left_of_notMem this))
    rw [Finset.prod_congr rfl h1]
    have h2 : ∀ k ≤ m, ∏ i ∈ Finset.range k, (w (i+1) - x) / (w i - x) =
        (w k - x) / (w 0 - x) := by
      intro k hk
      induction k with
      | zero =>
        rcases Nat.eq_zero_or_pos m with h | h
        · have : w 0 - x ≠ 0 := by
            -- `m = 0` is excluded by oddness
            subst h
            simp at hodd
          simp [this]
        · have := Core.ne_left_of_notMem (hmiss x (hCK hx) 0 h)
          simp [this]
      | succ k ih =>
        rw [Finset.prod_range_succ, ih (by omega)]
        have := Core.ne_left_of_notMem (hmiss x (hCK hx) k (by omega))
        field_simp
    rw [h2 m le_rfl, hw, div_self]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp at hodd
    · exact Core.ne_left_of_notMem (hmiss x (hCK hx) 0 h)
  have hzC : z ∈ C := mem_connectedComponentIn hzK
  have heq := Core.const_of_exp_eq_one isPreconnected_connectedComponentIn Θ hcont hexp hzC hy
  have hy0 : Θ y = 0 := by
    have hyK : y ∈ Kᶜ := hCK hy
    rw [hΘδ y hyK]
    have hρy : ρ < ‖y - 0‖ := by rwa [sub_zero]
    have h1 : ∀ i ∈ Finset.range m, Core.δ y (w i) (w (i+1)) =
        Core.lam y 0 (w (i+1)) - Core.lam y 0 (w i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      exact Core.δ_disk hρy (by rw [sub_zero]; exact hρ i (Finset.mem_range.2 (by omega)))
        (by rw [sub_zero]; exact hρ (i+1) (Finset.mem_range.2 (by omega)))
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun i => Core.lam y 0 (w i)), hw, sub_self]
  rw [hy0] at heq
  rw [hΘδ z hzK] at heq
  exact odd_wind m w hw z (hmiss z hzK) hodd heq

/-! ### Two polylines that form a cross must meet -/

theorem cross_meet (F : ℝ → ℝ → ℂ) (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (h0 : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, F s t ≠ 0)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, (F 0 t).re < 0) (hR : ∀ t ∈ Icc (0:ℝ) 1, 0 < (F 1 t).re)
    (hB : ∀ s ∈ Icc (0:ℝ) 1, 0 < (F s 0).im) (hT : ∀ s ∈ Icc (0:ℝ) 1, (F s 1).im < 0) :
    False := by
  set c : ℝ → ℝ := fun u => max 0 (min 1 u) with hc
  have hcI : ∀ u, c u ∈ Icc (0:ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : Continuous c := by fun_prop
  have hc0 : c 0 = 0 := by simp [hc]
  have hc1 : c 1 = 1 := by simp [hc]
  set G : ℂ → ℂ := fun z => F (c z.re) (c z.im) with hG
  have hGc : Continuous G :=
    hF.comp ((hcc.comp Complex.continuous_re).prodMk (hcc.comp Complex.continuous_im))
  obtain ⟨H, hHc, hH⟩ := Core.exists_lift G hGc (fun z => h0 _ (hcI _) _ (hcI _))
  have side : ∀ (m : ℝ → ℂ) (ω : ℂ), Continuous m → ω ≠ 0 →
      (∀ u ∈ Icc (0:ℝ) 1, 0 < (ω * G (m u)).re) →
      H (m 1) - H (m 0) = Complex.log (ω * G (m 1)) - Complex.log (ω * G (m 0)) := by
    intro m ω hm hω hpos
    set d : ℝ → ℂ := fun u => H (m u) - Complex.log (ω * G (m u)) + Complex.log ω with hd
    have hdc : ContinuousOn d (Icc 0 1) := by
      apply ContinuousOn.add _ continuousOn_const
      apply ContinuousOn.sub (hHc.comp hm).continuousOn
      apply ContinuousOn.clog (continuousOn_const.mul (hGc.comp hm).continuousOn)
      intro u hu
      exact Or.inl (hpos u hu)
    have hexp : ∀ u ∈ Icc (0:ℝ) 1, Complex.exp (d u) = 1 := by
      intro u hu
      have hG0 : G (m u) ≠ 0 := h0 _ (hcI _) _ (hcI _)
      simp only [hd]
      rw [Complex.exp_add, Complex.exp_sub, hH, Complex.exp_log (mul_ne_zero hω hG0),
        Complex.exp_log hω]
      field_simp
    have := Core.const_of_exp_eq_one isPreconnected_Icc d hdc hexp
      (a := 1) (b := 0) (by simp) (by simp)
    simp only [hd] at this
    linear_combination this
  have G00 : G ⟨0, 0⟩ = F 0 0 := by simp [hG, hc0]
  have G10 : G ⟨1, 0⟩ = F 1 0 := by simp [hG, hc0, hc1]
  have G01 : G ⟨0, 1⟩ = F 0 1 := by simp [hG, hc0, hc1]
  have G11 : G ⟨1, 1⟩ = F 1 1 := by simp [hG, hc1]
  have mk : ∀ a b : ℝ → ℝ, Continuous a → Continuous b →
      Continuous (fun u => (⟨a u, b u⟩ : ℂ)) := by
    intro a b ha hb
    have : (fun u => (⟨a u, b u⟩ : ℂ)) = fun u => (a u : ℂ) + (b u : ℂ) * I := by
      funext u; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hIc : ∀ u ∈ Icc (0:ℝ) 1, c u = u := by
    intro u hu
    simp only [hc]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  -- bottom, right, top, left
  have e1 := side (fun u => ⟨u, 0⟩) (-I) (mk _ _ continuous_id continuous_const) (by simp) (by
    intro u hu
    have : G ⟨u, 0⟩ = F u 0 := by simp [hG, hc0, hIc u hu]
    simp only [this]
    simpa [Complex.mul_re] using hB u hu)
  have e2 := side (fun u => ⟨1, u⟩) 1 (mk _ _ continuous_const continuous_id) one_ne_zero (by
    intro u hu
    have : G ⟨1, u⟩ = F 1 u := by simp [hG, hc1, hIc u hu]
    simp only [this, one_mul]
    exact hR u hu)
  have e3 := side (fun u => ⟨u, 1⟩) I (mk _ _ continuous_id continuous_const) I_ne_zero (by
    intro u hu
    have : G ⟨u, 1⟩ = F u 1 := by simp [hG, hc1, hIc u hu]
    simp only [this]
    simpa [Complex.mul_re] using hT u hu)
  have e4 := side (fun u => ⟨0, u⟩) (-1) (mk _ _ continuous_const continuous_id) (by simp) (by
    intro u hu
    have : G ⟨0, u⟩ = F 0 u := by simp [hG, hc0, hIc u hu]
    simp only [this]
    simpa using hL u hu)
  simp only [G00, G10, G01, G11] at e1 e2 e3 e4
  rw [one_mul, one_mul] at e2
  have aI : (-I).arg = -(Real.pi / 2) := Complex.arg_neg_I
  have aI' : (I).arg = Real.pi / 2 := Complex.arg_I
  have hpi := Real.pi_pos
  -- logarithms of rotations of a number in a half plane
  have rot : ∀ (ω u : ℂ), ‖ω‖ = 1 → ω ≠ 0 → u ≠ 0 →
      ω.arg + u.arg ∈ Ioc (-Real.pi) Real.pi →
      Complex.log (ω * u) = Complex.log u + ω.arg * I := by
    intro ω u hn hω hu hm
    rw [Complex.log_mul hω hu hm]
    have : Complex.log ω = ω.arg * I := by
      rw [Complex.log, hn, Real.log_one]
      simp
    rw [this, add_comm]
  have abs_re : ∀ u : ℂ, 0 < u.re → -(Real.pi/2) < u.arg ∧ u.arg < Real.pi / 2 := by
    intro u hu
    exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu))
  -- corner (1,0)
  have c10 : Complex.log (-I * F 1 0) = Complex.log (F 1 0) - (Real.pi/2) * I := by
    have h1 := hR 0 I0
    have h2 := hB 1 I1
    have a1 := abs_re _ h1
    have a2 : 0 ≤ (F 1 0).arg := Complex.arg_nonneg_iff.2 h2.le
    rw [rot (-I) (F 1 0) (by simp) (by simp) (h0 1 I1 0 I0) (by
      rw [aI]; constructor <;> linarith), aI]
    push_cast; ring
  have c11 : Complex.log (I * F 1 1) = Complex.log (F 1 1) + (Real.pi/2) * I := by
    have h1 := hR 1 I1
    have h2 := hT 1 I1
    have a1 := abs_re _ h1
    have a2 : (F 1 1).arg < 0 := Complex.arg_neg_iff.2 h2
    rw [rot I (F 1 1) (by simp) I_ne_zero (h0 1 I1 1 I1) (by
      rw [aI']; constructor <;> linarith), aI']
    push_cast; ring
  have c01 : Complex.log (I * F 0 1) = Complex.log (-1 * F 0 1) - (Real.pi/2) * I := by
    have h1 : 0 < (-1 * F 0 1).re := by simpa using hL 1 I1
    have h2 : 0 < (-1 * F 0 1).im := by
      have := hT 0 I0
      simp; linarith
    have a1 := abs_re _ h1
    have a2 : 0 ≤ (-1 * F 0 1).arg := Complex.arg_nonneg_iff.2 h2.le
    have e : I * F 0 1 = -I * (-1 * F 0 1) := by ring
    rw [e, rot (-I) _ (by simp) (by simp) (mul_ne_zero (by simp) (h0 0 I0 1 I1)) (by
      rw [aI]; constructor <;> linarith), aI]
    push_cast; ring
  have c00 : Complex.log (-I * F 0 0) = Complex.log (-1 * F 0 0) + (Real.pi/2) * I := by
    have h1 : 0 < (-1 * F 0 0).re := by simpa using hL 0 I0
    have h2 : (-1 * F 0 0).im < 0 := by
      have := hB 0 I0
      simp; linarith
    have a1 := abs_re _ h1
    have a2 : (-1 * F 0 0).arg < 0 := Complex.arg_neg_iff.2 h2
    have e : -I * F 0 0 = I * (-1 * F 0 0) := by ring
    rw [e, rot I _ (by simp) I_ne_zero (mul_ne_zero (by simp) (h0 0 I0 0 I0)) (by
      rw [aI']; constructor <;> linarith), aI']
    push_cast; ring
  have total : ((2 * Real.pi : ℝ) : ℂ) * I = 0 := by
    push_cast
    linear_combination e1 + e2 - e3 - e4 + c10 - c11 + c01 - c00
  have := congrArg Complex.im total
  simp at this


noncomputable def poly (f : ℕ → ℂ) (N : ℕ) (u : ℝ) : ℂ :=
  f 0 + ∑ k ∈ Finset.range N, max 0 (min 1 (u - k)) • (f (k+1) - f k)

theorem poly_cont (f : ℕ → ℂ) (N : ℕ) : Continuous (poly f N) := by
  unfold poly
  fun_prop

theorem poly_eval (f : ℕ → ℂ) (N : ℕ) (u : ℝ) (k : ℕ) (hk : k < N) (h1 : (k:ℝ) ≤ u)
    (h2 : u ≤ k + 1) : poly f N u = (1 - (u - k)) • f k + (u - k) • f (k+1) := by
  unfold poly
  have e : ∑ j ∈ Finset.range N, max 0 (min 1 (u - j)) • (f (j+1) - f j) =
      (∑ j ∈ Finset.range k, (f (j+1) - f j)) + (u - k) • (f (k+1) - f k) := by
    have hsub : Finset.range (k+1) ⊆ Finset.range N := Finset.range_mono hk
    rw [← Finset.sum_subset hsub, Finset.sum_range_succ]
    · congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j + 1 ≤ k := Finset.mem_range.1 hj
        have : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj'
        rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · intro j _ hj
      have hj' : k + 1 ≤ j := by simpa using hj
      have : (k:ℝ) + 1 ≤ j := by exact_mod_cast hj'
      have h3 : u - j ≤ 0 := by linarith
      rw [max_eq_left (le_trans (min_le_right _ _) h3), zero_smul]
  rw [e, Finset.sum_range_sub f]
  module

theorem exists_piece (N : ℕ) (hN : 0 < N) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ N) :
    ∃ k < N, (k:ℝ) ≤ u ∧ u ≤ k + 1 := by
  rcases h1.lt_or_eq with h | h
  · refine ⟨⌊u⌋₊, (Nat.floor_lt h0).2 h, Nat.floor_le h0, (Nat.lt_floor_add_one u).le⟩
  · refine ⟨N - 1, by omega, ?_, ?_⟩
    · rw [h, Nat.cast_sub (by omega)]; simp
    · rw [h, Nat.cast_sub (by omega)]; simp

noncomputable def cr (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem abs_cr_le (a b : ℂ) : |cr a b| ≤ 2 * ‖a‖ * ‖b‖ := by
  unfold cr
  have h1 : |a.re * b.im| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _) (abs_nonneg _)
      (norm_nonneg _)
  have h2 : |a.im * b.re| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _) (abs_nonneg _)
      (norm_nonneg _)
  have := abs_sub (a.re * b.im) (a.im * b.re)
  linarith

/-! ### Weakly simple walks have no proper crossings -/

theorem no_cross (W : BoundaryWalk) (hW : W.IsWeaklySimple) (w : ℕ → ℂ)
    (hw : ∀ i, w i = Wrap.φ (W.at i)) (i j : ℕ) (hi : i < W.m) (hj : j < W.m)
    (s t : ℝ) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hz : w i + s • (w (i+1) - w i) = w j + t • (w (j+1) - w j))
    (hcr : cr (w (i+1) - w i) (w (j+1) - w j) ≠ 0) : False := by
  set e := w (i+1) - w i with he
  set f := w (j+1) - w j with hf
  set z := w i + s • e with hzdef
  set D := cr e f with hD
  -- the crossing edges are not adjacent
  have wmod : ∀ k, w (k % W.m) = w k := by
    intro k
    rw [hw, hw]
    unfold BoundaryWalk.at
    simp [Nat.mod_mod]
  have wm : w W.m = w 0 := by
    rw [← wmod W.m, Nat.mod_self]
  have hij : i ≠ j := by
    intro h
    apply hcr
    rw [hD, he, hf, h]
    unfold cr; ring
  have adj : ∀ a b : ℕ, a < W.m → b < W.m → (a + 1) % W.m = b →
      ∀ (u v : ℝ), u < 1 → 0 < v → w a + u • (w (a+1) - w a) = w b + v • (w (b+1) - w b) →
      cr (w (a+1) - w a) (w (b+1) - w b) = 0 := by
    intro a b _ _ hab u v hu hv h
    have e1 : w (a+1) = w b := by rw [← wmod (a+1), hab]
    rw [e1] at h ⊢
    have h' : v • (w (b+1) - w b) = (-(1 - u)) • (w b - w a) := by
      have : v • (w (b+1) - w b) = w a + u • (w b - w a) - w b := by rw [h]; abel
      rw [this]; module
    have r := congrArg Complex.re h'
    have m := congrArg Complex.im h'
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at r m
    have : v * cr (w b - w a) (w (b+1) - w b) = 0 := by
      unfold cr
      linear_combination (w b - w a).re * m - (w b - w a).im * r
    exact (mul_eq_zero.1 this).resolve_left hv.ne'
  have na1 : (i + 1) % W.m ≠ j := fun h =>
    hcr (adj i j hi hj h s t hs1 ht hz)
  have na2 : (j + 1) % W.m ≠ i := by
    intro h
    have := adj j i hj hi h t s ht1 hs hz.symm
    apply hcr
    rw [hD]
    unfold cr at this ⊢
    rw [← he, ← hf] at this
    linear_combination -this
  -- choose a fine simple perturbation
  set C : ℝ := 2 * (‖e‖ + ‖f‖) / |D| + 1 with hC
  have hD0 : 0 < |D| := abs_pos.2 hcr
  have hCpos : 0 < C := by positivity
  set μ : ℝ := min (min s (1 - s)) (min t (1 - t)) with hμ
  have hμ0 : 0 < μ := lt_min (lt_min hs (by linarith)) (lt_min ht (by linarith))
  set ε : ℝ := μ / (3 * C) with hε
  have hε0 : 0 < ε := div_pos hμ0 (by positivity)
  have hCε : C * ε = μ / 3 := by rw [hε]; field_simp
  obtain ⟨v, q, ⟨cut, hc0, hcm, hcmono, τ, hτ0, hτ, _⟩, hvq, hsimple, hclose⟩ := hW.2 ε hε0
  have cmono : ∀ a b, a < b → b ≤ W.m → cut a < cut b := by
    intro a b hab hbm
    induction b with
    | zero => omega
    | succ b ih =>
      have hb : cut b < cut (b+1) := hcmono b (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
      · exact lt_trans (ih h (by omega)) hb
      · rwa [h]
  have cle : ∀ a b, a ≤ b → b ≤ W.m → cut a ≤ cut b := by
    intro a b hab hbm
    rcases hab.lt_or_eq with h | h
    · exact (cmono a b h hbm).le
    · rw [h]
  -- the points of the chain of edge `i`
  have chain : ∀ a < W.m, ∀ k, k ≤ cut (a+1) - cut a → ∃ l : ℝ,
      0 ≤ l ∧ l ≤ 1 ∧ Wrap.φ (v.at (cut a + k)) = w a + l • (w (a+1) - w a) ∧
      (k = 0 → l = 0) ∧ (k = cut (a+1) - cut a → l = 1) := by
    intro a ha k hk
    have hlt : cut a < cut (a+1) := hcmono a ha
    have lin : ∀ (x y : Plane) (l : ℝ), Wrap.φ ((1 - l) • x + l • y) =
        Wrap.φ x + l • (Wrap.φ y - Wrap.φ x) := by
      intro x y l
      rw [map_add, map_smul, map_smul]; module
    rcases hk.lt_or_eq with h | h
    · have h1 : cut a ≤ cut a + k := by omega
      have h2 : cut a + k < cut (a+1) := by omega
      obtain ⟨t0, t1, tv⟩ := hτ a (cut a + k) ha h1 h2
      refine ⟨τ (cut a + k), t0, t1, ?_, ?_, ?_⟩
      · rw [tv, lin, hw, hw]
      · intro hk0
        rw [hk0, Nat.add_zero]
        exact hτ0 a ha
      · intro hk1; omega
    · have e1 : cut a + k = cut (a+1) := by omega
      refine ⟨1, zero_le_one, le_rfl, ?_, fun h0 => by omega, fun _ => rfl⟩
      rw [e1, one_smul, add_sub_cancel]
      rcases (Nat.succ_le_of_lt ha).lt_or_eq with h' | h'
      · have h'' : a + 1 < W.m := h'
        have hlt' : cut (a+1) < cut (a+1+1) := hcmono (a+1) h''
        obtain ⟨_, _, tv⟩ := hτ (a+1) (cut (a+1)) h'' le_rfl hlt'
        rw [tv, hτ0 (a+1) h'', hw]
        simp
      · have h'' : a + 1 = W.m := h'
        have h0m : 0 < W.m := W.positive
        have hlt' : cut 0 < cut (0+1) := hcmono 0 h0m
        obtain ⟨_, _, tv⟩ := hτ 0 (cut 0) h0m le_rfl hlt'
        have e2 : v.at (cut (a+1)) = v.at (cut 0) := by
          rw [h'', hcm, hc0]
          unfold BoundaryWalk.at
          simp
        rw [e2, tv, hτ0 0 h0m, h'', wm, hw]
        simp
  -- coordinates
  set σ : ℂ → ℝ := fun y => cr y f / D with hσ
  set β : ℂ → ℝ := fun y => cr e y / D with hβ
  have σb : ∀ y, |σ y| ≤ C * ‖y‖ := by
    intro y
    simp only [hσ]
    rw [abs_div, div_le_iff₀ hD0]
    have h1 := abs_cr_le y f
    have h2 : 2 * ‖y‖ * ‖f‖ ≤ C * ‖y‖ * |D| := by
      have : C * |D| = 2 * (‖e‖ + ‖f‖) + |D| := by rw [hC]; field_simp
      have h3 : C * ‖y‖ * |D| = ‖y‖ * (C * |D|) := by ring
      rw [h3, this]
      nlinarith [norm_nonneg y, norm_nonneg e, abs_nonneg D, mul_nonneg (norm_nonneg y) (norm_nonneg e),
        mul_nonneg (norm_nonneg y) (abs_nonneg D)]
    linarith
  have βb : ∀ y, |β y| ≤ C * ‖y‖ := by
    intro y
    simp only [hβ]
    rw [abs_div, div_le_iff₀ hD0]
    have h1 := abs_cr_le e y
    have h2 : 2 * ‖e‖ * ‖y‖ ≤ C * ‖y‖ * |D| := by
      have : C * |D| = 2 * (‖e‖ + ‖f‖) + |D| := by rw [hC]; field_simp
      have h3 : C * ‖y‖ * |D| = ‖y‖ * (C * |D|) := by ring
      rw [h3, this]
      nlinarith [norm_nonneg y, norm_nonneg f, abs_nonneg D, mul_nonneg (norm_nonneg y) (norm_nonneg f),
        mul_nonneg (norm_nonneg y) (abs_nonneg D)]
    linarith
  have σadd : ∀ x y, σ (x + y) = σ x + σ y := by
    intro x y; simp only [hσ, cr, Complex.add_re, Complex.add_im]; ring
  have βadd : ∀ x y, β (x + y) = β x + β y := by
    intro x y; simp only [hβ, cr, Complex.add_re, Complex.add_im]; ring
  have σsmul : ∀ (c : ℝ) x, σ (c • x) = c * σ x := by
    intro c x; simp only [hσ, cr, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  have βsmul : ∀ (c : ℝ) x, β (c • x) = c * β x := by
    intro c x; simp only [hβ, cr, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  have D0 : D ≠ 0 := hcr
  have σe : σ e = 1 := by simp only [hσ, ← hD]; exact div_self D0
  have βf : β f = 1 := by simp only [hβ, ← hD]; exact div_self D0
  have σf : σ f = 0 := by
    have : cr f f = 0 := by unfold cr; ring
    simp only [hσ, this, zero_div]
  have βe : β e = 0 := by
    have : cr e e = 0 := by unfold cr; ring
    simp only [hβ, this, zero_div]
  set g : ℕ → ℕ → ℂ := fun a k => Wrap.φ (q.at (cut a + k)) with hg
  have gclose : ∀ a k, ‖g a k - Wrap.φ (v.at (cut a + k))‖ < ε := by
    intro a k
    simp only [hg]
    rw [Wrap.φ_norm, ← dist_eq_norm, dist_comm]
    have hm : (cut a + k) % v.m < v.m := Nat.mod_lt _ v.positive
    have := hclose _ hm
    have e1 : v.at ((cut a + k) % v.m) = v.at (cut a + k) := by
      unfold BoundaryWalk.at; simp [Nat.mod_mod]
    have e2 : q.at ((cut a + k) % v.m) = q.at (cut a + k) := by
      unfold BoundaryWalk.at; simp [hvq, Nat.mod_mod]
    rwa [e1, e2] at this
  -- vertex estimates for edge `i` and edge `j`
  have vi : ∀ k ≤ cut (i+1) - cut i, |β (g i k - z)| ≤ μ/3 ∧
      (k = 0 → σ (g i k - z) ≤ -s + μ/3) ∧
      (k = cut (i+1) - cut i → 1 - s - μ/3 ≤ σ (g i k - z)) := by
    intro k hk
    obtain ⟨l, l0, l1, lv, lz, lo⟩ := chain i hi k hk
    set d := g i k - Wrap.φ (v.at (cut i + k)) with hd
    have e1 : g i k - z = (l - s) • e + d := by
      rw [hd, lv, hzdef, ← he]; module
    have hdε : ‖d‖ < ε := gclose i k
    have hCd : C * ‖d‖ ≤ μ/3 := hCε ▸ mul_le_mul_of_nonneg_left hdε.le hCpos.le
    have s1 := abs_le.1 (le_trans (σb d) hCd)
    have b1 := le_trans (βb d) hCd
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, βadd, βsmul, βe, mul_zero, zero_add]; exact b1
    · intro h0
      rw [e1, σadd, σsmul, σe, lz h0]; linarith [s1.2]
    · intro h0
      rw [e1, σadd, σsmul, σe, lo h0]; linarith [s1.1]
  have vj : ∀ k ≤ cut (j+1) - cut j, |σ (g j k - z)| ≤ μ/3 ∧
      (k = 0 → β (g j k - z) ≤ -t + μ/3) ∧
      (k = cut (j+1) - cut j → 1 - t - μ/3 ≤ β (g j k - z)) := by
    intro k hk
    obtain ⟨l, l0, l1, lv, lz, lo⟩ := chain j hj k hk
    set d := g j k - Wrap.φ (v.at (cut j + k)) with hd
    have e1 : g j k - z = (l - t) • f + d := by
      rw [hd, lv, hz, ← hf]; module
    have hdε : ‖d‖ < ε := gclose j k
    have hCd : C * ‖d‖ ≤ μ/3 := hCε ▸ mul_le_mul_of_nonneg_left hdε.le hCpos.le
    have s1 := le_trans (σb d) hCd
    have b1 := abs_le.1 (le_trans (βb d) hCd)
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, σadd, σsmul, σf, mul_zero, zero_add]; exact s1
    · intro h0
      rw [e1, βadd, βsmul, βf, lz h0]; linarith [b1.2]
    · intro h0
      rw [e1, βadd, βsmul, βf, lo h0]; linarith [b1.1]
  set N1 := cut (i+1) - cut i with hN1
  set N2 := cut (j+1) - cut j with hN2
  have N1pos : 0 < N1 := by have := hcmono i hi; omega
  have N2pos : 0 < N2 := by have := hcmono j hj; omega
  set F : ℝ → ℝ → ℂ := fun a b =>
    ⟨σ (poly (g i) N1 (N1 * a) - z) - σ (poly (g j) N2 (N2 * b) - z),
     β (poly (g i) N1 (N1 * a) - z) - β (poly (g j) N2 (N2 * b) - z)⟩ with hF
  have σc : Continuous σ := by simp only [hσ, cr]; fun_prop
  have βc : Continuous β := by simp only [hβ, cr]; fun_prop
  have Fc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    have : (fun p : ℝ × ℝ => F p.1 p.2) = fun p =>
        ((σ (poly (g i) N1 (N1 * p.1) - z) - σ (poly (g j) N2 (N2 * p.2) - z) : ℝ) : ℂ) +
        ((β (poly (g i) N1 (N1 * p.1) - z) - β (poly (g j) N2 (N2 * p.2) - z) : ℝ) : ℂ) * I := by
      funext p
      apply Complex.ext <;> simp [hF]
    rw [this]
    have P1 : Continuous (fun p : ℝ × ℝ => poly (g i) N1 (N1 * p.1) - z) :=
      ((poly_cont _ _).comp (by fun_prop)).sub continuous_const
    have P2 : Continuous (fun p : ℝ × ℝ => poly (g j) N2 (N2 * p.2) - z) :=
      ((poly_cont _ _).comp (by fun_prop)).sub continuous_const
    exact (Complex.continuous_ofReal.comp ((σc.comp P1).sub (σc.comp P2))).add
      ((Complex.continuous_ofReal.comp ((βc.comp P1).sub (βc.comp P2))).mul continuous_const)
  -- bounds along the polylines
  have conv : ∀ (a : ℕ) (N : ℕ), 0 < N → ∀ u ∈ Icc (0:ℝ) 1, ∃ k < N, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      poly (g a) N (N * u) = (1 - c) • g a k + c • g a (k+1) := by
    intro a N hN u hu
    have h1 : (0:ℝ) ≤ N * u := mul_nonneg (Nat.cast_nonneg _) hu.1
    have h2 : (N:ℝ) * u ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg _) hu.2
    obtain ⟨k, hk, k1, k2⟩ := exists_piece N hN _ h1 h2
    exact ⟨k, hk, N * u - k, by linarith, by linarith, poly_eval _ _ _ k hk k1 k2⟩
  have affine : ∀ (L : ℂ → ℝ), (∀ x y, L (x+y) = L x + L y) → (∀ (c:ℝ) x, L (c • x) = c * L x) →
      ∀ (x y : ℂ) (c : ℝ), L ((1 - c) • x + c • y - z) = (1 - c) * L (x - z) + c * L (y - z) := by
    intro L La Ls x y c
    have : (1 - c) • x + c • y - z = (1 - c) • (x - z) + c • (y - z) := by module
    rw [this, La, Ls, Ls]
  have small : ∀ (L : ℂ → ℝ), (∀ x y, L (x+y) = L x + L y) → (∀ (c:ℝ) x, L (c • x) = c * L x) →
      ∀ (a N : ℕ), 0 < N → (∀ k ≤ N, |L (g a k - z)| ≤ μ/3) → ∀ u ∈ Icc (0:ℝ) 1,
      |L (poly (g a) N (N * u) - z)| ≤ μ/3 := by
    intro L La Ls a N hN hb u hu
    obtain ⟨k, hk, c, c0, c1, ce⟩ := conv a N hN u hu
    rw [ce, affine L La Ls]
    have h1 := abs_le.1 (hb k hk.le)
    have h2 := abs_le.1 (hb (k+1) hk)
    have h3 : (0:ℝ) ≤ 1 - c := by linarith
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1.1 h3, mul_le_mul_of_nonneg_left h2.1 c0]
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 h3, mul_le_mul_of_nonneg_left h2.2 c0]
  have ends : ∀ (a N : ℕ), 0 < N → poly (g a) N (N * 0) = g a 0 ∧ poly (g a) N (N * 1) = g a N := by
    intro a N hN
    constructor
    · rw [mul_zero, poly_eval (g a) N 0 0 hN (by simp) (by simp)]
      simp
    · rw [mul_one]
      have h1 : ((N - 1 : ℕ) : ℝ) = (N:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [poly_eval (g a) N N (N-1) (by omega) (by rw [h1]; linarith) (by rw [h1]; linarith)]
      have h2 : N - 1 + 1 = N := by omega
      rw [h1, h2]
      have : (N:ℝ) - ((N:ℝ) - 1) = 1 := by ring
      rw [this]; simp
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have m1 : μ ≤ s := le_trans (min_le_left _ _) (min_le_left _ _)
  have m2 : μ ≤ 1 - s := le_trans (min_le_left _ _) (min_le_right _ _)
  have m3 : μ ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
  have m4 : μ ≤ 1 - t := le_trans (min_le_right _ _) (min_le_right _ _)
  have Bi := small β βadd βsmul i N1 N1pos (fun k hk => (vi k hk).1)
  have Sj := small σ σadd σsmul j N2 N2pos (fun k hk => (vj k hk).1)
  refine cross_meet F Fc ?_ ?_ ?_ ?_ ?_
  rotate_left
  · intro b hb
    have h1 := (vi 0 (Nat.zero_le _)).2.1 rfl
    have h2 := abs_le.1 (Sj b hb)
    show σ (poly (g i) N1 (N1 * 0) - z) - σ (poly (g j) N2 (N2 * b) - z) < 0
    rw [(ends i N1 N1pos).1]
    linarith [h2.1]
  · intro b hb
    have h1 := (vi N1 le_rfl).2.2 rfl
    have h2 := abs_le.1 (Sj b hb)
    show 0 < σ (poly (g i) N1 (N1 * 1) - z) - σ (poly (g j) N2 (N2 * b) - z)
    rw [(ends i N1 N1pos).2]
    linarith [h2.2]
  · intro a ha
    have h1 := (vj 0 (Nat.zero_le _)).2.1 rfl
    have h2 := abs_le.1 (Bi a ha)
    show 0 < β (poly (g i) N1 (N1 * a) - z) - β (poly (g j) N2 (N2 * 0) - z)
    rw [(ends j N2 N2pos).1]
    linarith [h2.1]
  · intro a ha
    have h1 := (vj N2 le_rfl).2.2 rfl
    have h2 := abs_le.1 (Bi a ha)
    show β (poly (g i) N1 (N1 * a) - z) - β (poly (g j) N2 (N2 * 1) - z) < 0
    rw [(ends j N2 N2pos).2]
    linarith [h2.2]
  -- the two polylines are disjoint because `q` is simple
  intro a ha b hb h0
  obtain ⟨k, hk, c, c0, c1, ce⟩ := conv i N1 N1pos a ha
  obtain ⟨l, hl, d, d0, d1, de⟩ := conv j N2 N2pos b hb
  set P1 := poly (g i) N1 (N1 * a) with hP1
  set P2 := poly (g j) N2 (N2 * b) with hP2
  have hP : P1 = P2 := by
    have r : σ (P1 - z) - σ (P2 - z) = 0 := congrArg Complex.re h0
    have m : β (P1 - z) - β (P2 - z) = 0 := congrArg Complex.im h0
    set y := P1 - P2 with hy
    have e1 : P1 - z = y + (P2 - z) := by rw [hy]; abel
    rw [e1, σadd] at r
    rw [e1, βadd] at m
    have r' : cr y f = 0 := by
      have : σ y = 0 := by linarith
      simp only [hσ] at this
      exact (div_eq_zero_iff.1 this).resolve_right D0
    have m' : cr e y = 0 := by
      have : β y = 0 := by linarith
      simp only [hβ] at this
      exact (div_eq_zero_iff.1 this).resolve_right D0
    have yr : D * y.re = 0 := by
      rw [hD]; unfold cr at r' m' ⊢
      linear_combination e.re * r' + f.re * m'
    have yi : D * y.im = 0 := by
      rw [hD]; unfold cr at r' m' ⊢
      linear_combination e.im * r' + f.im * m'
    have : y = 0 := Complex.ext ((mul_eq_zero.1 yr).resolve_left D0)
      ((mul_eq_zero.1 yi).resolve_left D0)
    exact sub_eq_zero.1 this
  -- indices in the subdivided walk
  set K := cut i + k with hK
  set L := cut j + l with hL
  have KM : K < cut (i+1) := by omega
  have LM : L < cut (j+1) := by omega
  have hM : cut W.m = q.m := by rw [hcm, hvq]
  have KM' : K < q.m := hM ▸ lt_of_lt_of_le KM (cle _ _ hi le_rfl)
  have LM' : L < q.m := hM ▸ lt_of_lt_of_le LM (cle _ _ hj le_rfl)
  -- closed index ranges of non-adjacent edges are disjoint modulo `q.m`
  have sep : ∀ a b : ℕ, a < b → b < W.m → (a+1) % W.m ≠ b → (b+1) % W.m ≠ a →
      ∀ x y, cut a ≤ x → x ≤ cut (a+1) → cut b ≤ y → y ≤ cut (b+1) → x % q.m ≠ y % q.m := by
    intro a b hab hbm n1 n2 x y x1 x2 y1 y2 heq
    have h1 : a + 1 < b := by
      rcases (Nat.succ_le_of_lt hab).lt_or_eq with h | h
      · exact h
      · exfalso; apply n1
        have : a + 1 = b := h
        rw [this, Nat.mod_eq_of_lt hbm]
    have h2 : cut (a+1) < cut b := cmono _ _ h1 hbm.le
    have h3 : cut (b+1) ≤ q.m := hM ▸ cle _ _ hbm le_rfl
    have xlt : x < q.m := by omega
    rw [Nat.mod_eq_of_lt xlt] at heq
    rcases (le_trans y2 h3).lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h] at heq; omega
    · rw [h, Nat.mod_self] at heq
      have a0 : a = 0 := by
        by_contra ha0
        have := cmono 0 a (Nat.pos_of_ne_zero ha0) (by omega)
        omega
      have bm : b + 1 = W.m := by
        by_contra hne
        have := cmono (b+1) W.m (by omega) le_rfl
        omega
      apply n2
      rw [bm, Nat.mod_self, a0]
  have sep' : ∀ x y, cut i ≤ x → x ≤ cut (i+1) → cut j ≤ y → y ≤ cut (j+1) →
      x % q.m ≠ y % q.m := by
    intro x y x1 x2 y1 y2
    rcases lt_or_gt_of_ne hij with h | h
    · exact sep i j h hj na1 na2 x y x1 x2 y1 y2
    · exact (sep j i h hi na2 na1 y x y1 y2 x1 x2).symm
  have KL : K ≠ L := by
    intro h
    exact sep' K L (by omega) KM.le (by omega) LM.le (by rw [h])
  have atq : ∀ x, q.at x = q.vertex ⟨x % q.m, Nat.mod_lt _ q.positive⟩ := fun x => rfl
  have atmod : ∀ x < q.m, ∀ y, q.vertex ⟨x, ‹_›⟩ = q.vertex ⟨x, ‹_›⟩ → y = y := fun _ _ _ _ => rfl
  have hsimp := hsimple.2.2 ⟨K, KM'⟩ ⟨L, LM'⟩ (by simpa [Fin.ext_iff] using KL)
  -- pull the common point back to the plane
  set y : Plane := Wrap.φ.symm P1 with hy
  have mem : ∀ (a m : ℕ) (c : ℝ), 0 ≤ c → c ≤ 1 →
      Wrap.φ.symm ((1 - c) • g a m + c • g a (m+1)) ∈
        segment ℝ (q.at (cut a + m)) (q.at (cut a + m + 1)) := by
    intro a m c c0 c1
    refine ⟨1 - c, c, by linarith, c0, by ring, ?_⟩
    simp only [hg, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have y1 : y ∈ segment ℝ (q.at K) (q.at (K+1)) := by
    rw [hy, ce]; exact mem i k c c0 c1
  have y2 : y ∈ segment ℝ (q.at L) (q.at (L+1)) := by
    rw [hy, hP, de]; exact mem j l d d0 d1
  have := hsimp ⟨y1, y2⟩
  obtain ⟨h1, h2⟩ := this
  have h1' : ∃ x, (x = K ∨ x = K + 1) ∧ y = q.at x := by
    rcases h1 with h | h
    · exact ⟨K, Or.inl rfl, h⟩
    · exact ⟨K+1, Or.inr rfl, h⟩
  have h2' : ∃ x, (x = L ∨ x = L + 1) ∧ y = q.at x := by
    rcases h2 with h | h
    · exact ⟨L, Or.inl rfl, h⟩
    · exact ⟨L+1, Or.inr rfl, h⟩
  obtain ⟨x1, hx1, ex1⟩ := h1'
  obtain ⟨x2, hx2, ex2⟩ := h2'
  have : q.at x1 = q.at x2 := ex1.symm.trans ex2
  rw [atq, atq] at this
  have := congrArg Fin.val (hsimple.2.1 this)
  exact sep' x1 x2 (by omega) (by omega) (by omega) (by omega) this

/-! ### The graph of elementary boundary segments -/

theorem φ_lin (x y : Plane) (l : ℝ) :
    Wrap.φ (AffineMap.lineMap x y l) = Wrap.φ x + l • (Wrap.φ y - Wrap.φ x) := by
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]; module

theorem main {n : ℕ} (p : Fin n → Plane) (hp : Function.Injective p)
    (W : BoundaryWalk) (hW : W.IsWeaklySimple) (hS : ∀ i, W.vertex i ∈ Set.range p)
    (x : Plane) (R : ℝ) (hdisk : Metric.closedBall x R ⊆ W.region)
    (hr : 0 < W.maxEdge) :
    ENNReal.ofReal (2 * R / W.maxEdge) ≤ opt p := by
  classical
  set V : Set (Fin n) := {a | p a ∈ range W.vertex} with hV
  set E : ℕ → Set Plane := fun i => segment ℝ (W.at i) (W.at (i+1)) with hE
  have atV : ∀ i, ∃ a ∈ V, p a = W.at i := by
    intro i
    obtain ⟨a, ha⟩ := hS ⟨i % W.m, Nat.mod_lt _ W.positive⟩
    exact ⟨a, ⟨_, ha.symm⟩, ha⟩
  let H : SimpleGraph (Fin n) :=
    { Adj := fun a b => a ≠ b ∧ a ∈ V ∧ b ∈ V ∧ (∃ i < W.m, p a ∈ E i ∧ p b ∈ E i) ∧
        ∀ c ∈ V, p c ∈ segment ℝ (p a) (p b) → c = a ∨ c = b
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2.1, h.2.1,
        (by obtain ⟨i, hi, h1, h2⟩ := h.2.2.2.1; exact ⟨i, hi, h2, h1⟩),
        fun c hc hm => (h.2.2.2.2 c hc (by rwa [segment_symm])).symm⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have maxE : ∀ i < W.m, ‖W.at i - W.at (i+1)‖ ≤ W.maxEdge := by
    intro i hi
    unfold BoundaryWalk.maxEdge
    exact Finset.le_sup' (fun i : Fin W.m => ‖W.at i.val - W.at (i.val + 1)‖)
      (Finset.mem_univ (⟨i, hi⟩ : Fin W.m))
  have param : ∀ i, ∀ y ∈ E i, ∃ l ∈ Icc (0:ℝ) 1, y = AffineMap.lineMap (W.at i) (W.at (i+1)) l := by
    intro i y hy
    rw [hE] at hy
    simp only [segment_eq_image_lineMap] at hy
    obtain ⟨l, hl, h⟩ := hy
    exact ⟨l, hl, h.symm⟩
  have hlen : ∀ a b, H.Adj a b → ‖p a - p b‖ ≤ W.maxEdge := by
    intro a b h
    obtain ⟨i, hi, h1, h2⟩ := h.2.2.2.1
    obtain ⟨l1, hl1, e1⟩ := param i _ h1
    obtain ⟨l2, hl2, e2⟩ := param i _ h2
    have : p a - p b = (l2 - l1) • (W.at i - W.at (i+1)) := by
      rw [e1, e2, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module
    rw [this, norm_smul]
    have : ‖l2 - l1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hl1.2, hl2.1], by linarith [hl1.1, hl2.2]⟩
    calc ‖l2 - l1‖ * ‖W.at i - W.at (i+1)‖ ≤ 1 * W.maxEdge :=
          mul_le_mul this (maxE i hi) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have htrace : W.trace = p '' V ∪ {z | ∃ a b, H.Adj a b ∧ z ∈ segment ℝ (p a) (p b)} := by
    apply subset_antisymm
    · rintro y ⟨i, hy⟩
      obtain ⟨u, hu, hyu⟩ := param i.val y hy
      obtain ⟨a0, a0V, a0e⟩ := atV i.val
      obtain ⟨a1, a1V, a1e⟩ := atV (i.val+1)
      by_cases hdeg : W.at i.val = W.at (i.val+1)
      · left
        refine ⟨a0, a0V, ?_⟩
        rw [a0e, hyu, ← hdeg, AffineMap.lineMap_same]
        rfl
      set ℓ := AffineMap.lineMap (k := ℝ) (W.at i.val) (W.at (i.val+1)) with hℓ
      have ℓinj : Function.Injective ℓ := AffineMap.lineMap_injective ℝ hdeg
      set S : Finset (Fin n) := Finset.univ.filter fun a => a ∈ V ∧ p a ∈ E i.val with hS'
      have hpar : ∀ a ∈ S, ∃ l ∈ Icc (0:ℝ) 1, p a = ℓ l := by
        intro a ha
        exact param _ _ (Finset.mem_filter.1 ha).2.2
      choose! τ hτ1 hτ2 using hpar
      have a0S : a0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, a0V, by
        rw [a0e]; exact left_mem_segment _ _ _⟩
      have a1S : a1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, a1V, by
        rw [a1e]; exact right_mem_segment _ _ _⟩
      have t0 : τ a0 = 0 := ℓinj (by rw [← hτ2 a0 a0S, a0e, hℓ, AffineMap.lineMap_apply_zero])
      have t1 : τ a1 = 1 := ℓinj (by rw [← hτ2 a1 a1S, a1e, hℓ, AffineMap.lineMap_apply_one])
      obtain ⟨a, ha, hamax⟩ := (S.filter fun a => τ a ≤ u).exists_max_image τ
        ⟨a0, Finset.mem_filter.2 ⟨a0S, by rw [t0]; exact hu.1⟩⟩
      obtain ⟨b, hb, hbmin⟩ := (S.filter fun a => u ≤ τ a).exists_min_image τ
        ⟨a1, Finset.mem_filter.2 ⟨a1S, by rw [t1]; exact hu.2⟩⟩
      rw [Finset.mem_filter] at ha hb
      have aV := (Finset.mem_filter.1 ha.1).2.1
      have bV := (Finset.mem_filter.1 hb.1).2.1
      by_cases hau : τ a = u
      · left
        exact ⟨a, aV, by rw [hτ2 a ha.1, hau, hyu]⟩
      right
      have alt : τ a < u := lt_of_le_of_ne ha.2 hau
      have ab : τ a < τ b := lt_of_lt_of_le alt hb.2
      have segpar : ∀ z, z ∈ segment ℝ (p a) (p b) ↔ ∃ l ∈ Icc (τ a) (τ b), z = ℓ l := by
        intro z
        rw [hτ2 a ha.1, hτ2 b hb.1, ← image_segment ℝ ℓ, segment_eq_Icc ab.le]
        constructor
        · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
        · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
      refine ⟨a, b, ⟨?_, aV, bV, ⟨i.val, i.isLt, (Finset.mem_filter.1 ha.1).2.2,
        (Finset.mem_filter.1 hb.1).2.2⟩, ?_⟩, ?_⟩
      · intro h; rw [h] at ab; exact lt_irrefl _ ab
      · intro c cV hc
        obtain ⟨l, hl, e⟩ := (segpar _).1 hc
        have cS : c ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, cV, by
          rw [e]
          have : l ∈ Icc (0:ℝ) 1 := ⟨le_trans (hτ1 a ha.1).1 hl.1, le_trans hl.2 (hτ1 b hb.1).2⟩
          rw [hE, hℓ]
          simp only [segment_eq_image_lineMap]
          exact ⟨l, this, rfl⟩⟩
        have el : τ c = l := ℓinj (by rw [← hτ2 c cS, e])
        rcases le_total (τ c) u with h | h
        · left
          have := hamax c (Finset.mem_filter.2 ⟨cS, h⟩)
          have : τ c = τ a := le_antisymm this (el ▸ hl.1)
          exact hp (by rw [hτ2 c cS, hτ2 a ha.1, this])
        · right
          have := hbmin c (Finset.mem_filter.2 ⟨cS, h⟩)
          have : τ c = τ b := le_antisymm (el ▸ hl.2) this
          exact hp (by rw [hτ2 c cS, hτ2 b hb.1, this])
      · exact (segpar _).2 ⟨u, ⟨alt.le, hb.2⟩, hyu⟩
    · rintro y (⟨a, ⟨k, hk⟩, rfl⟩ | ⟨a, b, h, hy⟩)
      · refine ⟨k, ?_⟩
        have : W.at k.val = p a := by
          rw [← hk]
          unfold BoundaryWalk.at
          congr 1
          exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
        rw [this]; exact left_mem_segment _ _ _
      · obtain ⟨i, hi, h1, h2⟩ := h.2.2.2.1
        exact ⟨⟨i, hi⟩, (convex_segment _ _).segment_subset h1 h2 hy⟩
  refine Wrap.opt_ge p hp V H (fun a b h => ⟨h.2.1, h.2.2.1⟩) _ hr hlen ?_
    (fun a ha c d h hm => h.2.2.2.2 a ha hm) W.trace htrace x R ?_
  · -- planarity
    intro a b c d hab hcd hne z hz1 hz2
    by_cases hzv : z ∈ p '' V
    · obtain ⟨v, vV, rfl⟩ := hzv
      exact ⟨v, hab.2.2.2.2 v vV hz1, hcd.2.2.2.2 v vV hz2, rfl⟩
    exfalso
    set w : ℕ → ℂ := fun i => Wrap.φ (W.at i) with hw
    have inner : ∀ a b, H.Adj a b → z ∈ segment ℝ (p a) (p b) →
        ∃ u : ℝ, 0 < u ∧ u < 1 ∧ z = AffineMap.lineMap (p a) (p b) u := by
      intro a b h hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      refine ⟨u, lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_, rfl⟩
      · intro h0
        exact hzv ⟨a, h.2.1, by rw [← h0, AffineMap.lineMap_apply_zero]⟩
      · intro h0
        exact hzv ⟨b, h.2.2.1, by rw [h0, AffineMap.lineMap_apply_one]⟩
    obtain ⟨u, u0, u1, zu⟩ := inner a b hab hz1
    obtain ⟨v, v0, v1, zv⟩ := inner c d hcd hz2
    have edge : ∀ a b, H.Adj a b → z ∈ segment ℝ (p a) (p b) →
        ∃ i < W.m, ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Wrap.φ z = w i + s • (w (i+1) - w i) ∧
          ∃ κ : ℝ, κ ≠ 0 ∧ Wrap.φ (p b) - Wrap.φ (p a) = κ • (w (i+1) - w i) := by
      intro a b h hz
      obtain ⟨i, hi, h1, h2⟩ := h.2.2.2.1
      have hzE : z ∈ E i := (convex_segment _ _).segment_subset h1 h2 hz
      obtain ⟨s, hs, es⟩ := param i z hzE
      obtain ⟨l1, _, e1⟩ := param i _ h1
      obtain ⟨l2, _, e2⟩ := param i _ h2
      have hs0 : 0 < s := by
        refine lt_of_le_of_ne hs.1 fun h0 => ?_
        obtain ⟨a', a'V, a'e⟩ := atV i
        exact hzv ⟨a', a'V, by rw [a'e, es, ← h0, AffineMap.lineMap_apply_zero]⟩
      have hs1 : s < 1 := by
        refine lt_of_le_of_ne hs.2 fun h0 => ?_
        obtain ⟨a', a'V, a'e⟩ := atV (i+1)
        exact hzv ⟨a', a'V, by rw [a'e, es, h0, AffineMap.lineMap_apply_one]⟩
      refine ⟨i, hi, s, hs0, hs1, by rw [es, φ_lin], l2 - l1, ?_, ?_⟩
      · intro h0
        have : l2 = l1 := by linarith
        exact h.1 (hp (by rw [e1, e2, this]))
      · rw [e1, e2, φ_lin, φ_lin]; simp only [hw]; module
    obtain ⟨i, hi, s, s0, s1, zs, κ, κ0, ek⟩ := edge a b hab hz1
    obtain ⟨j, hj, t, t0, t1, zt, κ', κ'0, ek'⟩ := edge c d hcd hz2
    by_cases hcr : cr (w (i+1) - w i) (w (j+1) - w j) = 0
    swap
    · exact no_cross W hW w (fun _ => rfl) i j hi hj s t s0 s1 t0 t1 (zs.symm.trans zt) hcr
    -- collinear overlapping elementary segments coincide
    set A := Wrap.φ (p a) with hA
    set B := Wrap.φ (p b) with hB
    set Cc := Wrap.φ (p c) with hCc
    set Dd := Wrap.φ (p d) with hDd
    have hBA : B - A ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hab.1 (hp (Wrap.φ.injective h0).symm)
    have hcr' : cr (B - A) (Dd - Cc) = 0 := by
      rw [ek, ek']
      have : cr (κ • (w (i+1) - w i)) (κ' • (w (j+1) - w j)) =
          κ * κ' * cr (w (i+1) - w i) (w (j+1) - w j) := by
        unfold cr
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
      rw [this, hcr, mul_zero]
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, Dd - Cc = μ • (B - A) := by
      have hn : (B - A).re * (B - A).re + (B - A).im * (B - A).im ≠ 0 := by
        have := (Complex.normSq_pos.2 hBA).ne'
        rwa [Complex.normSq_apply] at this
      refine ⟨((Dd - Cc).re * (B - A).re + (Dd - Cc).im * (B - A).im) /
        ((B - A).re * (B - A).re + (B - A).im * (B - A).im), ?_⟩
      unfold cr at hcr'
      apply Complex.ext
      · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
        linear_combination -(B - A).im * hcr'
      · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
        linear_combination (B - A).re * hcr'
    have zA : Wrap.φ z = A + u • (B - A) := by rw [zu, φ_lin]
    have zC : Wrap.φ z = Cc + v • (Dd - Cc) := by rw [zv, φ_lin]
    set sc := u - v * μ with hsc
    set sd := u + (1 - v) * μ with hsd
    have eC : Cc = A + sc • (B - A) := by
      have : Cc = Wrap.φ z - v • (Dd - Cc) := by rw [zC]; abel
      rw [this, zA, hμ, hsc]; module
    have eD : Dd = A + sd • (B - A) := by
      have : Dd = Cc + μ • (B - A) := by rw [← hμ]; abel
      rw [this, eC, hsc, hsd]; module
    have onAB : ∀ (m : ℝ) (y : Plane), Wrap.φ y = A + m • (B - A) → 0 ≤ m → m ≤ 1 →
        y ∈ segment ℝ (p a) (p b) := by
      intro m y e m0 m1
      apply Wrap.φ_mem_segment.1
      rw [segment_eq_image_lineMap]
      exact ⟨m, ⟨m0, m1⟩, by rw [AffineMap.lineMap_apply_module, e, hA, hB]; module⟩
    have endpt : ∀ (c' : Fin n) (m : ℝ), c' ∈ V → Wrap.φ (p c') = A + m • (B - A) →
        m ≤ 0 ∨ 1 ≤ m := by
      intro c' m cV e
      by_contra hc
      push Not at hc
      have := hab.2.2.2.2 c' cV (onAB m _ e hc.1.le hc.2.le)
      have smz : ∀ r : ℝ, r • (B - A) = 0 → r = 0 := fun r h =>
        (smul_eq_zero.1 h).resolve_right hBA
      rcases this with h | h
      · rw [h, ← hA] at e
        have : m • (B - A) = 0 := by
          have := congrArg (fun y => y - A) e
          simpa using this.symm
        linarith [smz m this]
      · rw [h, ← hB] at e
        have : (m - 1) • (B - A) = 0 := by
          have h2 : (m - 1) • (B - A) = A + m • (B - A) - B := by module
          rw [h2, ← e, sub_self]
        linarith [smz (m-1) this]
    have hc := endpt c sc hcd.2.1 (by rw [← hCc, eC])
    have hd := endpt d sd hcd.2.2.1 (by rw [← hDd, eD])
    have between : (sc < u ∧ u < sd) ∨ (sd < u ∧ u < sc) := by
      rcases lt_trichotomy μ 0 with h | h | h
      · right
        constructor
        · rw [hsd]; nlinarith
        · rw [hsc]; nlinarith
      · exfalso
        have : sc = u := by rw [hsc, h]; ring
        rcases hc with h' | h' <;> linarith
      · left
        constructor
        · rw [hsc]; nlinarith
        · rw [hsd]; nlinarith
    have inCD : ∀ (m : ℝ) (y : Plane), Wrap.φ y = A + m • (B - A) →
        (sc ≤ m ∧ m ≤ sd) ∨ (sd ≤ m ∧ m ≤ sc) → y ∈ segment ℝ (p c) (p d) := by
      intro m y e hm
      apply Wrap.φ_mem_segment.1
      have hne' : sd - sc ≠ 0 := by
        intro h
        rcases between with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      set τ := (m - sc) / (sd - sc) with hτ
      have hτm : τ * (sd - sc) = m - sc := div_mul_cancel₀ _ hne'
      have hτI : τ ∈ Icc (0:ℝ) 1 := by
        rcases between with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp' : 0 < sd - sc := by linarith
          rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩
          · exact ⟨div_nonneg (by linarith) hp'.le, (div_le_one hp').2 (by linarith)⟩
          · exfalso; linarith
        · have hn' : sd - sc < 0 := by linarith
          rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩
          · exfalso; linarith
          · exact ⟨div_nonneg_of_nonpos (by linarith) hn'.le,
              (div_le_one_of_neg hn').2 (by linarith)⟩
      rw [segment_eq_image_lineMap]
      refine ⟨τ, hτI, ?_⟩
      rw [AffineMap.lineMap_apply_module, e, ← hCc, ← hDd, eC, eD]
      have : m = sc + τ * (sd - sc) := by linarith
      rw [this]; module
    have key : (sc ≤ 0 ∧ 1 ≤ sd) ∨ (sd ≤ 0 ∧ 1 ≤ sc) := by
      rcases between with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        constructor
        · rcases hc with h | h
          · exact h
          · linarith
        · rcases hd with h | h
          · linarith
          · exact h
      · right
        constructor
        · rcases hd with h | h
          · exact h
          · linarith
        · rcases hc with h | h
          · linarith
          · exact h
    have a_cd : p a ∈ segment ℝ (p c) (p d) := by
      refine inCD 0 _ (by rw [← hA]; module) ?_
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, by linarith⟩
      · right; exact ⟨h1, by linarith⟩
    have b_cd : p b ∈ segment ℝ (p c) (p d) := by
      refine inCD 1 _ (by rw [← hB]; module) ?_
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by linarith, h2⟩
      · right; exact ⟨by linarith, h2⟩
    have ha := hcd.2.2.2.2 a hab.2.1 a_cd
    have hb := hcd.2.2.2.2 b hab.2.2.1 b_cd
    apply hne
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab.1
    · rw [ha, hb]
    · rw [ha, hb, Sym2.eq_swap]
    · exact absurd (ha.trans hb.symm) hab.1
  · -- the disk is covered by the polygon and its bounded faces
    intro z hz hzt
    have hodd : Odd (W.rayCrossings z) := by
      rcases hdisk hz with h | h
      · exact absurd h hzt
      · exact h
    set w : ℕ → ℂ := fun i => Wrap.φ (W.at i) with hw
    have wm : w W.m = w 0 := by
      simp only [hw]
      unfold BoundaryWalk.at
      simp
    have hodd' : Odd ((Finset.range W.m).filter
        fun i => Crosses (w i - Wrap.φ z) (w (i+1) - Wrap.φ z)).card := by
      have key : ∀ i, Crosses (w i - Wrap.φ z) (w (i+1) - Wrap.φ z) ↔
          (((z 1 < W.at i 1 ∧ W.at (i+1) 1 ≤ z 1) ∨ (z 1 < W.at (i+1) 1 ∧ W.at i 1 ≤ z 1)) ∧
          z 0 < W.at i 0 + (z 1 - W.at i 1) / (W.at (i+1) 1 - W.at i 1) *
            (W.at (i+1) 0 - W.at i 0)) := by
        intro i
        have re : ∀ y : Plane, (Wrap.φ y).re = y 0 := by
          intro y
          simp [Wrap.φ, Complex.orthonormalBasisOneI_repr_symm_apply]
        have im : ∀ y : Plane, (Wrap.φ y).im = y 1 := by
          intro y
          simp [Wrap.φ, Complex.orthonormalBasisOneI_repr_symm_apply]
        unfold Crosses
        simp only [hw, Complex.sub_re, Complex.sub_im, re, im]
        have e1 : (0 - (W.at i 1 - z 1)) / (W.at (i+1) 1 - z 1 - (W.at i 1 - z 1)) =
            (z 1 - W.at i 1) / (W.at (i+1) 1 - W.at i 1) := by
          congr 1 <;> ring
        have e2 : W.at (i+1) 0 - z 0 - (W.at i 0 - z 0) = W.at (i+1) 0 - W.at i 0 := by ring
        rw [e1, e2]
        simp only [sub_pos, sub_nonpos]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      have e : ((Finset.range W.m).filter
          fun i => Crosses (w i - Wrap.φ z) (w (i+1) - Wrap.φ z)).card = W.rayCrossings z := by
        unfold BoundaryWalk.rayCrossings
        symm
        refine Finset.card_bij (fun i _ => i.val) ?_ (fun a _ b _ h => Fin.ext h) ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_range.2 i.isLt, (key i.val).2 hi.2⟩
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          exact ⟨⟨k, hk.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (key k).1 hk.2⟩, rfl⟩
      rw [e]; exact hodd
    have hmem : ∀ y : ℂ, y ∈ Wrap.φ '' W.trace ↔ ∃ i < W.m, y ∈ segment ℝ (w i) (w (i+1)) := by
      intro y
      obtain ⟨y0, rfl⟩ := Wrap.φ.surjective y
      rw [Wrap.φ.injective.mem_set_image]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i.val, i.isLt, Wrap.φ_mem_segment.2 hi⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨⟨i, hi⟩, Wrap.φ_mem_segment.1 h⟩
    have hz' : Wrap.φ z ∉ Wrap.φ '' W.trace := by
      rwa [Wrap.φ.injective.mem_set_image]
    have hb := odd_bounded W.m w wm _ hmem (Wrap.φ z) hz' (by convert hodd')
    have hcomp : (Wrap.φ '' W.trace)ᶜ = Wrap.φ '' W.traceᶜ :=
      (image_compl_eq (f := Wrap.φ) ⟨Wrap.φ.injective, Wrap.φ.surjective⟩).symm
    have h2 := Wrap.φ.toHomeomorph.image_connectedComponentIn (s := W.traceᶜ) hzt
    have e : connectedComponentIn (Wrap.φ '' W.trace)ᶜ (Wrap.φ z) =
        Wrap.φ '' connectedComponentIn W.traceᶜ z := by
      rw [hcomp]; exact h2.symm
    rw [e] at hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall (Wrap.φ x)
    refine (isBounded_closedBall (x := x) (r := M)).subset fun y hy => ?_
    have := hM ⟨y, hy, rfl⟩
    rwa [mem_closedBall, Wrap.φ.dist_map] at this

end MinDilationTree.Sublinear.Dev.Lem4

namespace MinDilationTree.Sublinear.Supplement

open MinDilationTree.Sublinear

theorem chk_lemma_4 {n : ℕ} (p : Fin n → Plane) (hp : Function.Injective p)
    (W : BoundaryWalk) (hW : W.IsWeaklySimple) (hS : ∀ i, W.vertex i ∈ Set.range p)
    (x : Plane) (R : ℝ) (hdisk : Metric.closedBall x R ⊆ W.region) :
    ENNReal.ofReal (2 * R) / ENNReal.ofReal W.maxEdge ≤ opt p := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ENNReal.ofReal_of_nonpos (show 2 * R ≤ 0 by linarith), ENNReal.zero_div]
    exact bot_le
  rcases lt_or_ge 0 W.maxEdge with hr | hr
  · rw [← ENNReal.ofReal_div_of_pos hr]
    exact Dev.Lem4.main p hp W hW hS x R hdisk hr
  exfalso
  -- all edges are degenerate, so the polygon is a single point
  have hedge : ∀ i < W.m, W.at i = W.at (i+1) := by
    intro i hi
    have : ‖W.at i - W.at (i+1)‖ ≤ W.maxEdge := by
      unfold BoundaryWalk.maxEdge
      exact Finset.le_sup' (fun i : Fin W.m => ‖W.at i.val - W.at (i.val + 1)‖)
        (Finset.mem_univ (⟨i, hi⟩ : Fin W.m))
    have := norm_le_zero_iff.1 (le_trans this hr)
    exact sub_eq_zero.1 this
  have hall : ∀ i < W.m, W.at i = W.at 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← hedge i (by omega), ih (by omega)]
  have hall' : ∀ i ≤ W.m, W.at i = W.at 0 := by
    intro i hi
    rcases hi.lt_or_eq with h | h
    · exact hall i h
    · rw [h]
      unfold BoundaryWalk.at
      simp
  have hreg : W.region ⊆ {W.at 0} := by
    rintro y (⟨i, hi⟩ | hy)
    · rw [hall' _ i.isLt.le, hall' (i.val+1) i.isLt, segment_same] at hi
      exact hi
    · exfalso
      have : W.rayCrossings y = 0 := by
        unfold BoundaryWalk.rayCrossings
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h
        simp only [hall' _ i.isLt.le, hall' (i.val+1) i.isLt] at h
        rcases h.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact absurd (lt_of_lt_of_le a b) (lt_irrefl _)
      have hy' : Odd (W.rayCrossings y) := hy
      rw [this] at hy'
      exact Nat.not_odd_zero hy'
  have h1 : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self hR.le
  have h2 : x + EuclideanSpace.single 0 R ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_of_nonneg hR.le]
  have e1 := hreg (hdisk h1)
  have e2 := hreg (hdisk h2)
  rw [Set.mem_singleton_iff] at e1 e2
  have : EuclideanSpace.single (0 : Fin 2) R = 0 := by
    have := e2.trans e1.symm
    simpa using this
  have := congrArg (fun v : Plane => v 0) this
  simp at this
  linarith

end MinDilationTree.Sublinear.Supplement
end

theorem solution : type_of% @MinDilationTree.Sublinear.Supplement.chk_lemma_4 := @MinDilationTree.Sublinear.Supplement.chk_lemma_4

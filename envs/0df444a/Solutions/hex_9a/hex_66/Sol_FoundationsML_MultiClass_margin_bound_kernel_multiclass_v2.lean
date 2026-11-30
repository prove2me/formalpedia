-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_kernel_multiclass_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:49:08.224168+00:00
-- url     : https://prove2.me/submissions/fb83ad1c-4a19-431e-b2a2-25ec20f49e29

import Mathlib
import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_c1.hex_15.Def_FoundationsML_MultiClass_IsPDS
import Definitions.hex_16.hex_68.Def_FoundationsML_MultiClass_KernelHypothesisClass
import Theorems.hex_a9.hex_c1.Thm_FoundationsML_MultiClass_margin_loss_rademacher_le_proj1
import Theorems.hex_aa.hex_ba.Thm_FoundationsML_MultiClass_linear_class_empirical_rademacher_le
import Theorems.hex_59.hex_6b.Thm_FoundationsML_MultiClass_pi_measure_zero_of_related_pair
import Theorems.hex_ff.hex_a6.Thm_FoundationsML_MultiClass_slot_symmetrization_bound
import Theorems.hex_9e.hex_aa.Thm_FoundationsML_MultiClass_feature_map_essential_decomposition

open MeasureTheory FoundationsML.MultiClass

namespace Cor94

lemma mlf_mem (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : MarginLossFunction ρ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · constructor
    · have : t / ρ ≤ 1 := (div_le_one hρ).2 h2
      linarith
    · have : 0 < t / ρ := div_pos (lt_of_not_ge h1) hρ
      linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma mlf_lip (ρ : ℝ) (hρ : 0 < ρ) (s t : ℝ) :
    |MarginLossFunction ρ s - MarginLossFunction ρ t| ≤ (1 / ρ) * |s - t| := by
  -- Φρ = clamp(1 - x/ρ, 0, 1)
  have key : ∀ x, MarginLossFunction ρ x = max 0 (min 1 (1 - x / ρ)) := by
    intro x
    unfold MarginLossFunction
    split_ifs with h1 h2
    · have : x / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hρ.le
      rw [min_eq_left (by linarith)]
      simp
    · have h3 : x / ρ ≤ 1 := (div_le_one hρ).2 h2
      have h4 : 0 < x / ρ := div_pos (lt_of_not_ge h1) hρ
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · have h3 : 1 < x / ρ := (one_lt_div hρ).2 (lt_of_not_ge h2)
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [key, key]
  have h1 : |max 0 (min 1 (1 - s / ρ)) - max 0 (min 1 (1 - t / ρ))| ≤
      |(1 - s / ρ) - (1 - t / ρ)| := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_min_sub_min_le_max (1:ℝ) (1 - s / ρ) 1 (1 - t / ρ)
    simpa using this
  calc _ ≤ |(1 - s / ρ) - (1 - t / ρ)| := h1
    _ = (1 / ρ) * |s - t| := by
      rw [show (1 - s / ρ) - (1 - t / ρ) = (t - s) / ρ by ring, abs_div, abs_of_pos hρ,
        abs_sub_comm]
      ring

lemma mlf_measurable (ρ : ℝ) (hρ : 0 < ρ) : Measurable (MarginLossFunction ρ) := by
  have : LipschitzWith (Real.toNNReal (1 / ρ)) (MarginLossFunction ρ) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact mlf_lip ρ hρ s t
  exact this.continuous.measurable

/-- sSup over a finite nonempty set of labels, compared for two score functions. -/
lemma sSup_image_sub_le {k : ℕ} (s : Set (Fin k)) (hs : s.Nonempty) (g g' : Fin k → ℝ) (d : ℝ)
    (h : ∀ y ∈ s, |g y - g' y| ≤ d) :
    |sSup (g '' s) - sSup (g' '' s)| ≤ d := by
  have hf : s.Finite := s.toFinite
  have hb : ∀ g : Fin k → ℝ, BddAbove (g '' s) := fun g => (hf.image g).bddAbove
  have hne : ∀ g : Fin k → ℝ, (g '' s).Nonempty := fun g => hs.image g
  have one : ∀ g g' : Fin k → ℝ, (∀ y ∈ s, |g y - g' y| ≤ d) →
      sSup (g '' s) ≤ sSup (g' '' s) + d := by
    intro g g' h
    refine csSup_le (hne g) ?_
    rintro _ ⟨y, hy, rfl⟩
    have := le_csSup (hb g') ⟨y, hy, rfl⟩
    have := (abs_le.1 (h y hy)).2
    linarith
  rw [abs_le]
  constructor
  · have := one g' g (fun y hy => by rw [abs_sub_comm]; exact h y hy)
    linarith
  · have := one g g' h
    linarith

lemma margin_sub_le {X : Type*} {k : ℕ} (hk : 2 ≤ k) (h h' : X × Fin k → ℝ) (x : X) (y : Fin k)
    (d : ℝ) (hd : ∀ y', |h (x, y') - h' (x, y')| ≤ d) :
    |MarginFunction h x y - MarginFunction h' x y| ≤ 2 * d := by
  unfold MarginFunction
  have hs : ({y' : Fin k | y' ≠ y} : Set (Fin k)).Nonempty := by
    by_cases hy : (y : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have := sSup_image_sub_le {y' : Fin k | y' ≠ y} hs (fun y' => h (x, y')) (fun y' => h' (x, y')) d
    (fun y' _ => hd y')
  have h2 := hd y
  calc _ = |(h (x, y) - h' (x, y)) - (sSup ((fun y' => h (x, y')) '' {y' | y' ≠ y}) -
        sSup ((fun y' => h' (x, y')) '' {y' | y' ≠ y}))| := by ring_nf
    _ ≤ |h (x, y) - h' (x, y)| + |sSup ((fun y' => h (x, y')) '' {y' | y' ≠ y}) -
        sSup ((fun y' => h' (x, y')) '' {y' | y' ≠ y})| := abs_sub _ _
    _ ≤ 2 * d := by linarith

/-- measurability of `x ↦ ρ_h(x, f x)` from measurability of the sections. -/
lemma margin_measurable {X : Type*} [MeasurableSpace X] {k : ℕ} (g : X → Fin k → ℝ)
    (hg : ∀ y, Measurable fun x => g x y) (f : X → Fin k) (hf : Measurable f) :
    Measurable fun x => MarginFunction (fun q : X × Fin k => g q.1 q.2) x (f x) := by
  have hsec : ∀ y : Fin k, Measurable fun x =>
      MarginFunction (fun q : X × Fin k => g q.1 q.2) x y := by
    intro y
    unfold MarginFunction
    refine (hg y).sub ?_
    have : (fun x => sSup ((fun y' => g x y') '' {y' : Fin k | y' ≠ y})) =
        fun x => ⨆ y' : {y' : Fin k | y' ≠ y}, g x y' := by
      funext x; rw [sSup_image']
    simp only [this]
    exact Measurable.iSup fun y' => hg y'
  have hu : Measurable (Function.uncurry fun x y =>
      MarginFunction (fun q : X × Fin k => g q.1 q.2) x y) :=
    measurable_from_prod_countable_left (fun y => hsec y)
  exact hu.comp (measurable_id.prodMk hf)


section Setup
set_option linter.unusedSectionVars false
variable {X Hb : Type*} [MeasurableSpace X] [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]

/-- augmented feature space -/
abbrev EA (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] (m : ℕ) :=
  WithLp 2 (UniformSpace.Completion Hb × EuclideanSpace ℝ (Fin m ⊕ Fin m))

noncomputable def Psi {m : ℕ} (φ : X → UniformSpace.Completion Hb) (a : X → ℝ)
    (s : Fin m ⊕ Fin m) (x : X) : EA Hb m :=
  WithLp.toLp 2 (φ x, EuclideanSpace.single s (a x))

noncomputable def Psi0 {m : ℕ} (φ : X → UniformSpace.Completion Hb) (x : X) : EA Hb m :=
  WithLp.toLp 2 (φ x, 0)

noncomputable def loss {k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (f : X → Fin k) (W : Fin k → F) (v : X → F) (x : X) : ℝ :=
  MarginLossFunction ρ (MarginFunction (fun q : X × Fin k => (inner (𝕜 := ℝ) (W q.2) (v q.1) : ℝ))
    x (f x))

lemma inner_Psi {m : ℕ} (φ : X → UniformSpace.Completion Hb) (a : X → ℝ)
    (W : EA Hb m) (s : Fin m ⊕ Fin m) (x : X) :
    (inner (𝕜 := ℝ) W (Psi φ a s x) : ℝ) = inner (𝕜 := ℝ) W.fst (φ x) + a x * W.snd s := by
  simp [Psi, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right]

lemma inner_Psi0 {m : ℕ} (φ : X → UniformSpace.Completion Hb) (W : EA Hb m) (x : X) :
    (inner (𝕜 := ℝ) W (Psi0 φ x) : ℝ) = inner (𝕜 := ℝ) W.fst (φ x) := by
  simp [Psi0, WithLp.prod_inner_apply]

lemma norm_EA_sq {m : ℕ} (W : EA Hb m) : ‖W‖ ^ 2 = ‖W.fst‖ ^ 2 + ‖W.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 W

lemma norm_Psi {m : ℕ} (φ : X → UniformSpace.Completion Hb) (a : X → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hφa : ∀ x, 0 ≤ a x ∧ ‖φ x‖ ^ 2 + a x ^ 2 = r ^ 2) (s : Fin m ⊕ Fin m) (x : X) :
    ‖Psi φ a s x‖ = r := by
  have h := norm_EA_sq (Psi φ a s x)
  have : ‖(Psi φ a s x).snd‖ = |a x| := by
    simp [Psi]
  rw [this, sq_abs] at h
  have h' : (Psi φ a s x).fst = φ x := rfl
  rw [h', (hφa x).2] at h
  nlinarith [norm_nonneg (Psi φ a s x), sq_nonneg (‖Psi φ a s x‖ - r), sq_nonneg (‖Psi φ a s x‖ + r)]

lemma norm_Psi0_le {m : ℕ} (φ : X → UniformSpace.Completion Hb) (r : ℝ)
    (hφ : ∀ x, ‖φ x‖ ≤ r) (x : X) : ‖(Psi0 φ x : EA Hb m)‖ ≤ r := by
  have h := norm_EA_sq (Psi0 φ x : EA Hb m)
  have h1 : (Psi0 φ x : EA Hb m).fst = φ x := rfl
  have h2 : (Psi0 φ x : EA Hb m).snd = 0 := rfl
  rw [h1, h2, norm_zero] at h
  have : ‖(Psi0 φ x : EA Hb m)‖ ^ 2 ≤ r ^ 2 := by
    rw [h]; nlinarith [hφ x, norm_nonneg (φ x)]
  have hr : 0 ≤ r := (norm_nonneg _).trans (hφ x)
  nlinarith [norm_nonneg (Psi0 φ x : EA Hb m)]

lemma loss_mem {k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (hρ : 0 < ρ) (f : X → Fin k) (W : Fin k → F) (v : X → F) (x : X) :
    loss ρ f W v x ∈ Set.Icc (0 : ℝ) 1 := mlf_mem ρ hρ _

lemma loss_sub_le {k : ℕ} (hk : 2 ≤ k) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (hρ : 0 < ρ) (f : X → Fin k) (W W' : Fin k → F) (v : X → F) (x : X) (d : ℝ)
    (hd : ∀ y, ‖W y - W' y‖ * ‖v x‖ ≤ d) :
    |loss ρ f W v x - loss ρ f W' v x| ≤ (2 / ρ) * d := by
  unfold loss
  refine (mlf_lip ρ hρ _ _).trans ?_
  have := margin_sub_le hk (fun q : X × Fin k => (inner (𝕜 := ℝ) (W q.2) (v q.1) : ℝ))
    (fun q : X × Fin k => (inner (𝕜 := ℝ) (W' q.2) (v q.1) : ℝ)) x (f x) d (fun y' => by
      simp only
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (hd y'))
  calc (1 / ρ) * |_| ≤ (1 / ρ) * (2 * d) := by gcongr
    _ = (2 / ρ) * d := by ring

lemma loss_measurable {k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : ℝ) (hρ : 0 < ρ) (f : X → Fin k) (hf : Measurable f) (W : Fin k → F) (v : X → F)
    (hv : ∀ y, Measurable fun x => (inner (𝕜 := ℝ) (W y) (v x) : ℝ)) :
    Measurable (loss ρ f W v) :=
  (mlf_measurable ρ hρ).comp
    (margin_measurable (fun x y => (inner (𝕜 := ℝ) (W y) (v x) : ℝ)) hv f hf)


lemma loss_congr {k : ℕ} {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (ρ : ℝ) (f : X → Fin k) (W : Fin k → F) (W' : Fin k → F') (v : X → F) (v' : X → F') (x : X)
    (h : ∀ y, (inner (𝕜 := ℝ) (W y) (v x) : ℝ) = inner (𝕜 := ℝ) (W' y) (v' x)) :
    loss ρ f W v x = loss ρ f W' v' x := by
  unfold loss MarginFunction
  simp only [h]

/-- zero out the ghost (`inr`) coordinates -/
noncomputable def zeroR {m : ℕ} (W : EA Hb m) : EA Hb m :=
  WithLp.toLp 2 (W.fst, WithLp.toLp 2 (fun s => Sum.elim (fun i => W.snd (Sum.inl i))
    (fun _ => (0 : ℝ)) s))

lemma zeroR_fst {m : ℕ} (W : EA Hb m) : (zeroR W).fst = W.fst := rfl

lemma zeroR_snd_inl {m : ℕ} (W : EA Hb m) (i : Fin m) : (zeroR W).snd (Sum.inl i) = W.snd (Sum.inl i) :=
  rfl

lemma zeroR_snd_inr {m : ℕ} (W : EA Hb m) (i : Fin m) : (zeroR W).snd (Sum.inr i) = 0 := rfl

lemma norm_zeroR_le {m : ℕ} (W : EA Hb m) : ‖zeroR W‖ ≤ ‖W‖ := by
  have h1 := norm_EA_sq (zeroR W)
  have h2 := norm_EA_sq W
  have h3 : ‖(zeroR W).snd‖ ≤ ‖W.snd‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro s _
    rcases s with i | i
    · rw [zeroR_snd_inl]
    · rw [zeroR_snd_inr]; simp; positivity
  rw [zeroR_fst] at h1
  have : ‖zeroR W‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    rw [h1, h2]; gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

/-- the coordinate swap of slots `inl i ↔ inr i` for `τ i = false` -/
def swapFun {m : ℕ} (τ : Fin m → Bool) : Fin m ⊕ Fin m → Fin m ⊕ Fin m
  | Sum.inl i => if τ i then Sum.inl i else Sum.inr i
  | Sum.inr i => if τ i then Sum.inr i else Sum.inl i

lemma swapFun_invol {m : ℕ} (τ : Fin m → Bool) : Function.Involutive (swapFun τ) := by
  intro s
  rcases s with i | i <;> cases h : τ i <;> simp [swapFun, h]

noncomputable def swapPerm {m : ℕ} (τ : Fin m → Bool) : Equiv.Perm (Fin m ⊕ Fin m) :=
  Function.Involutive.toPerm _ (swapFun_invol τ)

noncomputable def swapW {m : ℕ} (τ : Fin m → Bool) (W : EA Hb m) : EA Hb m :=
  WithLp.toLp 2 (W.fst, LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (swapPerm τ) W.snd)

lemma swapW_snd {m : ℕ} (τ : Fin m → Bool) (W : EA Hb m) (s : Fin m ⊕ Fin m) :
    (swapW τ W).snd s = W.snd (swapFun τ s) := by
  simp [swapW, LinearIsometryEquiv.piLpCongrLeft_apply, swapPerm]

lemma norm_swapW {m : ℕ} (τ : Fin m → Bool) (W : EA Hb m) : ‖swapW τ W‖ = ‖W‖ := by
  have h1 := norm_EA_sq (swapW τ W)
  have h2 := norm_EA_sq W
  have h3 : ‖(swapW τ W).snd‖ = ‖W.snd‖ := by
    show ‖LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (swapPerm τ) W.snd‖ = _
    exact LinearIsometryEquiv.norm_map _ _
  have h4 : (swapW τ W).fst = W.fst := rfl
  rw [h3, h4, ← h2] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)).1 h1


lemma norm_EA_le {m : ℕ} (v : EA Hb m) : ‖v‖ ≤ ‖v.fst‖ + ‖v.snd‖ := by
  have h := norm_EA_sq v
  have : ‖v‖ ^ 2 ≤ (‖v.fst‖ + ‖v.snd‖) ^ 2 := by
    rw [h]; nlinarith [norm_nonneg v.fst, norm_nonneg v.snd]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this

lemma approx_EA {m : ℕ} (H0 : Submodule ℝ (UniformSpace.Completion Hb))
    (Q : Set (UniformSpace.Completion Hb)) (hdense : (H0 : Set _) ⊆ closure Q)
    (Λ : ℝ) (hΛ : 0 < Λ) (W : EA Hb m) (hW1 : W.fst ∈ H0) (hW2 : ‖W‖ ≤ Λ)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ u ∈ Q, ∃ t : Fin m ⊕ Fin m → ℚ,
      ‖(WithLp.toLp 2 (u, WithLp.toLp 2 (fun s => (t s : ℝ))) : EA Hb m)‖ ≤ Λ ∧
      ‖(WithLp.toLp 2 (u, WithLp.toLp 2 (fun s => (t s : ℝ))) : EA Hb m) - W‖ ≤ 2 * θ * Λ := by
  set c : ℝ := 1 - θ with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  set η : ℝ := θ * Λ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hmem : c • W.fst ∈ H0 := H0.smul_mem c hW1
  obtain ⟨u, huQ, hu⟩ := Metric.mem_closure_iff.1 (hdense hmem) η hη0
  set η' : ℝ := η / (2 * m + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  have hrat : ∀ s : Fin m ⊕ Fin m, ∃ t : ℚ, |(t : ℝ) - c * W.snd s| < η' := by
    intro s
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show c * W.snd s - η' < c * W.snd s + η' by linarith)
    exact ⟨t, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose t ht using hrat
  set q : EA Hb m := WithLp.toLp 2 (u, WithLp.toLp 2 (fun s => (t s : ℝ))) with hq
  have hqfst : q.fst = u := rfl
  have hqsnd : ∀ s, q.snd s = t s := fun s => rfl
  have hd1 : ‖(q - c • W).fst‖ ≤ η := by
    have : (q - c • W).fst = u - c • W.fst := by
      simp [hqfst]
    rw [this, ← dist_eq_norm, dist_comm]; exact hu.le
  have hd2 : ‖(q - c • W).snd‖ ≤ η := by
    rw [EuclideanSpace.norm_eq]
    have hs : ∀ s, ‖(q - c • W).snd s‖ ^ 2 ≤ η' ^ 2 := by
      intro s
      have : (q - c • W).snd s = (t s : ℝ) - c * W.snd s := by
        simp [hqsnd]
      rw [this, Real.norm_eq_abs, sq_abs]
      have := ht s
      nlinarith [abs_nonneg ((t s : ℝ) - c * W.snd s), sq_abs ((t s : ℝ) - c * W.snd s)]
    have hsum : ∑ s, ‖(q - c • W).snd s‖ ^ 2 ≤ η ^ 2 := by
      calc ∑ s, ‖(q - c • W).snd s‖ ^ 2 ≤ ∑ _s : Fin m ⊕ Fin m, η' ^ 2 :=
            Finset.sum_le_sum fun s _ => hs s
        _ = (2 * m) * η' ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ η ^ 2 := by
            rw [hη', div_pow]
            have h1 : (0:ℝ) < (2 * m + 1) ^ 2 := by positivity
            rw [mul_div_assoc', div_le_iff₀ h1]
            have : (2 * (m:ℝ)) ≤ (2 * m + 1) ^ 2 := by nlinarith
            nlinarith [sq_nonneg η]
    calc √(∑ s, ‖(q - c • W).snd s‖ ^ 2) ≤ √(η ^ 2) := Real.sqrt_le_sqrt hsum
      _ = η := Real.sqrt_sq hη0.le
  have hqc : ‖q - c • W‖ ≤ θ * Λ := by
    calc ‖q - c • W‖ ≤ ‖(q - c • W).fst‖ + ‖(q - c • W).snd‖ := norm_EA_le _
      _ ≤ η + η := add_le_add hd1 hd2
      _ = θ * Λ := by rw [hη]; ring
  have hcW : ‖c • W‖ ≤ c * Λ := by
    rw [norm_smul, Real.norm_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left hW2 hc0
  refine ⟨u, huQ, t, ?_, ?_⟩
  · show ‖q‖ ≤ Λ
    calc ‖q‖ = ‖(q - c • W) + c • W‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - c • W‖ + ‖c • W‖ := norm_add_le _ _
      _ ≤ θ * Λ + c * Λ := add_le_add hqc hcW
      _ = Λ := by rw [hc]; ring
  · show ‖q - W‖ ≤ 2 * θ * Λ
    calc ‖q - W‖ = ‖(q - c • W) + (c • W - W)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q - c • W‖ + ‖c • W - W‖ := norm_add_le _ _
      _ ≤ θ * Λ + θ * Λ := by
          refine add_le_add hqc ?_
          have : c • W - W = (-θ) • W := by rw [hc]; module
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ]
          exact mul_le_mul_of_nonneg_left hW2 hθ.le
      _ = 2 * θ * Λ := by ring


lemma swapFun_inl {m : ℕ} (τ : Fin m → Bool) (i : Fin m) :
    swapFun τ (Sum.inl i) = if τ i then Sum.inl i else Sum.inr i := rfl

lemma swapFun_inr {m : ℕ} (τ : Fin m → Bool) (i : Fin m) :
    swapFun τ (Sum.inr i) = if τ i then Sum.inr i else Sum.inl i := rfl

/-- the parameter set -/
def Θset (k m : ℕ) (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (Λ : ℝ) :
    Set (Fin k → EA Hb m) := {W | ∀ y, (W y).fst ∈ H0 ∧ ‖W y‖ ≤ Λ}

noncomputable def ℓf {k m : ℕ} (ρ : ℝ) (f : X → Fin k) (φ : X → UniformSpace.Completion Hb)
    (a : X → ℝ) (W : Fin k → EA Hb m) (s : Fin m ⊕ Fin m) (x : X) : ℝ :=
  loss ρ f W (Psi φ a s) x

noncomputable def ef {k m : ℕ} (D : Measure X) (ρ : ℝ) (f : X → Fin k)
    (φ : X → UniformSpace.Completion Hb) (W : Fin k → EA Hb m) : ℝ :=
  ∫ x, loss ρ f W (Psi0 φ) x ∂D

lemma h1_lem {k m : ℕ} (D : Measure X) (ρ : ℝ) (f : X → Fin k)
    (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (Λ : ℝ)
    (φ : X → UniformSpace.Completion Hb) (a : X → ℝ) :
    ∀ p ∈ (Θset k m H0 Λ : Set (Fin k → EA Hb m)), ∃ q ∈ Θset k m H0 Λ,
      (∀ i, ℓf ρ f φ a q (Sum.inl i) = ℓf ρ f φ a p (Sum.inl i)) ∧
      ∀ i, ef D ρ f φ p ≤ ∫ x, ℓf ρ f φ a q (Sum.inr i) x ∂D := by
  intro W hW
  refine ⟨fun y => zeroR (W y), fun y => ⟨(hW y).1, (norm_zeroR_le _).trans (hW y).2⟩, ?_, ?_⟩
  · intro i; funext x
    apply loss_congr; intro y
    rw [inner_Psi, inner_Psi, zeroR_fst, zeroR_snd_inl]
  · intro i
    apply le_of_eq
    unfold ef ℓf
    congr 1; funext x
    apply loss_congr; intro y
    rw [inner_Psi0, inner_Psi, zeroR_fst, zeroR_snd_inr, mul_zero, add_zero]

lemma h2_lem {k m : ℕ} (ρ : ℝ) (f : X → Fin k)
    (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (Λ : ℝ)
    (φ : X → UniformSpace.Completion Hb) (a : X → ℝ) :
    ∀ τ : Fin m → Bool, ∀ p ∈ (Θset k m H0 Λ : Set (Fin k → EA Hb m)), ∃ q ∈ Θset k m H0 Λ,
      ∀ i, ℓf ρ f φ a q (Sum.inl i) = ℓf ρ f φ a p (if τ i then Sum.inl i else Sum.inr i) ∧
        ℓf ρ f φ a q (Sum.inr i) = ℓf ρ f φ a p (if τ i then Sum.inr i else Sum.inl i) := by
  intro τ W hW
  refine ⟨fun y => swapW τ (W y), fun y => ⟨(hW y).1, (norm_swapW _ _).le.trans (hW y).2⟩, ?_⟩
  intro i
  constructor
  · funext x
    apply loss_congr; intro y
    rw [inner_Psi, inner_Psi, swapW_snd, swapFun_inl]; rfl
  · funext x
    apply loss_congr; intro y
    rw [inner_Psi, inner_Psi, swapW_snd, swapFun_inr]; rfl

lemma hℓm_lem {k m : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (f : X → Fin k) (hf : Measurable f)
    (φ : X → UniformSpace.Completion Hb) (a : X → ℝ)
    (hφm : ∀ u, Measurable (fun x => (inner (𝕜 := ℝ) u (φ x) : ℝ))) (ha : Measurable a)
    (W : Fin k → EA Hb m) (s : Fin m ⊕ Fin m) : Measurable (ℓf ρ f φ a W s) := by
  apply loss_measurable ρ hρ f hf
  intro y
  have : (fun x => (inner (𝕜 := ℝ) (W y) (Psi φ a s x) : ℝ)) =
      fun x => (inner (𝕜 := ℝ) (W y).fst (φ x) : ℝ) + a x * (W y).snd s :=
    funext fun x => inner_Psi φ a (W y) s x
  rw [this]
  exact (hφm _).add (ha.mul_const _)

lemma loss0_measurable {k m : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (f : X → Fin k) (hf : Measurable f)
    (φ : X → UniformSpace.Completion Hb)
    (hφm : ∀ u, Measurable (fun x => (inner (𝕜 := ℝ) u (φ x) : ℝ)))
    (W : Fin k → EA Hb m) : Measurable (loss ρ f W (Psi0 φ)) := by
  apply loss_measurable ρ hρ f hf
  intro y
  have : (fun x => (inner (𝕜 := ℝ) (W y) ((Psi0 φ x : EA Hb m)) : ℝ)) =
      fun x => (inner (𝕜 := ℝ) (W y).fst (φ x) : ℝ) :=
    funext fun x => inner_Psi0 φ (W y) x
  rw [this]
  exact hφm _


/-- countable parametrisation of the dense subset -/
noncomputable def gmap {k m : ℕ} (Q : Set (UniformSpace.Completion Hb))
    (c : Fin k → Q × (Fin m ⊕ Fin m → ℚ)) : Fin k → EA Hb m :=
  fun y => WithLp.toLp 2 (((c y).1 : UniformSpace.Completion Hb),
    WithLp.toLp 2 (fun s => (((c y).2 s : ℚ) : ℝ)))

lemma h3_lem {k m : ℕ} (hk : 2 ≤ k) (D : Measure X) [IsProbabilityMeasure D]
    (ρ : ℝ) (hρ : 0 < ρ) (f : X → Fin k) (hf : Measurable f)
    (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (Q : Set (UniformSpace.Completion Hb))
    (hQH0 : Q ⊆ H0) (hdense : (H0 : Set _) ⊆ closure Q) (Λ : ℝ) (hΛ : 0 < Λ)
    (φ : X → UniformSpace.Completion Hb) (a : X → ℝ)
    (hφm : ∀ u, Measurable (fun x => (inner (𝕜 := ℝ) u (φ x) : ℝ)))
    (r : ℝ) (hr : 0 < r) (hφa : ∀ x, 0 ≤ a x ∧ ‖φ x‖ ^ 2 + a x ^ 2 = r ^ 2) :
    ∀ p ∈ (Θset k m H0 Λ : Set (Fin k → EA Hb m)), ∀ ε > 0,
      ∃ q ∈ Set.range (gmap (k := k) (m := m) Q) ∩ Θset k m H0 Λ,
        (∀ s x, |ℓf ρ f φ a q s x - ℓf ρ f φ a p s x| ≤ ε) ∧
        |ef D ρ f φ q - ef D ρ f φ p| ≤ ε := by
  intro W hW ε hε
  set θ : ℝ := min (1 / 2) (ε * ρ / (4 * Λ * r + 1)) with hθdef
  have hden : 0 < 4 * Λ * r + 1 := by positivity
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hθ2 : θ * (4 * Λ * r + 1) ≤ ε * ρ := by
    have := min_le_right (1 / 2 : ℝ) (ε * ρ / (4 * Λ * r + 1))
    rw [← hθdef] at this
    calc θ * (4 * Λ * r + 1) ≤ ε * ρ / (4 * Λ * r + 1) * (4 * Λ * r + 1) := by gcongr
      _ = ε * ρ := div_mul_cancel₀ _ hden.ne'
  have hbound : (2 / ρ) * (2 * θ * Λ * r) ≤ ε := by
    rw [show (2 / ρ) * (2 * θ * Λ * r) = (4 * θ * Λ * r) / ρ by ring, div_le_iff₀ hρ]
    nlinarith
  have happ := fun y => approx_EA (m := m) H0 Q hdense Λ hΛ (W y) (hW y).1 (hW y).2 θ hθ hθ1
  choose u hu t ht1 ht2 using happ
  set q : Fin k → EA Hb m := gmap Q (fun y => (⟨u y, hu y⟩, t y)) with hq
  have hqW : ∀ y, ‖q y - W y‖ ≤ 2 * θ * Λ := ht2
  have hd : ∀ y (v : EA Hb m), ‖v‖ ≤ r → ‖q y - W y‖ * ‖v‖ ≤ 2 * θ * Λ * r := by
    intro y v hv
    exact mul_le_mul (hqW y) hv (norm_nonneg _) (by positivity)
  have hφr : ∀ x, ‖φ x‖ ≤ r := by
    intro x
    have h := (hφa x).2
    nlinarith [sq_nonneg (a x), norm_nonneg (φ x), sq_nonneg (‖φ x‖ - r)]
  refine ⟨q, ⟨⟨_, rfl⟩, fun y => ⟨hQH0 (hu y), ht1 y⟩⟩, ?_, ?_⟩
  · intro s x
    refine (loss_sub_le hk ρ hρ f q W (Psi φ a s) x _ ?_).trans hbound
    intro y
    exact hd y _ (norm_Psi φ a r hr.le hφa s x).le
  · unfold ef
    have hint : ∀ V : Fin k → EA Hb m, Integrable (loss ρ f V (Psi0 φ)) D := fun V =>
      Integrable.of_mem_Icc 0 1 (loss0_measurable ρ hρ f hf φ hφm V).aemeasurable
        (ae_of_all _ fun x => loss_mem ρ hρ f V _ x)
    rw [← integral_sub (hint q) (hint W), ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := D)
      (f := fun x => loss ρ f q (Psi0 φ) x - loss ρ f W (Psi0 φ) x) (C := ε)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        refine (loss_sub_le hk ρ hρ f q W (Psi0 φ) x _ ?_).trans hbound
        intro y
        exact hd y _ (norm_Psi0_le φ r hφr x))
    simpa using this


lemma erc_mono {Z : Type*} {m : ℕ} (G1 G2 : Set (Z → ℝ)) (S : Fin m → Z) (h12 : G1 ⊆ G2)
    (hne : G1.Nonempty)
    (hbdd : ∀ σ : Fin m → Bool, BddAbove ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G2)) :
    EmpiricalRademacherComplexity G1 S ≤ EmpiricalRademacherComplexity G2 S := by
  unfold EmpiricalRademacherComplexity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro σ _
  exact csSup_le_csSup (hbdd σ) (hne.image _) (Set.image_mono h12)

lemma hB_lem {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (ρ : ℝ) (hρ : 0 < ρ) (f : X → Fin k)
    (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (Λ : ℝ) (hΛ : 0 < Λ)
    (φ : X → UniformSpace.Completion Hb) (a : X → ℝ)
    (r : ℝ) (hr : 0 < r) (hφa : ∀ x, 0 ≤ a x ∧ ‖φ x‖ ^ 2 + a x ^ 2 = r ^ 2)
    (sd : Fin m → Fin m ⊕ Fin m) (S : Fin m → X) :
    (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓf ρ f φ a p (sd i) (S i)) ''
          (Θset k m H0 Λ : Set (Fin k → EA Hb m))) ≤
      (2 * (k : ℝ) / ρ) * Real.sqrt (r ^ 2 * Λ ^ 2 / m) := by
  let v : Fin m → EA Hb m := fun j => Psi φ a (sd j) (S j)
  have hv : ∀ j, ‖v j‖ = r := fun j => norm_Psi φ a r hr.le hφa (sd j) (S j)
  let H' : Set (Fin m × Fin k → ℝ) :=
    (fun W : Fin k → EA Hb m => fun q : Fin m × Fin k => (inner (𝕜 := ℝ) (W q.2) (v q.1) : ℝ)) ''
      Θset k m H0 Λ
  let f' : Fin m → Fin k := fun j => f (S j)
  have hstep1 : (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓf ρ f φ a p (sd i) (S i)) ''
          (Θset k m H0 Λ : Set (Fin k → EA Hb m))) =
      EmpiricalRademacherComplexity
        {g : Fin m → ℝ | ∃ h ∈ H', g = fun x => MarginLossFunction ρ (MarginFunction h x (f' x))}
        id := by
    unfold EmpiricalRademacherComplexity
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact ⟨_, ⟨_, ⟨W, hW, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨g, ⟨h, ⟨W, hW, rfl⟩, rfl⟩, rfl⟩
      exact ⟨W, hW, rfl⟩
  have hHb : ∃ M : ℝ, ∀ h ∈ H', ∀ z, |h z| ≤ M := by
    refine ⟨Λ * r, ?_⟩
    rintro h ⟨W, hW, rfl⟩ z
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv]
    exact mul_le_mul_of_nonneg_right (hW z.2).2 hr.le
  have hK1a := margin_loss_rademacher_le_proj1 k hk H' hHb f' ρ hρ m id
  let L : Set (Fin m → ℝ) :=
    {g | ∃ w : EA Hb m, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (v x) : ℝ)}
  have hsub : Proj1 H' ⊆ L := by
    rintro g ⟨h, ⟨W, hW, rfl⟩, y, rfl⟩
    exact ⟨W y, (hW y).2, rfl⟩
  have h0 : (0 : Fin k → EA Hb m) ∈ Θset k m H0 Λ := fun y => ⟨by simp, by simp [hΛ.le]⟩
  have hne : (Proj1 H').Nonempty :=
    ⟨_, ⟨_, ⟨0, h0, rfl⟩, ⟨0, by omega⟩, rfl⟩⟩
  have hbdd : ∀ σ : Fin m → Bool, BddAbove ((fun g : Fin m → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (id i)) '' L) := by
    intro σ
    refine ⟨Λ * r, ?_⟩
    rintro z ⟨g, ⟨w, hw, rfl⟩, rfl⟩
    have hterm : ∀ i, (if σ i then (1 : ℝ) else -1) * (inner (𝕜 := ℝ) w (v (id i)) : ℝ) ≤ Λ * r := by
      intro i
      have hb : |(inner (𝕜 := ℝ) w (v (id i)) : ℝ)| ≤ Λ * r := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hv]
        exact mul_le_mul_of_nonneg_right hw hr.le
      split_ifs
      · linarith [le_abs_self (inner (𝕜 := ℝ) w (v (id i)) : ℝ)]
      · linarith [neg_abs_le (inner (𝕜 := ℝ) w (v (id i)) : ℝ)]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    calc (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (inner (𝕜 := ℝ) w (v (id i)) : ℝ)
        ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, Λ * r := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
      _ = Λ * r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hmono := erc_mono (Proj1 H') L id hsub hne hbdd
  have hK1b := linear_class_empirical_rademacher_le v m hm id r Λ hr.le hΛ.le
    (fun i => (hv i).le)
  rw [hstep1]
  refine hK1a.trans ?_
  have hc : 0 ≤ 2 * (k : ℝ) / ρ := by positivity
  exact mul_le_mul_of_nonneg_left (hmono.trans hK1b) hc


lemma groupnorm_le {k : ℕ} (p Λ : ℝ) (hp : 1 ≤ p) (W : Fin k → Hb) (h : GroupNormLp p W ≤ Λ)
    (l : Fin k) : ‖W l‖ ≤ Λ := by
  unfold GroupNormLp at h
  have hp0 : 0 < p := by linarith
  have h1 : ‖W l‖ ^ p ≤ ∑ j, ‖W j‖ ^ p :=
    Finset.single_le_sum (f := fun j => ‖W j‖ ^ p) (fun j _ => by positivity) (Finset.mem_univ l)
  have h2 : (‖W l‖ ^ p) ^ (1 / p) ≤ (∑ j, ‖W j‖ ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (by positivity) h1 (by positivity)
  rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'] at h2
  rw [one_div] at h
  exact h2.trans h

lemma risk_le_integral {k : ℕ} (D : Measure X) [IsProbabilityMeasure D] (ρ : ℝ) (hρ : 0 < ρ)
    (f : X → Fin k) (h : X × Fin k → ℝ)
    (hmeas : Measurable fun x => MarginFunction h x (f x)) :
    GeneralizationError D f h ≤ ∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D := by
  unfold GeneralizationError
  have hs : MeasurableSet {x | MarginFunction h x (f x) ≤ 0} :=
    measurableSet_le hmeas measurable_const
  rw [show (D {x | MarginFunction h x (f x) ≤ 0}).toReal = D.real {x | MarginFunction h x (f x) ≤ 0}
    from rfl, ← integral_indicator_one hs]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hs)
  · exact Integrable.of_mem_Icc 0 1 ((mlf_measurable ρ hρ).comp hmeas).aemeasurable
      (ae_of_all _ fun x => mlf_mem ρ hρ _)
  · intro x
    by_cases hx : x ∈ {x | MarginFunction h x (f x) ≤ 0}
    · rw [Set.indicator_of_mem hx]
      have hx' : MarginFunction h x (f x) ≤ 0 := hx
      simp [MarginLossFunction, hx']
    · rw [Set.indicator_of_notMem hx]
      exact (mlf_mem ρ hρ _).1

lemma dominate {k m : ℕ} (D : Measure X) (ρ : ℝ) (f : X → Fin k) (Φ : X → Hb)
    (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (φ : X → UniformSpace.Completion Hb)
    (a : X → ℝ) (Rel : X → X → Prop) (Λ : ℝ) (W0 : Fin k → Hb) (hW0 : ∀ y, ‖W0 y‖ ≤ Λ)
    (hdec : ∀ w : Hb, ∃ u ∈ H0, ‖u‖ ≤ ‖w‖ ∧
        (∀ᵐ x ∂D, (inner (𝕜 := ℝ) w (Φ x) : ℝ) = inner (𝕜 := ℝ) u (φ x)) ∧
        ∀ (n : ℕ) (z : Fin n → X), (∀ i j, i ≠ j → ¬ Rel (z i) (z j)) →
          ∃ c : Fin n → ℝ, ‖u‖ ^ 2 + ∑ i, c i ^ 2 ≤ ‖w‖ ^ 2 ∧
            ∀ i, (inner (𝕜 := ℝ) w (Φ (z i)) : ℝ) = inner (𝕜 := ℝ) u (φ (z i)) + c i * a (z i))
    (S : Fin m → X) (hS : ∀ i j, i ≠ j → ¬ Rel (S i) (S j)) :
    ∃ W ∈ (Θset k m H0 Λ : Set (Fin k → EA Hb m)),
      ef D ρ f φ W = ∫ x, MarginLossFunction ρ (MarginFunction
        (fun xy : X × Fin k => (inner (𝕜 := ℝ) (W0 xy.2) (Φ xy.1) : ℝ)) x (f x)) ∂D ∧
      ∀ i, ℓf ρ f φ a W (Sum.inl i) (S i) = MarginLossFunction ρ (MarginFunction
        (fun xy : X × Fin k => (inner (𝕜 := ℝ) (W0 xy.2) (Φ xy.1) : ℝ)) (S i) (f (S i))) := by
  choose u hu hun hae hfin using fun y => hdec (W0 y)
  choose c hc1 hc2 using fun y => hfin y m S hS
  let W : Fin k → EA Hb m := fun y =>
    WithLp.toLp 2 (u y, WithLp.toLp 2 (Sum.elim (c y) (fun _ => (0 : ℝ))))
  have hWfst : ∀ y, (W y).fst = u y := fun y => rfl
  have hWsnd : ∀ y i, (W y).snd (Sum.inl i) = c y i := fun y i => rfl
  refine ⟨W, fun y => ⟨hWfst y ▸ hu y, ?_⟩, ?_, ?_⟩
  · have h1 := norm_EA_sq (W y)
    have h2 : ‖(W y).snd‖ ^ 2 = ∑ i, c y i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [W]
    rw [hWfst, h2] at h1
    have h3 : ‖W y‖ ^ 2 ≤ Λ ^ 2 := by
      rw [h1]
      exact (hc1 y).trans (pow_le_pow_left₀ (norm_nonneg _) (hW0 y) 2)
    have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hW0 y)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hΛ (by norm_num)).1 h3
  · unfold ef
    apply integral_congr_ae
    filter_upwards [ae_all_iff.2 hae] with x hx
    show loss ρ f W (Psi0 φ) x = loss ρ f W0 Φ x
    apply loss_congr; intro y
    rw [inner_Psi0, hWfst, hx y]
  · intro i
    show loss ρ f W (Psi φ a (Sum.inl i)) (S i) = loss ρ f W0 Φ (S i)
    apply loss_congr; intro y
    rw [inner_Psi, hWfst, hWsnd, hc2 y i, mul_comm]

end Setup

end Cor94

open Cor94 in
theorem solution
    {X Hb : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (K : X → X → ℝ) (Φ : X → Hb) (hK : IsPDS K)
    (hΦ : ∀ x y, K x y = (inner (𝕜 := ℝ) (Φ x) (Φ y) : ℝ))
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (r : ℝ) (hr : 0 < r) (hrK : ∀ x, K x x ≤ r ^ 2)
    (k : ℕ) (hk2 : 2 ≤ k) (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (f : X → Fin k) (hf : Measurable f) (m : ℕ) (hm : 0 < m)
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ KernelHypothesisClass Φ k p Λ, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + 4 * (k : ℝ) * Real.sqrt (r ^ 2 * Λ ^ 2 / ρ ^ 2 / m) +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  have hΦr : ∀ x, ‖Φ x‖ ≤ r := by
    intro x
    have h1 : ‖Φ x‖ ^ 2 ≤ r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hΦ]; exact hrK x
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le (by norm_num)).1 h1
  obtain ⟨H0, Q, φ, a, Rel, hQc, hQH0, hdense, -, hφm, ha, hφa, hsymm, hnull, hdec⟩ :=
    feature_map_essential_decomposition D Φ hΦmeas r hr.le hΦr
  have h0 : (0 : Fin k → EA Hb m) ∈ Θset k m H0 Λ := fun y => ⟨by simp, by simp [hΛ.le]⟩
  haveI := hQc.to_subtype
  have hcount : (Set.range (gmap (k := k) (m := m) Q) ∩ Θset k m H0 Λ).Countable :=
    (Set.countable_range _).mono Set.inter_subset_left
  set B : ℝ := (2 * (k : ℝ) / ρ) * Real.sqrt (r ^ 2 * Λ ^ 2 / m) with hBdef
  obtain ⟨hdevm, hprob⟩ := slot_symmetrization_bound D m hm (Θset k m H0 Λ) ⟨0, h0⟩
    (ℓf ρ f φ a) (ef D ρ f φ) (fun W s x => loss_mem ρ hρ f W _ x)
    (hℓm_lem ρ hρ f hf φ a hφm ha) (h1_lem D ρ f H0 Λ φ a) (h2_lem ρ f H0 Λ φ a)
    _ hcount Set.inter_subset_right
    (h3_lem hk2 D ρ hρ f hf H0 Q hQH0 hdense Λ hΛ φ a hφm r hr hφa) B
    (fun S => hB_lem hk2 hm ρ hρ f H0 Λ hΛ φ a r hr hφa Sum.inl S)
    (fun S => hB_lem hk2 hm ρ hρ f H0 Λ hΛ φ a r hr hφa Sum.inr S) δ hδ hδ1
  set ε0 : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * m))
  set dev : (Fin m → X) → ℝ := fun S =>
    sSup ((fun p => ef D ρ f φ p - (1 / (m : ℝ)) * ∑ i, ℓf ρ f φ a p (Sum.inl i) (S i)) ''
      (Θset k m H0 Λ : Set (Fin k → EA Hb m))) with hdev
  set A : Set (Fin m → X) := {S | dev S ≤ 2 * B + ε0} with hA
  have hAm : MeasurableSet A := measurableSet_le hdevm measurable_const
  have h2B : 2 * B = 4 * (k : ℝ) * Real.sqrt (r ^ 2 * Λ ^ 2 / ρ ^ 2 / m) := by
    rw [hBdef, show r ^ 2 * Λ ^ 2 / ρ ^ 2 / m = r ^ 2 * Λ ^ 2 / m / ρ ^ 2 by ring,
      Real.sqrt_div' (r ^ 2 * Λ ^ 2 / m) (by positivity : (0:ℝ) ≤ ρ ^ 2), Real.sqrt_sq hρ.le]
    field_simp
    ring
  set G : Set (Fin m → X) :=
    {S : Fin m → X | ∀ h ∈ KernelHypothesisClass Φ k p Λ, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + 4 * (k : ℝ) * Real.sqrt (r ^ 2 * Λ ^ 2 / ρ ^ 2 / m) +
          Real.sqrt (Real.log (1 / δ) / (2 * m))} with hG
  have hsub : A ∩ {S | ∀ i j, i ≠ j → ¬ Rel (S i) (S j)} ⊆ G := by
    rintro S ⟨hSA, hSZ⟩ h ⟨W0, hgn, rfl⟩
    have hW0 : ∀ y, ‖W0 y‖ ≤ Λ := groupnorm_le p Λ hp W0 hgn
    obtain ⟨W, hWΘ, he, hl⟩ := dominate D ρ f Φ H0 φ a Rel Λ W0 hW0 hdec S hSZ
    have hrisk := risk_le_integral D ρ hρ f
      (fun xy : X × Fin k => (inner (𝕜 := ℝ) (W0 xy.2) (Φ xy.1) : ℝ))
      (margin_measurable (fun x y => (inner (𝕜 := ℝ) (W0 y) (Φ x) : ℝ))
        (fun y => hΦmeas (W0 y)) f hf)
    have hemp : EmpiricalMarginLoss ρ S f
        (fun xy : X × Fin k => (inner (𝕜 := ℝ) (W0 xy.2) (Φ xy.1) : ℝ)) =
        (1 / (m : ℝ)) * ∑ i, ℓf ρ f φ a W (Sum.inl i) (S i) := by
      unfold EmpiricalMarginLoss
      simp only [hl]
    have hbdd : BddAbove ((fun p => ef D ρ f φ p - (1 / (m : ℝ)) *
        ∑ i, ℓf ρ f φ a p (Sum.inl i) (S i)) '' (Θset k m H0 Λ : Set (Fin k → EA Hb m))) := by
      refine ⟨1, ?_⟩
      rintro z ⟨V, -, rfl⟩
      have he1 : ef D ρ f φ V ≤ 1 := by
        unfold ef
        have := norm_integral_le_of_norm_le_const (μ := D)
          (f := fun x => loss ρ f V (Psi0 φ) x) (C := 1)
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_le]
            have := loss_mem ρ hρ f V (Psi0 φ) x
            constructor <;> linarith [this.1, this.2])
        simp only [probReal_univ, mul_one] at this
        exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
      have hs0 : 0 ≤ (1 / (m : ℝ)) * ∑ i, ℓf ρ f φ a V (Sum.inl i) (S i) := by
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg fun i _ => (loss_mem ρ hρ f V _ _).1
      linarith
    have hle : ef D ρ f φ W - (1 / (m : ℝ)) * ∑ i, ℓf ρ f φ a W (Sum.inl i) (S i) ≤ dev S :=
      le_csSup hbdd ⟨W, hWΘ, rfl⟩
    have hSA' : dev S ≤ 2 * B + ε0 := hSA
    rw [hemp, ← h2B]
    rw [he] at hle
    linarith
  set μ := Measure.pi (fun _ : Fin m => D)
  set T := toMeasurable μ (A ∩ {S | ∀ i j, i ≠ j → ¬ Rel (S i) (S j)})
  have hnullB : μ (A \ T) = 0 := by
    apply pi_measure_zero_of_related_pair D Rel hsymm hnull m _
      (hAm.diff (measurableSet_toMeasurable _ _))
    rintro S ⟨hSA, hST⟩
    by_contra hc
    push_neg at hc
    exact hST (subset_toMeasurable _ _ ⟨hSA, fun i j hij => hc i j hij⟩)
  have hAG : μ A ≤ μ G := by
    calc μ A ≤ μ (T ∪ (A \ T)) := measure_mono (fun S hS => by
            by_cases h : S ∈ T
            · exact Or.inl h
            · exact Or.inr ⟨hS, h⟩)
      _ ≤ μ T + μ (A \ T) := measure_union_le _ _
      _ = μ (A ∩ {S | ∀ i j, i ≠ j → ¬ Rel (S i) (S j)}) := by
          rw [hnullB, add_zero, measure_toMeasurable]
      _ ≤ μ G := measure_mono hsub
  exact hprob.trans (ENNReal.toReal_mono (measure_ne_top _ _) hAG)

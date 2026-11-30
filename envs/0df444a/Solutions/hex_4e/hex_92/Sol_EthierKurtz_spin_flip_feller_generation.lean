-- Prove2me | solution 1 for EthierKurtz.spin_flip_feller_generation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:51:22.873122+00:00
-- url     : https://prove2.me/submissions/4fa41fb9-b35e-473b-bf18-b032d87079a7

import Theorems.hex_60.hex_ce.Thm_EthierKurtz_feller_generation_of_positive_maximum
import Theorems.hex_02.hex_6b.Thm_EthierKurtz_spin_flip_cylinder_range_dense

open Filter
open scoped Topology BigOperators

namespace EthierKurtz.SpinFlipReduction

open EthierKurtz

section General

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The positive maximum principle implies dissipativity. -/
theorem dissipative_of_pmp (G : Submodule ℝ (C(X, ℝ) × C(X, ℝ)))
    (hpmp : ∀ fg ∈ G, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0)
    (r : ℝ) : ∀ p ∈ G, r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖ := by
  intro p hp
  rcases isEmpty_or_nonempty X with hX | hX
  · have : p.1 = 0 := Subsingleton.elim _ _
    simp [this]
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp p.1.continuous).continuousOn
  have hnorm : ‖p.1‖ = |p.1 x| :=
    le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg _)).2 fun y => hx (Set.mem_univ y))
      (p.1.norm_coe_le_norm x)
  have key : ∀ q ∈ G, q.1 x = ‖q.1‖ → r * ‖q.1‖ ≤ ‖r • q.1 - q.2‖ := by
    intro q hq hqx
    have hmax : ∀ y, q.1 y ≤ q.1 x := fun y => hqx ▸ q.1.apply_le_norm y
    have h2 := hpmp q hq x hmax (hqx ▸ norm_nonneg _)
    calc r * ‖q.1‖ ≤ r * q.1 x - q.2 x := by rw [hqx]; linarith
      _ = (r • q.1 - q.2) x := by simp
      _ ≤ ‖r • q.1 - q.2‖ := ContinuousMap.apply_le_norm _ _
  rcases le_or_gt 0 (p.1 x) with h | h
  · exact key p hp (by rw [hnorm, abs_of_nonneg h])
  · have := key (-p) (G.neg_mem hp) (by simp [hnorm, abs_of_neg h])
    have e : r • (-p).1 - (-p).2 = -(r • p.1 - p.2) := by simp [smul_neg]; abel
    rw [e, norm_neg] at this
    simpa using this

/-- The positive maximum principle implies dissipativity on the closure. -/
theorem dissipative_closure_of_pmp (G : Submodule ℝ (C(X, ℝ) × C(X, ℝ)))
    (hpmp : ∀ fg ∈ G, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0)
    (r : ℝ) :
    ∀ p ∈ closure (G : Set (C(X, ℝ) × C(X, ℝ))), r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖ := by
  have hcl : IsClosed {p : C(X, ℝ) × C(X, ℝ) | r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖} :=
    isClosed_le (continuous_const.mul (continuous_norm.comp continuous_fst))
      (continuous_norm.comp ((continuous_fst.const_smul r).sub continuous_snd))
  exact closure_minimal (fun p hp => dissipative_of_pmp G hpmp r p hp) hcl

end General

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `G' ≤ G`, the closure of `G` is dissipative for `r > 0`, and `r - G'` has dense
range, then `G'` and `G` have the same closure. -/
theorem closure_eq_of_dissipative_of_denseRange (G' G : Submodule ℝ (E × E)) (hle : G' ≤ G)
    (r : ℝ) (hr : 0 < r)
    (hdiss : ∀ p ∈ closure (G : Set (E × E)), r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖)
    (hrange : Dense ((fun fg : E × E => r • fg.1 - fg.2) '' (G' : Set (E × E)))) :
    closure (G' : Set (E × E)) = closure (G : Set (E × E)) := by
  have hsub : closure (G' : Set (E × E)) ⊆ closure (G : Set (E × E)) := closure_mono hle
  refine le_antisymm hsub ?_
  set H := G'.topologicalClosure with hH
  have : CompleteSpace H := (G'.isClosed_topologicalClosure).completeSpace_coe
  let L0 : (E × E) →L[ℝ] E := r • ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  let L : H →L[ℝ] E := L0.comp H.subtypeL
  have hL : ∀ p : H, L p = r • (p : E × E).1 - (p : E × E).2 := fun p => rfl
  have hbound : ∀ p : H, ‖p‖ ≤ (1 / r + 2) * ‖L p‖ := by
    intro p
    have hp : (p : E × E) ∈ closure (G : Set (E × E)) := hsub p.2
    have h1 := hdiss _ hp
    rw [← hL] at h1
    have h1' : ‖(p : E × E).1‖ ≤ ‖L p‖ / r := by rw [le_div_iff₀ hr]; linarith
    have h2 : ‖(p : E × E).2‖ ≤ 2 * ‖L p‖ := by
      have : (p : E × E).2 = r • (p : E × E).1 - L p := by rw [hL]; abel
      rw [this]
      calc ‖r • (p : E × E).1 - L p‖ ≤ ‖r • (p : E × E).1‖ + ‖L p‖ := norm_sub_le _ _
        _ = r * ‖(p : E × E).1‖ + ‖L p‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
        _ ≤ 2 * ‖L p‖ := by linarith
    have hn : ‖p‖ = max ‖(p : E × E).1‖ ‖(p : E × E).2‖ := by
      rw [Submodule.coe_norm]; rfl
    rw [hn]
    have hLn := norm_nonneg (L p)
    have : ‖L p‖ / r = (1 / r) * ‖L p‖ := by ring
    refine max_le ?_ ?_
    · nlinarith [one_div_pos.2 hr]
    · nlinarith [one_div_pos.2 hr]
  have hanti : AntilipschitzWith (Real.toNNReal (1 / r + 2)) L :=
    L.antilipschitz_of_bound (fun p => by
      rw [Real.coe_toNNReal _ (by positivity)]; exact hbound p)
  have hclosed : IsClosed (Set.range L) := hanti.isClosed_range L.uniformContinuous
  have hrange' : Set.range L = Set.univ := by
    have hd : Dense (Set.range L) := hrange.mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, subset_closure hq⟩, rfl⟩)
    rw [← hclosed.closure_eq, hd.closure_eq]
  intro p hp
  obtain ⟨q, hq⟩ : ∃ q : H, L q = r • p.1 - p.2 := by
    have : r • p.1 - p.2 ∈ Set.range L := by rw [hrange']; trivial
    exact this
  have hd : p - (q : E × E) ∈ closure (G : Set (E × E)) :=
    (G.topologicalClosure.sub_mem hp (hsub q.2) : _)
  have h0 := hdiss _ hd
  have hz : r • (p - (q : E × E)).1 - (p - (q : E × E)).2 = 0 := by
    rw [hL] at hq
    simp only [Prod.fst_sub, Prod.snd_sub, smul_sub]
    have : r • p.1 - r • (q : E × E).1 - (p.2 - (q : E × E).2) =
        (r • p.1 - p.2) - (r • (q : E × E).1 - (q : E × E).2) := by abel
    rw [this, hq, sub_self]
  rw [hz, norm_zero] at h0
  have h1 : (p - (q : E × E)).1 = 0 := by
    have : ‖(p - (q : E × E)).1‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (p - (q : E × E)).1]) (norm_nonneg _)
    exact norm_eq_zero.1 this
  have h2 : (p - (q : E × E)).2 = 0 := by
    have := hz; rw [h1, smul_zero, zero_sub, neg_eq_zero] at this; exact this
  have : p = q := sub_eq_zero.1 (Prod.ext h1 h2)
  rw [this]; exact q.2

end Abstract

section SpinFlip

variable {S : Type*}

theorem abs_sub_le_two_norm (f : C(S → Bool, ℝ)) (a b : S → Bool) : |f a - f b| ≤ 2 * ‖f‖ := by
  have h1 := f.norm_coe_le_norm a
  have h2 := f.norm_coe_le_norm b
  rw [Real.norm_eq_abs] at h1 h2
  calc |f a - f b| ≤ |f a| + |f b| := abs_sub _ _
    _ ≤ 2 * ‖f‖ := by linarith

theorem bddAbove_range_flip (f : C(S → Bool, ℝ)) (i : S) :
    BddAbove (Set.range (fun η : S → Bool => |f (spinFlip i η) - f η|)) :=
  ⟨2 * ‖f‖, by rintro _ ⟨η, rfl⟩; exact abs_sub_le_two_norm f _ _⟩

theorem abs_sub_le_spinVariation (f : C(S → Bool, ℝ)) (i : S) (η : S → Bool) :
    |f (spinFlip i η) - f η| ≤ spinVariation f i :=
  le_csSup (bddAbove_range_flip f i) ⟨η, rfl⟩

theorem spinVariation_nonneg (f : C(S → Bool, ℝ)) (i : S) : 0 ≤ spinVariation f i :=
  (abs_nonneg _).trans (abs_sub_le_spinVariation f i (fun _ => false))

theorem spinVariation_le_iff (f : C(S → Bool, ℝ)) (i : S) (b : ℝ) :
    spinVariation f i ≤ b ↔ ∀ η, |f (spinFlip i η) - f η| ≤ b := by
  refine ⟨fun h η => (abs_sub_le_spinVariation f i η).trans h, fun h => ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨η, rfl⟩; exact h η)

theorem spinVariation_add_le (f g : C(S → Bool, ℝ)) (i : S) :
    spinVariation (f + g) i ≤ spinVariation f i + spinVariation g i := by
  rw [spinVariation_le_iff]
  intro η
  have h1 := abs_sub_le_spinVariation f i η
  have h2 := abs_sub_le_spinVariation g i η
  simp only [ContinuousMap.add_apply]
  calc |f (spinFlip i η) + g (spinFlip i η) - (f η + g η)|
      = |(f (spinFlip i η) - f η) + (g (spinFlip i η) - g η)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

theorem spinVariation_smul (a : ℝ) (f : C(S → Bool, ℝ)) (i : S) :
    spinVariation (a • f) i = |a| * spinVariation f i := by
  unfold spinVariation
  have : (fun η : S → Bool => |(a • f) (spinFlip i η) - (a • f) η|) =
      fun η => |a| * |f (spinFlip i η) - f η| := by
    funext η; simp [← mul_sub, abs_mul]
  rw [this]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg a) _).symm

theorem spinFlip_apply_of_ne {i k : S} (h : k ≠ i) (η : S → Bool) :
    spinFlip i η k = η k := by
  classical
  unfold spinFlip
  simp [h]

theorem continuous_spinFlip (k : S) : Continuous (spinFlip k : (S → Bool) → S → Bool) := by
  classical
  refine continuous_pi fun m => ?_
  by_cases hm : m = k
  · subst hm
    have : (fun η : S → Bool => spinFlip m η m) = fun η => !η m := by
      funext η; unfold spinFlip; simp
    rw [this]
    exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply m)
  · simp only [spinFlip_apply_of_ne hm]; exact continuous_apply m

variable (c : S → C(S → Bool, ℝ))

theorem norm_flip_term_le (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (i : S) (η : S → Bool) :
    ‖c i η * (f (spinFlip i η) - f η)‖ ≤ M * spinVariation f i := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg i η)]
  have h1 : c i η ≤ M := by
    have := (c i).norm_coe_le_norm η
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (hM i))
  exact mul_le_mul h1 (abs_sub_le_spinVariation f i η) (abs_nonneg _)
    ((hnonneg i η).trans h1)

theorem flip_series_summable (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (hf : Summable (spinVariation f)) (η : S → Bool) :
    Summable (fun i => c i η * (f (spinFlip i η) - f η)) :=
  Summable.of_norm_bounded (hf.mul_left M) fun i => norm_flip_term_le c hnonneg M hM f i η

theorem flip_series_continuous (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (hf : Summable (spinVariation f)) :
    Continuous (fun η => ∑' i, c i η * (f (spinFlip i η) - f η)) := by
  refine continuous_tsum (fun i => ?_) (hf.mul_left M)
    (fun i η => norm_flip_term_le c hnonneg M hM f i η)
  exact (c i).continuous.mul ((f.continuous.comp (continuous_spinFlip i)).sub f.continuous)

theorem exists_mem_spinFlipGraph (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    (f : C(S → Bool, ℝ)) (hf : Summable (spinVariation f)) :
    ∃ g, (f, g) ∈ spinFlipGraph c :=
  ⟨⟨_, flip_series_continuous c hnonneg M hM f hf⟩, hf, fun _ => rfl⟩

theorem spinFlipGraph_zero_mem :
    ((0 : C(S → Bool, ℝ)), (0 : C(S → Bool, ℝ))) ∈ spinFlipGraph c := by
  have h0 : ∀ i, spinVariation (0 : C(S → Bool, ℝ)) i = 0 := fun i => by
    have := spinVariation_smul (0 : ℝ) (0 : C(S → Bool, ℝ)) i
    simpa using this
  refine ⟨?_, fun η => ?_⟩
  · have : spinVariation (0 : C(S → Bool, ℝ)) = 0 := funext h0
    rw [this]; exact summable_zero
  · simp

theorem spinFlipGraph_add_mem (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M)
    {p q : C(S → Bool, ℝ) × C(S → Bool, ℝ)} (hp : p ∈ spinFlipGraph c)
    (hq : q ∈ spinFlipGraph c) : p + q ∈ spinFlipGraph c := by
  refine ⟨?_, fun η => ?_⟩
  · exact Summable.of_nonneg_of_le (fun i => spinVariation_nonneg _ _)
      (fun i => spinVariation_add_le _ _ _) (hp.1.add hq.1)
  · simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply]
    rw [hp.2 η, hq.2 η, ← (flip_series_summable c hnonneg M hM _ hp.1 η).tsum_add
      (flip_series_summable c hnonneg M hM _ hq.1 η)]
    congr 1; funext i; ring

theorem spinFlipGraph_smul_mem (a : ℝ)
    {p : C(S → Bool, ℝ) × C(S → Bool, ℝ)} (hp : p ∈ spinFlipGraph c) :
    a • p ∈ spinFlipGraph c := by
  refine ⟨?_, fun η => ?_⟩
  · have : spinVariation (a • p).1 = fun i => |a| * spinVariation p.1 i := by
      funext i; simp only [Prod.smul_fst, spinVariation_smul]
    rw [this]
    exact hp.1.mul_left |a|
  · simp only [Prod.smul_fst, Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul]
    rw [hp.2 η, ← tsum_mul_left]
    congr 1; funext i; ring

/-- A function depending only on finitely many coordinates. -/
def IsCylinder (f : C(S → Bool, ℝ)) : Prop :=
  ∃ F : Finset S, ∀ η ξ : S → Bool, (∀ i ∈ F, η i = ξ i) → f η = f ξ

omit c in
theorem IsCylinder.add {f g : C(S → Bool, ℝ)} (hf : IsCylinder f) (hg : IsCylinder g) :
    IsCylinder (f + g) := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F ∪ G, fun η ξ h => ?_⟩
  simp only [ContinuousMap.add_apply]
  rw [hF η ξ (fun i hi => h i (Finset.mem_union_left _ hi)),
    hG η ξ (fun i hi => h i (Finset.mem_union_right _ hi))]

omit c in
theorem IsCylinder.mul {f g : C(S → Bool, ℝ)} (hf : IsCylinder f) (hg : IsCylinder g) :
    IsCylinder (f * g) := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨F ∪ G, fun η ξ h => ?_⟩
  simp only [ContinuousMap.mul_apply]
  rw [hF η ξ (fun i hi => h i (Finset.mem_union_left _ hi)),
    hG η ξ (fun i hi => h i (Finset.mem_union_right _ hi))]

omit c in
theorem IsCylinder.smul {f : C(S → Bool, ℝ)} (a : ℝ) (hf : IsCylinder f) :
    IsCylinder (a • f) := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨F, fun η ξ h => by simp only [ContinuousMap.smul_apply]; rw [hF η ξ h]⟩

/-- The spin-flip graph as a submodule. -/
noncomputable def spinSubmodule (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) :
    Submodule ℝ (C(S → Bool, ℝ) × C(S → Bool, ℝ)) where
  carrier := spinFlipGraph c
  add_mem' hp hq := spinFlipGraph_add_mem c hnonneg M hM hp hq
  zero_mem' := spinFlipGraph_zero_mem c
  smul_mem' a _ hp := spinFlipGraph_smul_mem c a hp

/-- The cylinder part of the spin-flip graph as a submodule. -/
noncomputable def spinCylSubmodule (hnonneg : ∀ i η, 0 ≤ c i η) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) :
    Submodule ℝ (C(S → Bool, ℝ) × C(S → Bool, ℝ)) where
  carrier := {fg | fg ∈ spinFlipGraph c ∧ IsCylinder fg.1}
  add_mem' hp hq := ⟨spinFlipGraph_add_mem c hnonneg M hM hp.1 hq.1, hp.2.add hq.2⟩
  zero_mem' := ⟨spinFlipGraph_zero_mem c, ⟨∅, fun _ _ _ => rfl⟩⟩
  smul_mem' a _ hp := ⟨spinFlipGraph_smul_mem c a hp.1, hp.2.smul a⟩

theorem spinFlipGraph_pmp (hnonneg : ∀ i η, 0 ≤ c i η) :
    ∀ fg ∈ spinFlipGraph c, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0 := by
  intro fg hfg x hmax _
  rw [hfg.2 x]
  exact tsum_nonpos fun i => mul_nonpos_of_nonneg_of_nonpos (hnonneg _ _)
    (sub_nonpos.2 (hmax _))

omit c in
theorem summable_of_isCylinder (f : C(S → Bool, ℝ)) (hf : IsCylinder f) :
    Summable (spinVariation f) := by
  obtain ⟨F, hF⟩ := hf
  refine summable_of_ne_finset_zero (s := F) fun k hk => ?_
  refine le_antisymm ((spinVariation_le_iff f k 0).2 fun η => ?_) (spinVariation_nonneg f k)
  rw [hF (spinFlip k η) η (fun i hi => spinFlip_apply_of_ne (by rintro rfl; exact hk hi) η),
    sub_self, abs_zero]

omit c in
/-- The subalgebra of cylinder functions. -/
noncomputable def cylSubalgebra : Subalgebra ℝ C(S → Bool, ℝ) where
  carrier := {f | IsCylinder f}
  mul_mem' := IsCylinder.mul
  add_mem' := IsCylinder.add
  algebraMap_mem' _ := ⟨∅, fun _ _ _ => rfl⟩

omit c in
/-- Cylinder functions are dense (Stone–Weierstrass). -/
theorem dense_isCylinder : Dense {f : C(S → Bool, ℝ) | IsCylinder f} := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (cylSubalgebra (S := S)) ?_
  · have : closure ((cylSubalgebra (S := S)) : Set C(S → Bool, ℝ)) = Set.univ := by
      rw [← Subalgebra.topologicalClosure_coe, h]; rfl
    exact dense_iff_closure_eq.2 this
  · intro η ξ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    let g : C(S → Bool, ℝ) := ⟨fun ζ => if ζ i then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
        (continuous_apply i)⟩
    refine ⟨g, ⟨g, ⟨{i}, fun a b h => ?_⟩, rfl⟩, ?_⟩
    · simp [g, h i (Finset.mem_singleton_self i)]
    · simp only [g, ContinuousMap.coe_mk]
      cases hη : η i <;> cases hξ : ξ i <;> simp_all

end SpinFlip

end EthierKurtz.SpinFlipReduction

open EthierKurtz EthierKurtz.SpinFlipReduction

/-- Ethier–Kurtz, Chapter 8, Theorem 3.5. -/
theorem solution (S : Type*) [Countable S]
    (c : S → C(S → Bool, ℝ))
    (hnonneg : ∀ i η, 0 ≤ c i η)
    (hrates : ∃ M : ℝ, ∀ i, ‖c i‖ ≤ M)
    (hinfluence : ∃ M : ℝ, ∀ i,
      Summable (spinVariation (c i)) ∧ (∑' j, spinVariation (c i) j) ≤ M) :
    let graph := spinFlipGraph c
    let A := closure graph
    (∀ f : C(S → Bool, ℝ), Summable (spinVariation f) →
      ∃ g, (f, g) ∈ graph) ∧
    (∀ f g₁ g₂, (f, g₁) ∈ A → (f, g₂) ∈ A → g₁ = g₂) ∧
    (∃ T : ℝ → C(S → Bool, ℝ) →L[ℝ] C(S → Bool, ℝ),
      IsStronglyContinuousContractionSemigroup T ∧
      (∀ t : ℝ, 0 ≤ t → ∀ f, (∀ η, 0 ≤ f η) → ∀ η, 0 ≤ T t f η) ∧
      (∀ t : ℝ, 0 ≤ t → T t 1 = 1) ∧
      (∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f))
        (𝓝[>] (0 : ℝ)) (𝓝 g) ↔ (f, g) ∈ A)) ∧
    closure {fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) |
      fg ∈ graph ∧ ∃ F : Finset S, ∀ η ξ : S → Bool,
        (∀ i ∈ F, η i = ξ i) → fg.1 η = fg.1 ξ} = A := by
  intro graph A
  obtain ⟨M, hM⟩ := hrates
  set Gc := spinCylSubmodule c hnonneg M hM with hGc
  set Gf := spinSubmodule c hnonneg M hM with hGf
  have hGc_set : (Gc : Set _) = {fg : C(S → Bool, ℝ) × C(S → Bool, ℝ) |
      fg ∈ graph ∧ ∃ F : Finset S, ∀ η ξ : S → Bool,
        (∀ i ∈ F, η i = ξ i) → fg.1 η = fg.1 ξ} := rfl
  obtain ⟨r, hr, hrange⟩ := spin_flip_cylinder_range_dense S c hnonneg ⟨M, hM⟩ hinfluence
  rw [← hGc_set] at hrange
  have hle : Gc ≤ Gf := fun p hp => hp.1
  have hdiss := dissipative_closure_of_pmp Gf
    (fun fg hfg => spinFlipGraph_pmp c hnonneg fg hfg) r
  have hcl : closure (Gc : Set _) = A :=
    closure_eq_of_dissipative_of_denseRange Gc Gf hle r hr hdiss hrange
  have hpmp_c : ∀ fg ∈ Gc, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0 :=
    fun fg hfg => spinFlipGraph_pmp c hnonneg fg hfg.1
  have hdense : Dense (Prod.fst '' (Gc : Set (C(S → Bool, ℝ) × C(S → Bool, ℝ)))) := by
    refine (dense_isCylinder (S := S)).mono ?_
    intro f hf
    obtain ⟨g, hg⟩ := exists_mem_spinFlipGraph c hnonneg M hM f (summable_of_isCylinder f hf)
    exact ⟨(f, g), ⟨hg, hf⟩, rfl⟩
  have hone : ((1 : C(S → Bool, ℝ)), (0 : C(S → Bool, ℝ))) ∈
      closure (Gc : Set (C(S → Bool, ℝ) × C(S → Bool, ℝ))) := by
    apply subset_closure
    obtain ⟨g, hg⟩ := exists_mem_spinFlipGraph c hnonneg M hM (1 : C(S → Bool, ℝ))
      (summable_of_isCylinder 1 ⟨∅, fun _ _ _ => rfl⟩)
    refine ⟨⟨hg.1, fun η => ?_⟩, ⟨∅, fun _ _ _ => rfl⟩⟩
    simp
  obtain ⟨T, hT, hpos, hcons, hgen⟩ := feller_generation_of_positive_maximum Gc hpmp_c hdense
    ⟨r, hr, hrange⟩ hone
  rw [hcl] at hgen
  refine ⟨fun f hf => exists_mem_spinFlipGraph c hnonneg M hM f hf, ?_,
    ⟨T, hT, hpos, hcons, hgen⟩, ?_⟩
  · intro f g₁ g₂ h₁ h₂
    exact tendsto_nhds_unique ((hgen f g₁).2 h₁) ((hgen f g₂).2 h₂)
  · rw [← hGc_set]; exact hcl

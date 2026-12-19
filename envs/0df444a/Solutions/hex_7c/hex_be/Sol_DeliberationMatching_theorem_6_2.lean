-- Prove2me | solution 1 for DeliberationMatching.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:34:13.034622+00:00
-- url     : https://prove2.me/submissions/e49b9339-bf1c-4b80-8134-4bcd857a5bce

import Mathlib
import Definitions.hex_9f.hex_90.Def_DeliberationMatching_FractionalScore
import Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters

set_option autoImplicit false

open DeliberationMatching

open PctDistortion MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {Ω V W C : Type} [Fintype Ω]

private def supp (P : PMF Ω) := Finset.univ.filter fun x => P x ≠ 0

private lemma mass_supp (P : PMF Ω) : ∑ x ∈ supp P, (P x).toReal = 1 := by
  have h := P.tsum_coe
  rw [tsum_fintype] at h
  rw [Finset.sum_subset (Finset.subset_univ _) (by
    intro x _ hx; simp [supp] at hx; simp [hx]),
    ← ENNReal.toReal_sum (fun x _ => P.apply_ne_top x), h, ENNReal.toReal_one]

private lemma outer_supp (P : PMF Ω) (s : Set Ω) :
    P.toOuterMeasure s = ENNReal.ofReal (∑ x ∈ (supp P).filter (· ∈ s), (P x).toReal) := by
  rw [← ENNReal.toReal_sum (fun x _ => P.apply_ne_top x), ENNReal.ofReal_toReal
    (ENNReal.sum_ne_top.mpr fun x _ => P.apply_ne_top x), PMF.toOuterMeasure_apply, tsum_fintype]
  rw [← Finset.sum_subset (Finset.subset_univ ((supp P).filter (· ∈ s))) (by
    intro x _ hx
    by_cases h : x ∈ s
    · simp [supp,h] at hx; simp [h,hx]
    · simp [h])]
  exact Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (Finset.mem_filter.mp hx).2 _

private lemma outer_mono_support (P : PMF Ω) {s t : Set Ω}
    (h : ∀ x ∈ supp P, x ∈ s → x ∈ t) : P.toOuterMeasure s ≤ P.toOuterMeasure t := by
  rw [outer_supp,outer_supp]
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ENNReal.toReal_nonneg)
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨ha,h x ha hb⟩

private lemma markov (P : PMF Ω) (Z : Ω → ℝ) (T a : ℝ) (ha : 0 < a)
    (h : ∀ θ : ℝ, 0 ≤ θ → ∑ x ∈ supp P, (P x).toReal * Real.exp (θ*Z x) ≤ Real.exp (2*T*θ^2)) :
    P.toOuterMeasure {x | a*T < Z x} ≤ ENNReal.ofReal (Real.exp (-(a^2*T/8))) := by
  let θ := a / 4
  have ht : 0 < θ := by unfold θ; positivity
  let s := (supp P).filter (fun x => a*T < Z x)
  rw [outer_supp]
  apply ENNReal.ofReal_le_ofReal
  change ∑ x ∈ s, (P x).toReal ≤ _
  apply le_of_mul_le_mul_right _ (Real.exp_pos (θ*(a*T)))
  rw [Finset.sum_mul, ← Real.exp_add, show -(a^2*T/8)+θ*(a*T) = 2*T*θ^2 by unfold θ; ring]
  refine le_trans ?_ (h θ ht.le)
  calc
    _ ≤ ∑ x ∈ s, (P x).toReal * Real.exp (θ*Z x) := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_of_lt (Finset.mem_filter.mp hx).2) ht.le)) ENNReal.toReal_nonneg
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)

private def dev (O : Ω → Finset (V × W)) (f : V × W → ℝ) (m : W → ℝ) (x : Ω) : ℝ :=
  ∑ e ∈ O x, (f e - m e.2)

private def permEdge (u v : V) (e : V × W) := (Equiv.swap u v e.1,e.2)

private lemma permEdge_inj (u v : V) : Function.Injective (permEdge (W := W) u v) := by
  intro e e' he
  have hs := congrArg Prod.snd he
  exact Prod.ext ((Equiv.swap u v).injective (congrArg Prod.fst he)) hs

private structure Orbit (P : PMF Ω) (S : Finset V) (O : Ω → Finset (V × W))
    (T : ℕ) (act : V → V → Ω → Ω) : Prop where
  inside : ∀ x ∈ supp P, ∀ e ∈ O x, e.1 ∈ S
  bound : ∀ x ∈ supp P, (O x).card ≤ T
  inj : ∀ x ∈ supp P, Set.InjOn (@Prod.fst V W) (↑(O x) : Set (V × W))
  inv : ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ supp P, act v u (act u v x) = x
  law : ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ supp P, P (act u v x) = P x
  image : ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ supp P, O (act u v x) = (O x).image (permEdge u v)

section
variable {P : PMF Ω} {S : Finset V} {O : Ω → Finset (V × W)} {T : ℕ} {act : V → V → Ω → Ω}

private lemma change_dev (h : Orbit P S O T act) (f : V × W → ℝ) (m : W → ℝ)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1) {x : Ω} (hx : x ∈ supp P) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    dev O f m x - dev O f m (act u v x) ≤ 2 := by
  have one (i : V) : ∑ e ∈ O x, (if e.1 = i then (1:ℝ) else 0) ≤ 1 := by
    have hh := Finset.sum_image (f := fun j : V => if j = i then (1:ℝ) else 0) (h.inj x hx)
    rw [← hh]
    simp only [Finset.sum_ite_eq']
    split <;> norm_num
  unfold dev
  rw [h.image u hu v hv x hx, Finset.sum_image (permEdge_inj _ _).injOn, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (show _ ≤ (2:ℝ) from (add_le_add (one u) (one v)).trans (by norm_num))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  change (f e - m e.2) - (f (permEdge u v e) - m e.2) ≤ _
  by_cases a : e.1 = u
  · rw [if_pos a]; split <;> linarith only [(hf e).2,(hf (permEdge u v e)).1]
  by_cases c : e.1 = v
  · rw [if_neg a,if_pos c]; linarith only [(hf e).2,(hf (permEdge u v e)).1]
  rw [if_neg a,if_neg c]
  have he : permEdge u v e = e := Prod.ext (Equiv.swap_apply_of_ne_of_ne a c) rfl
  simp [he]

private lemma exchange (h : Orbit P S O T act) (f : V × W → ℝ) (F : Ω → ℝ) :
    (∑ x ∈ supp P, ∑ e ∈ O x, ∑ v ∈ S, (P x).toReal * f e * F (act e.1 v x)) =
     ∑ x ∈ supp P, ∑ e ∈ O x, ∑ v ∈ S, (P x).toReal * f (v,e.2) * F x := by
  let R := fun x => O x ×ˢ S
  let L := (supp P).sigma (fun x => R x)
  let j : (Σ _ : Ω, (V × W) × V) → (Σ _ : Ω, (V × W) × V) := fun a =>
    ⟨act a.2.1.1 a.2.2 a.1, (a.2.2,a.2.1.2), a.2.1.1⟩
  have hj (a) (ha : a ∈ L) : j a ∈ L ∧ j (j a) = a ∧ P (j a).1 = P a.1 := by
    rcases a with ⟨x,⟨⟨u,w⟩,v⟩⟩
    obtain ⟨hx,he⟩ := Finset.mem_sigma.mp ha
    obtain ⟨he,hv⟩ := Finset.mem_product.mp he
    have hu : u ∈ S := h.inside x hx (u,w) he
    have hl := h.law u hu v hv x hx
    refine ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr ⟨?_,hu⟩⟩, ?_, hl⟩
    · change act u v x ∈ supp P
      simp only [supp, Finset.mem_filter,Finset.mem_univ,hl] at hx ⊢
      exact hx
    · change (v,w) ∈ O (act u v x)
      rw [h.image u hu v hv x hx]
      exact Finset.mem_image.mpr ⟨(u,w),he,by simp [permEdge]⟩
    · simp [j,h.inv u hu v hv x hx]
  simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' j j (fun a ha => (hj a ha).1) (fun a ha => (hj a ha).1)
    (fun a ha => (hj a ha).2.1) (fun a ha => (hj a ha).2.1)
  intro a ha
  rw [(hj a ha).2.2]
private lemma mgf_bound (h : Orbit P S O T act) (hs : S.Nonempty) (f : V × W → ℝ) (m : W → ℝ)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1)
    (hm : ∀ w, ∑ v ∈ S, f (v,w) = (S.card:ℝ) * m w)
    (θ : ℝ) (ht : 0 ≤ θ) :
    ∑ x ∈ supp P, (P x).toReal * Real.exp (θ*dev O f m x) ≤ Real.exp (2*T*θ^2) := by
  let D := dev O f m
  let F := fun x => Real.exp (θ*D x)
  have hp (x) : 0 < F x := Real.exp_pos _
  have step (x) (hx : x ∈ supp P) (e) (he : e ∈ O x) (v) (hv : v ∈ S) :
      (P x).toReal * f e * F x - (P x).toReal * f e * F (act e.1 v x) ≤
        (P x).toReal * F x * (2*θ) := by
    let y := act e.1 v x
    have hd : D x - D y ≤ 2 := change_dev h f m hf hx (h.inside x hx e he) hv
    have hh : 1 - 2*θ ≤ Real.exp (θ * D y - θ * D x) :=
      le_trans (by linarith only [mul_le_mul_of_nonneg_left hd ht]) (Real.add_one_le_exp _)
    rw [Real.exp_sub, le_div_iff₀ (hp x)] at hh
    have hle : F x - F y ≤ F x * (2*θ) := by
      change (1 - 2*θ) * F x ≤ F y at hh
      linarith only [hh]
    have haux : f e * (F x - F y) ≤ F x * (2*θ) :=
      (mul_le_mul_of_nonneg_left hle (hf e).1).trans
        (mul_le_of_le_one_left (mul_nonneg (hp x).le (by positivity)) (hf e).2)
    linarith only [mul_le_mul_of_nonneg_left haux (ENNReal.toReal_nonneg (a := P x))]
  have hsum : (∑ x ∈ supp P, ∑ e ∈ O x, ∑ v ∈ S,
      ((P x).toReal * f e * F x - (P x).toReal * f e * F (act e.1 v x))) ≤
      ∑ x ∈ supp P, (S.card:ℝ) * ((P x).toReal * F x * (2*θ*T)) := by
    apply Finset.sum_le_sum
    intro x hx
    refine (Finset.sum_le_sum (fun e he => Finset.sum_le_sum (step x hx e he))).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((O x).card:ℝ) ≤ T := by exact_mod_cast h.bound x hx
    have nn := hp x
    linarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤
      (S.card:ℝ) * ((P x).toReal * F x * (2*θ)) by positivity)]
  simp only [Finset.sum_sub_distrib] at hsum
  rw [exchange h f F, ← Finset.sum_sub_distrib] at hsum
  have hD : ∑ x ∈ supp P, ((P x).toReal * F x * D x) ≤
      ∑ x ∈ supp P, ((P x).toReal * F x * (2*θ*T)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast Finset.card_pos.mpr hs)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine le_trans ?_ hsum
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_sub_distrib]
    unfold D dev
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hm]
    exact le_of_eq (by ring)
  let c := 2*(T:ℝ)*θ^2
  have tan (x) : (P x).toReal * F x + θ * ((P x).toReal * F x * (2*θ*T)) -
      θ * ((P x).toReal * F x * D x) ≤ (P x).toReal * Real.exp c := by
    have hh := Real.add_one_le_exp (c - θ * D x)
    rw [Real.exp_sub, le_div_iff₀ (hp x)] at hh
    change (c - θ * D x + 1) * F x ≤ Real.exp c at hh
    unfold c at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh (ENNReal.toReal_nonneg (a := P x))]
  have ht' := Finset.sum_le_sum (s := supp P) fun x _ => tan x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul (a := Real.exp c), mass_supp P, one_mul] at ht'
  change (∑ x ∈ supp P, (P x).toReal * F x) ≤ Real.exp c
  linarith only [ht',mul_le_mul_of_nonneg_left hD ht]

private def tail (T : ℕ) (a : ℝ) := ENNReal.ofReal (Real.exp (-(a^2*T/8)))

private lemma orbit_bound (h : Orbit P S O T act) (f : V × W → ℝ) (m : W → ℝ)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1) (hm : ∀ w, ∑ v ∈ S, f (v,w) = (S.card:ℝ) * m w)
    {a : ℝ} (ha : 0 < a) :
    P.toOuterMeasure {x | a*T < |dev O f m x|} ≤ 2 * tail T a := by
  rcases S.eq_empty_or_nonempty with he | hs
  · refine (outer_mono_support P (t := ∅) ?_).trans (by simp)
    intro x hx hh
    have ho : O x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e h' =>
      Finset.notMem_empty e.1 (show e.1 ∈ (∅ : Finset V) by rw [← he]; exact h.inside x hx e h')
    change a*T < |dev O f m x| at hh
    simp only [dev,ho,Finset.sum_empty,abs_zero] at hh
    exact (not_lt_of_ge (by positivity : 0 ≤ a*T) hh).elim
  have h1 := markov P (dev O f m) T a ha (mgf_bound h hs f m hf hm)
  let g := fun e => 1 - f e
  let n := fun w => 1 - m w
  have hg (e) : 0 ≤ g e ∧ g e ≤ 1 := by unfold g; constructor <;> linarith [hf e]
  have hn (w) : ∑ v ∈ S, g (v,w) = (S.card:ℝ) * n w := by
    unfold g n
    rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,hm]; ring
  have h2 := markov P (dev O g n) T a ha (mgf_bound h hs g n hg hn)
  rw [two_mul]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  intro x hx
  have he : dev O g n x = -dev O f m x := by
    unfold dev g n
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change a*T < dev O f m x ∨ a*T < dev O g n x
  rw [he]
  change a*T < |dev O f m x| at hx
  rw [abs_eq_max_neg,lt_max_iff] at hx
  exact hx

end

private lemma sample_exists {V C : Type} [Fintype V] (E : Election V C) (A B : C) (U : Finset V) :
    ∃ M, IsMaxMatchingOn E A B U M := by
  classical
  let S := U.filter (fun v => E.prefers v A B)
  let T := U.filter (fun v => E.prefers v B A)
  let k := min S.card T.card
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin k) ≤ S.card by rw [Fintype.card_fin]; exact min_le_left _ _)
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin k) ≤ T.card by rw [Fintype.card_fin]; exact min_le_right _ _)
  let e : Fin k → V × V := fun i => (f i, g i)
  have he : Function.Injective e := fun i j hij => f.injective (congrArg Prod.fst hij)
  refine ⟨Finset.univ.image e, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have ha : f i ∈ S := hf ⟨i, rfl⟩
    have hb : g i ∈ T := hg ⟨i, rfl⟩
    exact ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp ha).2,
      (Finset.mem_filter.mp hb).2⟩
  · intro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg e (f.injective h)
  · intro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg e (g.injective h)
  · rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]

private abbrev Sample (V : Type) := Finset V × Finset (V × V)
private def swapSet (u v : V) (s : Finset V) := s.image (Equiv.swap u v)
private def swapPairs (u v : V) (M : Finset (V × V)) :=
  M.image (Equiv.prodCongr (Equiv.swap u v) (Equiv.swap u v))
private def swapSample (u v : V) (x : Sample V) : Sample V := (swapSet u v x.1, swapPairs u v x.2)

private lemma swapSet_inv (u v : V) (s : Finset V) : swapSet v u (swapSet u v s) = s := by
  simp [swapSet,Finset.image_image,Function.comp_def,Equiv.swap_comm v u]

private lemma swapPairs_inv (u v : V) (M : Finset (V × V)) : swapPairs v u (swapPairs u v M) = M := by
  unfold swapPairs
  rw [Finset.image_image]
  have he : (Equiv.prodCongr (Equiv.swap v u) (Equiv.swap v u)) ∘
      (Equiv.prodCongr (Equiv.swap u v) (Equiv.swap u v)) = id := by
    funext p; ext <;> simp [Equiv.swap_comm v u]
  rw [he, Finset.image_id]

private lemma swapSample_inv (u v : V) (x : Sample V) : swapSample v u (swapSample u v x) = x :=
  Prod.ext (swapSet_inv u v x.1) (swapPairs_inv u v x.2)

private lemma swap_filter (p : V → Prop) [DecidablePred p] {u v : V}
    (h : p u ↔ p v) (i : V) : p (Equiv.swap u v i) ↔ p i := by
  by_cases hu : i = u
  · subst i; simpa using h.symm
  by_cases hv : i = v
  · subst i; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hu hv]

private lemma swap_count (p : V → Prop) [DecidablePred p] {u v : V}
    (h : p u ↔ p v) (s : Finset V) : ((swapSet u v s).filter p).card = (s.filter p).card := by
  rw [swapSet,Finset.filter_image,Finset.card_image_of_injective _ (Equiv.swap u v).injective]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => swap_filter p h i)

variable [Fintype V]

private lemma swap_valid (E : Election V C) (A B : C) {u v : V}
    (h : E.prefers u A B ↔ E.prefers v A B) (h' : E.prefers u B A ↔ E.prefers v B A)
    {s : Finset V} {M : Finset (V × V)} (hm : IsMaxMatchingOn E A B s M) :
    IsMaxMatchingOn E A B (swapSet u v s) (swapPairs u v M) := by
  let e := Equiv.swap u v
  let f := Equiv.prodCongr e e
  obtain ⟨hp,hi,hj,hc⟩ := hm
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hz,hw,ha,hb⟩ := hp p hp'
    exact ⟨Finset.mem_image_of_mem e hz, Finset.mem_image_of_mem e hw,
      (swap_filter (fun i => E.prefers i A B) h p.1).mpr ha,
      (swap_filter (fun i => E.prefers i B A) h' p.2).mpr hb⟩
  · intro p hp q hq he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg f (hi _ ha _ hb (e.injective he))
  · intro p hp q hq he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg f (hj _ ha _ hb (e.injective he))
  · rw [swap_count _ h,swap_count _ h',← hc]
    exact Finset.card_image_of_injective _ f.injective

private lemma swap_law {E : Election V C} {A B : C} {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) {u v : V} (h : E.prefers u A B ↔ E.prefers v A B)
    (h' : E.prefers u B A ↔ E.prefers v B A) {x : Sample V} (hx : x ∈ supp P) :
    P (swapSample u v x) = P x := by
  have hv : x.1.card = T ∧ IsMaxMatchingOn E A B x.1 x.2 := by
    by_contra hn
    exact (Finset.mem_filter.mp hx).2 ((hP x).trans (if_neg hn))
  have hs : (swapSet u v x.1).card = T :=
    (Finset.card_image_of_injective _ (Equiv.swap u v).injective).trans hv.1
  have hm := swap_valid E A B h h' hv.2
  rw [hP,hP,if_pos hv,if_pos (show (swapSample u v x).1.card = T ∧
    IsMaxMatchingOn E A B (swapSample u v x).1 (swapSample u v x).2 from ⟨hs,hm⟩)]
  let L := fun s => Finset.univ.filter (fun M => IsMaxMatchingOn E A B s M)
  have he : (L (swapSet u v x.1)).card = (L x.1).card := by
    apply Finset.card_nbij' (swapPairs v u) (swapPairs u v)
    · intro M hM
      have ha := swap_valid E A B h.symm h'.symm (Finset.mem_filter.mp hM).2
      rw [swapSet_inv] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    · intro M hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,swap_valid E A B h h' (Finset.mem_filter.mp hM).2⟩
    · exact fun M _ => swapPairs_inv v u M
    · exact fun M _ => swapPairs_inv u v M
  change _ * ((L (swapSet u v x.1)).card : ENNReal)⁻¹ = _
  rw [he]

private lemma valid_sample {E : Election V C} {A B : C} {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) {x : Sample V} (hx : x ∈ supp P) :
    x.1.card = T ∧ IsMaxMatchingOn E A B x.1 x.2 := by
  by_contra hn
  exact (Finset.mem_filter.mp hx).2 ((hP x).trans (if_neg hn))

private lemma flip_pref {E : Election V C} (i : V) {A B : C} (hne : A ≠ B) :
    E.prefers i A B ↔ ¬E.prefers i B A := by
  have : IsStrictTotalOrder C (E.prefers i) := E.isStrictTotalOrder i
  exact ⟨fun h => asymm h,fun h => ((trichotomous_of (E.prefers i) B A).resolve_left h).resolve_left hne.symm⟩

private lemma object_bound {E : Election V C} {A B : C} {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) {x : Sample V} (hx : x ∈ supp P) : x.2.card ≤ T := by
  obtain ⟨hs,_,_,_,he⟩ := valid_sample hP hx
  rw [he, ← hs]
  exact (min_le_left _ _).trans (Finset.card_filter_le _ _)

private lemma fixed_other (E : Election V C) {A B : C} (hne : A ≠ B) {u v : V}
    (hu : u ∈ prefSet E A B) (hv : v ∈ prefSet E A B) {w : V} (hw : E.prefers w B A) :
    Equiv.swap u v w = w := by
  have hn := (flip_pref (E := E) w hne.symm).mp hw
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl; exact hn (Finset.mem_filter.mp hu).2
  · rintro rfl; exact hn (Finset.mem_filter.mp hv).2

private lemma left_orbit {E : Election V C} {A B : C} (hne : A ≠ B) {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) : Orbit P (prefSet E A B) Prod.snd T swapSample := by
  refine ⟨?_,fun _ hx => object_bound hP hx,?_,fun _ _ _ _ _ _ => swapSample_inv _ _ _,?_,?_⟩
  · intro x hx e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((valid_sample hP hx).2.1 e he).2.2.1⟩
  · intro x hx p hp q hq
    exact (valid_sample hP hx).2.2.1 p hp q hq
  · intro u hu v hv x hx
    have h := iff_of_true (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    exact swap_law hP h ((flip_pref u hne.symm).trans ((not_congr h).trans (flip_pref v hne.symm).symm)) hx
  · intro u hu v hv x hx
    apply Finset.image_congr
    intro e he
    exact Prod.ext rfl (fixed_other E hne hu hv ((valid_sample hP hx).2.1 e he).2.2.2)

private def reversed (x : Sample V) := x.2.image Prod.swap

private lemma right_orbit {E : Election V C} {A B : C} (hne : A ≠ B) {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) : Orbit P (prefSet E B A) reversed T swapSample := by
  refine ⟨?_,?_,?_,fun _ _ _ _ _ _ => swapSample_inv _ _ _,?_,?_⟩
  · intro x hx e he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((valid_sample hP hx).2.1 q hq).2.2.2⟩
  · intro x hx
    exact Finset.card_image_le.trans (object_bound hP hx)
  · intro x hx p hp q hq he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg Prod.swap ((valid_sample hP hx).2.2.2.1 a ha b hb he)
  · intro u hu v hv x hx
    have h := iff_of_true (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    exact swap_law hP ((flip_pref u hne).trans ((not_congr h).trans (flip_pref v hne).symm)) h hx
  · intro u hu v hv x hx
    simp only [reversed,swapSample,swapPairs,Finset.image_image]
    apply Finset.image_congr
    intro e he
    exact Prod.ext rfl (fixed_other E hne.symm hu hv ((valid_sample hP hx).2.1 e he).2.2.1)

private lemma sample_uniform {E : Election V C} {A B : C} {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) (s : Finset V) :
    (P.map Prod.fst) s = if s.card = T then ((Fintype.card V).choose T : ENNReal)⁻¹ else 0 := by
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  trans ∑ M : Finset (V × V), P (s,M)
  · apply Finset.sum_congr rfl
    intro M _
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · simp
    · intro t _ ht
      exact if_neg ht.symm
  unfold IsSampleLaw at hP
  by_cases hs : s.card = T
  · rw [if_pos hs]
    let L := Finset.univ.filter (fun M => IsMaxMatchingOn E A B s M)
    obtain ⟨M,hM⟩ := sample_exists E A B s
    have hn : (L.card:ENNReal) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (show L.Nonempty from
        ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hM⟩⟩)).ne'
    simp only [hP,hs,true_and,← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (L.card:ENNReal) * (_ * (L.card:ENNReal)⁻¹) = _
    rw [mul_left_comm, ENNReal.mul_inv_cancel hn (by finiteness), mul_one]
  · simp [hP,hs]

private def singleObj (s : Finset V) := s.image (fun i => (i,()))

private lemma count_orbit {E : Election V C} {A B : C} {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) : Orbit (P.map Prod.fst) Finset.univ singleObj T swapSet := by
  refine ⟨fun _ _ _ _ => Finset.mem_univ _, ?_,?_,fun _ _ _ _ _ _ => swapSet_inv _ _ _,?_,?_⟩
  · intro s hs
    have he : s.card = T := by
      by_contra hn
      exact (Finset.mem_filter.mp hs).2 ((sample_uniform hP s).trans (if_neg hn))
    exact Finset.card_image_le.trans_eq he
  · exact fun _ _ _ _ _ _ he => Prod.ext he (Subsingleton.elim _ _)
  · intro u _ v _ x _
    rw [sample_uniform hP,sample_uniform hP,swapSet,Finset.card_image_of_injective _ (Equiv.swap u v).injective]
  · intro u _ v _ x _
    simp only [singleObj,swapSet,Finset.image_image]
    ext e
    simp [Function.comp_def,permEdge]

private def avg (s : Finset V) (g : V → ℝ) := (∑ v ∈ s, g v) / s.card

private lemma avg_sum (s : Finset V) (g : V → ℝ) : (∑ v ∈ s, g v) = s.card * avg s g := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have hp : (s.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  rw [avg, mul_div_cancel₀ _ hp]

private lemma avg_unit (s : Finset V) (g : V → ℝ) (h : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
    0 ≤ avg s g ∧ avg s g ≤ 1 := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he,avg]
  have hp : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr he
  unfold avg
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) hp.le,(div_le_one hp).mpr ?_⟩
  simpa using Finset.sum_le_sum (s := s) fun i _ => (h i).2

private def combined (S R : Finset V) (f : V × V → ℝ) :=
  avg R (fun j => avg S (fun i => f (i,j)))

private lemma combined_unit (S R : Finset V) (f : V × V → ℝ) (h : ∀ e, 0 ≤ f e ∧ f e ≤ 1) :
    0 ≤ combined S R f ∧ combined S R f ≤ 1 :=
  avg_unit R _ fun j => avg_unit S _ fun i => h (i,j)

private lemma count_bound {E : Election V C} {A B : C} {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) [Nonempty V] {a : ℝ} (ha : 0 < a) :
    P.toOuterMeasure {x | a*T < |((x.1.filter fun i => E.prefers i A B).card:ℝ) -
      T * ((prefSet E A B).card / (Fintype.card V:ℝ))|} ≤ 2 * tail T a := by
  let f := fun e : V × Unit => if E.prefers e.1 A B then (1:ℝ) else 0
  let m := fun _ : Unit => (prefSet E A B).card / (Fintype.card V:ℝ)
  have hf (e) : 0 ≤ f e ∧ f e ≤ 1 := by unfold f; split <;> norm_num
  have hm (w) : ∑ v, f (v,w) = (Finset.univ : Finset V).card * m w := by
    simp [f,m,prefSet,mul_div_cancel₀ _ (show (Fintype.card V:ℝ) ≠ 0 by positivity)]
  have hh := orbit_bound (count_orbit hP) f m hf hm ha
  rw [PMF.toOuterMeasure_map_apply] at hh
  refine le_trans (outer_mono_support P ?_) hh
  intro x hx h
  change a * T < |dev singleObj f m x.1|
  have hj : Function.Injective (fun i : V => (i,())) := fun i j h => congrArg Prod.fst h
  rw [dev,singleObj,Finset.sum_image hj.injOn,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    (valid_sample hP hx).1]
  simp only [f,Finset.sum_boole]
  exact h

private lemma match_bound {E : Election V C} {A B : C} (hne : A ≠ B) {T : ℕ} {P : PMF (Sample V)}
    (hP : IsSampleLaw E T A B P) (f : V × V → ℝ) (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    P.toOuterMeasure {x | 2*a*T < |(∑ e ∈ x.2, f e) -
      x.2.card * combined (prefSet E A B) (prefSet E B A) f|} ≤ 4 * tail T a := by
  let S := prefSet E A B
  let R := prefSet E B A
  let m := fun j => avg S (fun i => f (i,j))
  let g := fun e : V × V => m e.1
  let n := fun _ : V => avg R m
  have h₁ := orbit_bound (left_orbit hne hP) f m hf (fun w => avg_sum S (fun i => f (i,w))) ha
  have h₂ := orbit_bound (right_orbit hne hP) g n (fun e => avg_unit S _ (fun i => hf (i,e.1)))
    (fun _ => avg_sum R m) ha
  have he : (4:ENNReal) * tail T a = 2 * tail T a + 2 * tail T a := by ring
  rw [he]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  intro x hx
  change a*T < |dev Prod.snd f m x| ∨ a*T < |dev reversed g n x|
  have eq : dev Prod.snd f m x + dev reversed g n x =
      (∑ e ∈ x.2, f e) - x.2.card * combined S R f := by
    unfold dev reversed
    rw [Finset.sum_image Prod.swap_injective.injOn,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp only [g,n,Prod.fst_swap,Finset.sum_const,nsmul_eq_mul]
    change _ + ((∑ e ∈ x.2, m e.2) - (x.2.card:ℝ) * combined S R f) = _
    ring
  change 2*a*T < |(∑ e ∈ x.2, f e) - x.2.card * combined S R f| at hx
  rw [← eq] at hx
  by_contra! h
  exact hx.not_ge ((abs_add_le _ _).trans (by linarith [h.1,h.2]))

private def ratio (x y : ℝ) := x / (x+y)

private lemma ratio_close {N u a b c d : ℝ} (hN : 0 < N) (hu : 0 ≤ u)
    (hN' : N ≤ a+b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c+d)
    (h₁ : |a-c| ≤ u*N) (h₂ : |b-d| ≤ u*N) : |ratio a b - ratio c d| ≤ u := by
  have hab := hN.trans_le hN'
  have hn : |a*(c+d)-c*(a+b)| ≤ u*N*(c+d) := by
    rw [show a*(c+d)-c*(a+b) = (a-c)*d - (b-d)*c by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_right h₁ hd,mul_le_mul_of_nonneg_right h₂ hc]
  unfold ratio
  rw [div_sub_div _ _ hab.ne' hcd.ne',abs_div,abs_of_pos (mul_pos hab hcd),div_le_iff₀ (mul_pos hab hcd)]
  rw [mul_comm (a+b) c]
  refine hn.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN' hu) hcd.le

private lemma min_close {a b c d u : ℝ} (h₁ : |a-c| ≤ u) (h₂ : |b-d| ≤ u) :
    |min a b - min c d| ≤ u := by
  apply abs_le.mpr
  obtain ⟨ha,hc⟩ := abs_le.mp h₁
  obtain ⟨hb,hd⟩ := abs_le.mp h₂
  simp only [min_def]; split_ifs <;> constructor <;> linarith

private lemma score_close {w s x y m n p k : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hx : |x-y| ≤ k) (hm : |m-n| ≤ k) (hs : |s-m*p| ≤ 2*k) :
    |(x+w*s)-(y+w*(n*p))| ≤ 4*k := by
  have h : |s-n*p| ≤ 3*k := by
    rw [show s-n*p = (s-m*p)+(m-n)*p by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp.1]
    linarith only [hs,hm,mul_le_of_le_one_right (abs_nonneg (m-n)) hp.2]
  rw [show (x+w*s)-(y+w*(n*p)) = (x-y)+w*(s-n*p) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hw]
  linarith only [hx,h,mul_le_of_le_one_left (abs_nonneg (s-n*p)) hw']

private lemma normalized_close {N x y X Y p q r s a w : ℝ}
    (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 < a) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hxy : x+y=N) (hXY : X+Y=N) (h₁ : |x-X| ≤ a*N)
    (h₂ : |r-min x y*p| ≤ 2*a*N) (h₃ : |s-min x y*q| ≤ 2*a*N) :
    |ratio (x+w*r) (y+w*s) - ratio (X+w*(min X Y*p)) (Y+w*(min X Y*q))| ≤ 4*a := by
  have h₄ : |y-Y| ≤ a*N := by rw [show y-Y = -(x-X) by linarith, abs_neg]; exact h₁
  have hm := min_close h₁ h₄
  have h₅ := score_close hw hw' hp h₁ hm (show |r-min x y*p| ≤ 2*(a*N) by linarith only [h₂])
  have h₆ := score_close hw hw' hq h₄ hm (show |s-min x y*q| ≤ 2*(a*N) by linarith only [h₃])
  have hmn : 0 ≤ min X Y := le_min hX hY
  have hwp := mul_nonneg hw (mul_nonneg hmn hp.1)
  have hwq := mul_nonneg hw (mul_nonneg hmn hq.1)
  refine ratio_close hN (by positivity) ?_ (add_nonneg hX hwp) (add_nonneg hY hwq) ?_ ?_ ?_
  · linarith only [hxy,mul_nonneg hw hr,mul_nonneg hw hs]
  · linarith only [hXY,hN,hwp,hwq]
  · rw [mul_assoc]; exact h₅
  · rw [mul_assoc]; exact h₆

private def forward (D : V ⊕ C → V ⊕ C → ℝ) (A B : C) (p : V × V) : ℝ :=
  delibIndicator D A B p.1 p.2
private def backward (D : V ⊕ C → V ⊕ C → ℝ) (A B : C) (p : V × V) : ℝ :=
  delibIndicator D B A p.1 p.2

private lemma combined_eq (S R : Finset V) (f : V × V → ℝ) :
    combined S R f = (∑ i ∈ S, ∑ j ∈ R, f (i,j)) / ((S.card:ℝ) * R.card) := by
  unfold combined avg
  rw [← Finset.sum_div,Finset.sum_comm,div_div]

private lemma combined_fwd (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (A B : C) :
    combined (prefSet E A B) (prefSet E B A) (forward D A B) = fracAgree E D A B :=
  combined_eq _ _ _

private lemma combined_rev (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (A B : C) :
    combined (prefSet E A B) (prefSet E B A) (backward D A B) = fracAgree E D B A := by
  rw [combined_eq,fracAgree, Finset.sum_comm, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  simp only [backward,delibIndicator,add_comm]

private lemma sample_ratio (D : V ⊕ C → V ⊕ C → ℝ) (E : Election V C) (A B : C)
    {T : ℕ} (ht : 0 < T) (w : ℝ) (x : Sample V) :
    sampleWeight E D T w A B x =
      ratio (((x.1.filter (fun v => E.prefers v A B)).card : ℝ) + w * (∑ e ∈ x.2, forward D A B e))
        (((x.1.filter (fun v => E.prefers v B A)).card : ℝ) + w * (∑ e ∈ x.2, backward D A B e)) := by
  have hn : (T:ℝ) ≠ 0 := by positivity
  simp only [sampleWeight,matchedAgree,forward,backward,delibIndicator,ratio,Finset.natCast_card_filter,
    ← add_div,div_div_div_cancel_right₀ hn]

private lemma population_ratio (D : V ⊕ C → V ⊕ C → ℝ) (E : Election V C) (A B : C)
    [Nonempty V] (w : ℝ) {t : ℝ} (ht : 0 < t) :
    let X := t * (prefSet E A B).card
    let Y := t * (prefSet E B A).card
    fracWeight E D w A B = ratio (X+w*(min X Y * fracAgree E D A B))
      (Y+w*(min X Y * fracAgree E D B A)) := by
  have hn : (Fintype.card V:ℝ) ≠ 0 := by positivity
  dsimp only
  simp only [fracWeight,fracScore,fracWins,← add_div,div_div_div_cancel_right₀ hn,
    ← mul_min_of_nonneg _ _ ht.le]
  let x : ℝ := (prefSet E A B).card
  let y : ℝ := (prefSet E B A).card
  let p := fracAgree E D A B
  let q := fracAgree E D B A
  have sc (a b : ℝ) : ratio a b = ratio (t*a) (t*b) := by
    unfold ratio
    rw [← mul_add,mul_div_mul_left _ _ ht.ne']
  change ratio (x+w*(min x y * p)) (y+w*(min y x * q)) = _
  rw [min_comm y x, sc]
  congr 1 <;> ring

private lemma sum_counts (E : Election V C) (A B : C) (hne : A ≠ B) (s : Finset V) :
    ((s.filter (fun v => E.prefers v A B)).card:ℝ) + (s.filter (fun v => E.prefers v B A)).card = s.card := by
  have he : s.filter (fun v => E.prefers v B A) = s.filter (fun v => ¬E.prefers v A B) := by
    apply Finset.filter_congr
    exact fun i _ => flip_pref i hne.symm
  rw [he, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]

private lemma single_pair {E : Election V C} {A B : C} (hne : A ≠ B) {T : ℕ} (ht : 0 < T)
    [Nonempty V] {P : PMF (Sample V)} (hP : IsSampleLaw E T A B P)
    (D : V ⊕ C → V ⊕ C → ℝ) {a : ℝ} (ha : 0 < a) :
    P.toOuterMeasure {x | 4*a < |sampleWeight E D T wStar A B x - fracWeight E D wStar A B|} ≤
      10 * tail T a := by
  let L := prefSet E A B
  let R := prefSet E B A
  let f := forward D A B
  let g := backward D A B
  have hf (e) : 0 ≤ f e ∧ f e ≤ 1 := by unfold f forward delibIndicator; split <;> norm_num
  have hg (e) : 0 ≤ g e ∧ g e ≤ 1 := by unfold g backward delibIndicator; split <;> norm_num
  have h₀ := count_bound hP ha
  have h₁ := match_bound hne hP f hf ha
  have h₂ := match_bound hne hP g hg ha
  rw [show (10:ENNReal) * tail T a = 2 * tail T a + (4 * tail T a + 4 * tail T a) by ring]
  refine le_trans (outer_mono_support P ?_) ((measure_union_le _ _).trans
    (add_le_add h₀ ((measure_union_le _ _).trans (add_le_add h₁ h₂))))
  intro z hz hbad
  let x : ℝ := (z.1.filter fun v => E.prefers v A B).card
  let y : ℝ := (z.1.filter fun v => E.prefers v B A).card
  let t := (T:ℝ) / Fintype.card V
  let X := t * L.card
  let Y := t * R.card
  let r := ∑ e ∈ z.2, f e
  let s := ∑ e ∈ z.2, g e
  let p := combined L R f
  let q := combined L R g
  change a*T < |x - T * (L.card / (Fintype.card V:ℝ))| ∨
    2*a*T < |r - z.2.card * p| ∨ 2*a*T < |s - z.2.card * q|
  by_contra! h
  obtain ⟨hc,_,_,_,hm⟩ := valid_sample hP hz
  have hm' : (z.2.card:ℝ) = min x y := by rw [hm,Nat.cast_min]
  have hxy : x+y = T := (sum_counts E A B hne z.1).trans (congrArg Nat.cast hc)
  have hn : (Fintype.card V:ℝ) ≠ 0 := by positivity
  have hXY : X+Y = T := by
    have he : (L.card:ℝ) + R.card = Fintype.card V := by
      exact (sum_counts E A B hne Finset.univ).trans (congrArg Nat.cast Finset.card_univ)
    unfold X Y t
    rw [← mul_add,he,div_mul_cancel₀ _ hn]
  have ht' : 0 < t := by unfold t; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hw : 0 ≤ wStar ∧ wStar ≤ 1 := by
    unfold wStar
    constructor <;> nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [show (T:ℝ) * (L.card / (Fintype.card V:ℝ)) = X by unfold X t; ring,hm'] at h
  change 4*a < |sampleWeight E D T wStar A B z - fracWeight E D wStar A B| at hbad
  rw [sample_ratio _ _ _ _ ht, population_ratio _ _ _ _ _ ht', ← combined_fwd, ← combined_rev] at hbad
  have hr : 0 ≤ r := Finset.sum_nonneg fun e _ => (hf e).1
  have hs : 0 ≤ s := Finset.sum_nonneg fun e _ => (hg e).1
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  exact hbad.not_ge (normalized_close (by positivity : (0:ℝ) < T) hx hy hX hY hr hs ha hw.1 hw.2
    (combined_unit L R f hf) (combined_unit L R g hg) hxy hXY h.1 h.2.1 h.2.2)

private lemma enough_samples {m T : ℕ} {ε δ : ℝ} (hm : 2 ≤ m) (he : 0 < ε) (hd : 0 < δ)
    (hd' : δ < 1) (h : 768 / ε ^ 2 * Real.log (m / δ) ≤ T) :
    0 < T ∧ ((m*m : ℕ):ENNReal) * (10 * tail T (ε/4)) ≤ ENNReal.ofReal δ := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hlog : 0 < Real.log (m/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have hT : (0:ℝ) < T := lt_of_lt_of_le (by positivity) h
  refine ⟨by exact_mod_cast hT, ?_⟩
  have he' : (6:ℝ)*Real.log (m/δ) ≤ (ε/4)^2 * T / 8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < ε^2)] at h
    linarith only [h]
  have hex : Real.exp (-((ε/4)^2 * T / 8)) ≤ (δ / m) ^ 6 := by
    refine (Real.exp_le_exp.mpr (neg_le_neg he')).trans_eq ?_
    rw [Real.exp_neg,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log (div_pos hm0 hd),← inv_pow,inv_div]
  have hsmall : δ^6 ≤ δ := pow_le_of_le_one hd.le hd'.le (by decide : (6:ℕ) ≠ 0)
  have hbig : (10:ℝ) ≤ (m:ℝ)^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hm' 4
    linarith only [hh]
  have hr : (m:ℝ)*m * (10 * (δ / m)^6) ≤ δ := by
    have haux := mul_le_mul hbig hsmall (by positivity) (by positivity)
    calc
      _ = (10 * δ^6) / (m:ℝ)^4 := by field_simp <;> ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < (m:ℝ)^4)).mpr (by linarith only [haux])
  have hreal := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex
    (by norm_num : (0:ℝ) ≤ 10)) (show 0 ≤ (m:ℝ)*m by positivity)).trans hr
  have hens := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10)] at hens
  unfold tail
  norm_num at hens ⊢
  exact hens

end

theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V C : Type) [Fintype V] [Fintype C] (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ),
        IsPseudometric D → Consistent E D →
        ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        ∀ T : ℕ, c / ε ^ 2 * Real.log (Fintype.card C / δ) ≤ T → T ≤ Fintype.card V →
        ∀ J : PMF (C → C → Finset V × Finset (V × V)),
          (∀ A B : C, A ≠ B → IsSampleLaw E T A B (J.map (fun s => s A B))) →
          ENNReal.ofReal (1 - δ) ≤
            J.toOuterMeasure {s | ∀ A B : C, A ≠ B →
              |sampleWeight E D T wStar A B (s A B) - fracWeight E D wStar A B| ≤ ε} := by
  classical
  refine ⟨768,by norm_num,?_⟩
  intro V C _ _ E D _ _ ε δ he hd T hT ht J hJ
  by_cases hd' : 1 ≤ δ
  · rw [ENNReal.ofReal_of_nonpos (by linarith : 1-δ ≤ 0)]
    exact bot_le
  have hu : J.toOuterMeasure Set.univ = 1 := (J.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
  by_cases hm : 2 ≤ Fintype.card C
  · obtain ⟨hp,htail⟩ := enough_samples hm he hd (lt_of_not_ge hd') hT
    have : Nonempty V := Fintype.card_pos_iff.mp (hp.trans_le ht)
    let bad := fun p : C × C => {s : C → C → Sample V | p.1 ≠ p.2 ∧
      ε < |sampleWeight E D T wStar p.1 p.2 (s p.1 p.2) - fracWeight E D wStar p.1 p.2|}
    have hb (p : C × C) : J.toOuterMeasure (bad p) ≤ 10 * tail T (ε/4) := by
      rcases p with ⟨A,B⟩
      by_cases hab : A = B
      · simp [bad,hab]
      have hh := single_pair hab hp (hJ A B hab) D (by positivity : 0 < ε/4)
      rw [PMF.toOuterMeasure_map_apply, show 4*(ε/4) = ε by ring] at hh
      exact le_trans (measure_mono (fun s hs => hs.2)) hh
    have htotal : J.toOuterMeasure (⋃ p, bad p) ≤ ENNReal.ofReal δ := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun p _ => hb p)).trans ?_)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul]
      exact htail
    rw [ENNReal.ofReal_sub _ hd.le,ENNReal.ofReal_one,tsub_le_iff_right,← hu]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl htotal))
    intro s _
    by_cases h : ∀ A B, A ≠ B → |sampleWeight E D T wStar A B (s A B) - fracWeight E D wStar A B| ≤ ε
    · exact .inl h
    push Not at h
    obtain ⟨A,B,hne,hbad⟩ := h
    exact .inr (Set.mem_iUnion.mpr ⟨(A,B),hne,hbad⟩)
  · have hall : ∀ A B : C, A = B := by
      intro A B
      by_contra hn
      exact hm (Fintype.one_lt_card_iff.mpr ⟨A,B,hn⟩)
    refine le_trans (b := (1 : ENNReal)) ?_ (le_of_eq (Eq.symm ?_))
    · exact (ENNReal.ofReal_le_ofReal (by linarith : 1-δ ≤ 1)).trans_eq ENNReal.ofReal_one
    · apply (J.toOuterMeasure_apply_eq_one_iff _).mpr
      intro _ _ A B hn
      exact (hn (hall A B)).elim

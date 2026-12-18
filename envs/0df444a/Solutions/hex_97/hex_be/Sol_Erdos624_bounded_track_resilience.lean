-- Prove2me | solution 1 for Erdos624.bounded_track_resilience
-- status  : ACCEPTED   (disprove)
-- author  : @soup
-- created : 2026-12-18T07:28:19.314049+00:00
-- url     : https://prove2.me/submissions/bd998751-2c2e-4c3f-a755-fca072268309

import Mathlib
open Finset

/- Adapted from the two-field construction in JenW1N's disproof of Erdős 624:
   https://conjectures.io/results/6f349986-c876-4902-8b27-52f19652d5cb
   Here tracks separate the branches, the two repairs, and ten extra bits.
   We find the short three-dimensional marker one vector at a time. -/
namespace TrackCover
noncomputable section
open scoped Classical
open Module LinearMap

private abbrev B := ZMod 2
local notation "dim" => finrank B

section Rank
variable {V W T : Type} [AddCommGroup V] [Module B V] [Fintype V]
  [AddCommGroup W] [Module B W] [Fintype W] [AddCommGroup T] [Module B T] [Fintype T]

local instance mapFinite : Fintype (V →ₗ[B] W) :=
  Fintype.ofInjective (fun f : V →ₗ[B] W => (f : V → W)) DFunLike.coe_injective

private lemma size (V : Type) [AddCommGroup V] [Module B V] [Fintype V] :
    Fintype.card V = 2 ^ dim V := by
  rw [Module.card_eq_pow_finrank (K := B), ZMod.card]

omit [Fintype W] in
private lemma zero_count (p : T →ₗ[B] W) (hp : Function.Surjective p) :
    #{t | p t = 0} * 2 ^ dim W = Fintype.card T := by
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top] at h
  have he : #{t | p t = 0} = Fintype.card (ker p) := (Fintype.card_subtype _).symm
  rw [he, size, size T, ← pow_add, add_comm, h]

-- A large nullspace contains the image of an injective map out of B^d.
-- For each such injection the restriction is uniform on all linear maps.
private lemma rank_count (K : Submodule B V) (d : ℕ)
    (p : T →ₗ[B] (V →ₗ[B] W)) (hp : Function.Surjective p) :
    #{t | d ≤ dim (K ⊓ ker (p t) : Submodule B V)} * 2 ^ (d * dim W) ≤
      2 ^ (d * dim K) * Fintype.card T := by
  let D := Fin d → B
  have hd : dim D = d := by simp [D]
  let S := {e : D →ₗ[B] K // Function.Injective e}
  let inc (e : S) := K.subtype.comp e.val
  let test (e : S) : T →ₗ[B] (D →ₗ[B] W) :=
    { toFun := fun t => (p t).comp (inc e)
      map_add' := by intros; simp [LinearMap.add_comp]
      map_smul' := by intros; simp [LinearMap.smul_comp] }
  have hs (e : S) : Function.Surjective (test e) := by
    have hi : Function.Injective (inc e) := K.subtype_injective.comp e.property
    obtain ⟨g, hg⟩ := (inc e).exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
    intro f
    obtain ⟨t, ht⟩ := hp (f.comp g)
    refine ⟨t, ?_⟩
    change (p t).comp (inc e) = f
    rw [ht, LinearMap.comp_assoc, hg, LinearMap.comp_id]
  let event (e : S) := univ.filter fun t => test e t = 0
  have hsub : (univ.filter fun t => d ≤ dim (K ⊓ ker (p t) : Submodule B V)) ⊆
      univ.biUnion event := by
    intro t ht
    let L := K ⊓ ker (p t)
    have h : dim D ≤ dim L := by rw [hd]; exact (mem_filter.mp ht).2
    obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
    let e := (Submodule.inclusion (show L ≤ K from inf_le_left)).comp f
    have he : Function.Injective e :=
      (Submodule.inclusion_injective (show L ≤ K from inf_le_left)).comp hf
    refine mem_biUnion.mpr ⟨⟨e, he⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    apply LinearMap.ext
    intro v
    exact (f v).property.2
  have hc : Fintype.card S ≤ 2 ^ (d * dim K) := by
    apply (Fintype.card_subtype_le (fun e : D →ₗ[B] K => Function.Injective e)).trans
    rw [size, Module.finrank_linearMap, hd]
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  have ha (e : S) : #(event e) * 2 ^ (d * dim W) = Fintype.card T := by
    have h := zero_count (test e) (hs e)
    rw [Module.finrank_linearMap, hd] at h
    convert h using 2
    apply congrArg Finset.card
    ext t
    simp [event]
  simp_rw [ha]
  simpa using Nat.mul_le_mul_right (Fintype.card T) hc

private lemma cut_dim (K : Submodule B V) (p : V →ₗ[B] W) :
    dim K ≤ dim (K ⊓ ker p : Submodule B V) + dim W := by
  have h := K.finrank_sup_add_finrank_inf_eq (ker p)
  have h₁ := (K ⊔ ker p : Submodule B V).finrank_le
  have h₂ := p.finrank_range_add_finrank_ker
  have h₃ := (LinearMap.range p).finrank_le
  omega
end Rank

attribute [local instance] mapFinite

section Masks
variable {I : Type} [Fintype I]
private abbrev Vec (I : Type) := I → B
private abbrev Space (I : Type) := Submodule B (Vec I)

private def boxSpace (s : Finset I) : Space I where
  carrier := {v | ∀ i ∉ s, v i = 0}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw i hi; simp [hv i hi, hw i hi]
  smul_mem' := by intro a v hv i hi; simp [hv i hi]

omit [Fintype I] in
private lemma box_mono {s t : Finset I} (h : s ⊆ t) : boxSpace s ≤ boxSpace t :=
  fun _ hv i hi => hv i (mt (@h i) hi)

private def mask (v : Vec I) := univ.filter fun i => v i ≠ 0
private def bits (s : Finset I) : Vec I := fun i => if i ∈ s then 1 else 0

private lemma bits_mask (v : Vec I) : bits (mask v) = v := by
  funext i
  have h : ∀ x : B, x ≠ 0 → x = 1 := by decide
  by_cases hi : v i = 0 <;> simp [bits, mask, *]

private lemma mask_sub {s : Finset I} {v : Vec I} :
    mask v ⊆ s ↔ v ∈ boxSpace s := by
  constructor
  · intro h i hi
    by_contra hn
    exact hi (h (mem_filter.mpr ⟨mem_univ _, hn⟩))
  · intro hv i hi
    exact by_contra fun hn => (mem_filter.mp hi).2 (hv i hn)

omit [Fintype I] in
private lemma box_dim (s : Finset I) : dim (boxSpace s) = #s := by
  let e : boxSpace s ≃ₗ[B] (s → B) :=
    { toFun := fun v i => v.val i
      invFun := fun f => ⟨fun i => if h : i ∈ s then f ⟨i,h⟩ else 0,
        by intro i hi; simp [hi]⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s <;> simp [hi]
        exact (v.property i hi).symm
      right_inv := by intro f; funext i; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

-- In any binary space, at most half the vectors are active at one coordinate.
private lemma half (H : Space I) (i : I) :
    2 * #{v : H | v.val i ≠ 0} ≤ Fintype.card H := by
  let s := univ.filter fun v : H => v.val i ≠ 0
  by_cases hs : s.Nonempty
  · obtain ⟨w, hw⟩ := hs
    have one (v : H) (hv : v ∈ s) : v.val i = 1 :=
      (show ∀ z : B, z ≠ 0 → z = 1 by decide) _ (mem_filter.mp hv).2
    have h : #s ≤ #(univ.filter fun v : H => ¬ v.val i ≠ 0) := by
      apply card_le_card_of_injOn (fun v => v - w) _ sub_left_injective.injOn
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _, not_not.mpr (by
        change v.val i - w.val i = 0
        rw [one v hv, one w hw, sub_self])⟩
    have he := card_filter_add_card_filter_not (s := univ) (fun v : H => v.val i ≠ 0)
    rw [card_univ] at he
    change 2 * #s ≤ _
    unfold s at *
    omega
  · change 2 * #s ≤ _
    simp [not_nonempty_iff_eq_empty.mp hs]

private lemma short (H E : Space I) (R : Finset I) (h : dim E + 5 ≤ dim H) :
    ∃ v ∈ H, v ∉ E ∧ 31 * #(R.filter fun i => v i ≠ 0) ≤ 16 * #R := by
  let s := univ.filter fun v : H => v.val ∉ E
  have he : #{v : H | v.val ∈ E} ≤ Fintype.card E := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun v => (⟨v.val.val, (mem_filter.mp v.property).2⟩ : E))
      (fun _ _ hv => Subtype.ext (Subtype.ext (congrArg (fun x : E => x.val) hv)))
  have hs : 31 * Fintype.card H ≤ 32 * #s := by
    have h₁ := card_filter_add_card_filter_not (s := univ) (fun v : H => v.val ∈ E)
    rw [card_univ] at h₁
    have h₂ : Fintype.card E * 32 ≤ Fintype.card H := by
      rw [size, size H, show 32 = (2 : ℕ)^5 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) h
    unfold s
    omega
  let cost (v : H) := #(R.filter fun i => v.val i ≠ 0)
  have ht : 2 * ∑ v : H, cost v ≤ #R * Fintype.card H := by
    have hc (v : H) : cost v = ∑ i ∈ R, if v.val i ≠ 0 then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]
    simp_rw [hc]
    rw [sum_comm, mul_sum]
    apply le_trans _ (sum_const_nat (s := R) (f := fun _ => Fintype.card H) (fun _ _ => rfl)).le
    exact sum_le_sum fun i _ => by simpa only [sum_boole, Nat.cast_id] using half H i
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have hne : s.Nonempty := card_pos.mp (by omega)
  by_contra! hn
  have hl : ∑ _v ∈ s, 16 * #R < ∑ v ∈ s, 31 * cost v :=
    sum_lt_sum_of_nonempty hne fun v hv => hn v.val v.property (mem_filter.mp hv).2
  rw [sum_const, smul_eq_mul, ← mul_sum] at hl
  have hle : ∑ v ∈ s, cost v ≤ ∑ v : H, cost v := sum_le_sum_of_subset (subset_univ s)
  nlinarith [Nat.mul_le_mul_right (#R) hs]

-- Add a vector, paying for at most 16/31 of the still unused coordinates.
private lemma grow {Y A : Finset I} (H : Space I) (hY : H ≤ boxSpace Y)
    (ha : A ⊆ Y) (hh : 10 ≤ dim H) :
    ∃ C, A ⊆ C ∧ C ⊆ Y ∧ 31 * #C ≤ 16 * #Y + 15 * #A ∧
      min 3 (dim (H ⊓ boxSpace A : Space I) + 1) ≤ dim (H ⊓ boxSpace C : Space I) := by
  by_cases h : dim (H ⊓ boxSpace A : Space I) + 5 ≤ dim H
  case neg =>
    have := card_le_card ha
    exact ⟨A, Subset.rfl, ha, by omega, by omega⟩
  obtain ⟨v, hv, he, hc⟩ := short H _ (Y \ A) h
  have hm := mask_sub.mpr (hY hv)
  refine ⟨A ∪ mask v, subset_union_left, union_subset ha hm, ?_, ?_⟩
  · have heq : ((Y \ A).filter fun i => v i ≠ 0) = (A ∪ mask v) \ A := by
      rw [union_sdiff_left]
      ext i
      by_cases hi : i ∈ mask v
      · have hvi := (mem_filter.mp hi).2
        simp [hi, hm hi, hvi]
      · have hvi : v i = 0 := by simpa [mask] using hi
        simp [hi, hvi]
    rw [heq, card_sdiff_of_subset subset_union_left, card_sdiff_of_subset ha] at hc
    have := card_le_card ha
    omega
  · apply (min_le_right _ _).trans
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_not_ge (inf_le_inf_left _ (box_mono subset_union_left))
      fun hle => he (hle (show v ∈ (H ⊓ boxSpace (A ∪ mask v) : Space I) from
        ⟨hv, mask_sub.mp subset_union_right⟩))

private lemma extensions {Y A : Finset I} (ha : A ⊆ Y) (n : ℕ) (hn : #A + 2 * n ≤ #Y)
    (P : Finset I → Prop) [DecidablePred P]
    (hp : ∀ C, A ⊆ C → C ⊆ Y → #C ≤ #A + n → P C) :
    2 ^ (2*n) ≤ 2 * #(univ.filter P) := by
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq
    (show 2*n ≤ #(Y \ A) by rw [card_sdiff_of_subset ha]; omega)
  let t := s.powerset.filter fun c => #c ≤ n
  have hc : #(s.powerset.filter fun c => ¬ #c ≤ n) ≤ #t := by
    apply card_le_card_of_injOn (fun c => s \ c)
    · intro c h
      obtain ⟨hc, hn'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
        by rw [card_sdiff_of_subset (mem_powerset.mp hc)]; omega⟩
    · intro c hc d hd he
      have h := congrArg (fun z => s \ z) he
      simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hc).1),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hd).1)] using h
  have ht : #t ≤ #(univ.filter P) := by
    have sub (c : Finset I) (h : c ∈ t) : c ⊆ Y \ A :=
      (mem_powerset.mp (mem_filter.mp h).1).trans hs
    apply card_le_card_of_injOn (fun c => A ∪ c)
    · intro c h
      exact mem_filter.mpr ⟨mem_univ _, hp _ subset_union_left
        (union_subset ha ((sub c h).trans sdiff_subset))
        ((card_union_le _ _).trans (Nat.add_le_add_left (mem_filter.mp h).2 _))⟩
    · have hd (c : Finset I) (h : c ∈ t) : Disjoint A c :=
        disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (sub c h hj)).2 hi
      intro c h d h' he
      have := congrArg (fun z => z \ A) he
      simpa only [union_sdiff_cancel_left (hd c h), union_sdiff_cancel_left (hd d h')] using this
  have he := card_filter_add_card_filter_not (s := s.powerset) (fun c => #c ≤ n)
  rw [card_powerset, hcard] at he
  unfold t at *
  omega
end Masks

section Sampling
variable {R J Ω : Type} [Fintype R] [Fintype J] [Fintype Ω] [Nonempty Ω]

-- A product of coordinate weights is a test for one request. Bound its mean
-- by independence, then sum over requests before choosing the assignment.
private lemma select_product (w : R → J → Ω → ℝ) (c : R → J → ℝ) (M T : ℝ)
    (hw : ∀ r i x, 0 ≤ w r i x)
    (hc : ∀ r i, ∑ x, w r i x ≤ c r i * Fintype.card Ω)
    (hm : ∀ r, ∏ i, c r i ≤ M) (ht : Fintype.card R * M < T) :
    ∃ x : J → Ω, ∀ r, ∏ i, w r i (x i) < T := by
  have h (r : R) : ∑ x : J → Ω, ∏ i, w r i (x i) ≤ M * Fintype.card (J → Ω) := by
    rw [← Fintype.prod_sum (w r)]
    refine (prod_le_prod (fun i _ => sum_nonneg fun x _ => hw r i x)
      (fun i _ => hc r i)).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (hm r) (by positivity)
  have hs : ∑ x : J → Ω, ∑ r, ∏ i, w r i (x i) < ∑ _x : J → Ω, T := by
    rw [sum_comm]
    refine lt_of_le_of_lt (sum_le_sum fun r _ => h r) ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    rw [mul_comm _ T]
    exact mul_lt_mul_of_pos_right ht (by positivity)
  obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt hs
  exact ⟨x, fun r => lt_of_le_of_lt (single_le_sum
    (fun r _ => prod_nonneg fun i _ => hw r i (x i)) (mem_univ r)) hx⟩

private lemma few_events (E : R → J → Finset Ω) (m : ℕ)
    (hr : Fintype.card R ≤ 2 ^ m)
    (he : ∀ r, ∑ i, #(E r i) ≤ Fintype.card Ω) :
    ∃ x : J → Ω, ∀ r, #{i | x i ∈ E r i} < m + 2 := by
  let w (r : R) (i : J) (x : Ω) : ℝ := if x ∈ E r i then 2 else 1
  let p (r : R) (i : J) := (#(E r i) : ℝ) / Fintype.card Ω
  have hΩ : (0 : ℝ) < Fintype.card Ω := by positivity
  have hc (r : R) (i : J) : ∑ x, w r i x ≤ Real.exp (p r i) * Fintype.card Ω := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hΩ.le)
    have heq (x : Ω) : w r i x = (if x ∈ E r i then 1 else 0 : ℝ) + 1 := by
      unfold w; split <;> norm_num
    simp_rw [heq]
    rw [sum_add_distrib, sum_boole, add_mul]
    simp [p, div_mul_cancel₀ _ hΩ.ne']
  have hm (r : R) : ∏ i, Real.exp (p r i) ≤ Real.exp 1 := by
    rw [← Real.exp_sum, Real.exp_le_exp]
    unfold p
    rw [← sum_div, div_le_iff₀ hΩ, one_mul]
    exact_mod_cast he r
  have ht : (Fintype.card R : ℝ) * Real.exp 1 < 2 ^ (m+2) := by
    rw [pow_add]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by exact_mod_cast hr)
      (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by positivity)
  obtain ⟨x, hx⟩ := select_product w (fun r i => Real.exp (p r i)) _ _
    (by intros; unfold w; split <;> norm_num) hc hm ht
  refine ⟨x, fun r => ?_⟩
  have h := hx r
  unfold w at h
  rw [← prod_filter, prod_const] at h
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h

private lemma avoid (bad : R → J → Finset Ω) (c : R → J → ℝ) (M : ℝ)
    (hc : ∀ r i, (#(bad r i) : ℝ) ≤ c r i * Fintype.card Ω)
    (hm : ∀ r, ∏ i, c r i ≤ M) (ht : Fintype.card R * M < 1) :
    ∃ x : J → Ω, ∀ r, ∃ i, x i ∉ bad r i := by
  let w (r : R) (i : J) (x : Ω) : ℝ := if x ∈ bad r i then 1 else 0
  obtain ⟨x, hx⟩ := select_product w c M 1 (by intros; unfold w; split <;> norm_num)
    (fun r i => by simpa [w, sum_boole] using hc r i) hm ht
  refine ⟨x, fun r => ?_⟩
  by_contra! h
  exact (hx r).ne (prod_eq_one fun i _ => if_pos (h i))

private lemma hit (ok : R → J → Finset Ω) (m : ℕ) (hr : Fintype.card R ≤ 2 ^ m)
    (he : ∀ r, (m+1) * Fintype.card Ω ≤ ∑ i, #(ok r i)) :
    ∃ x : J → Ω, ∀ r, ∃ i, x i ∈ ok r i := by
  let p (r : R) (i : J) := -((#(ok r i) : ℝ) / Fintype.card Ω)
  have hΩ : (0 : ℝ) < Fintype.card Ω := by positivity
  have hc (r : R) (i : J) : (#(univ \ ok r i) : ℝ) ≤ Real.exp (p r i) * Fintype.card Ω := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hΩ.le)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
    unfold p
    rw [add_mul, neg_mul, div_mul_cancel₀ _ hΩ.ne']
    linarith
  have hm (r : R) : ∏ i, Real.exp (p r i) ≤ Real.exp (-(↑m + 1)) := by
    rw [← Real.exp_sum, Real.exp_le_exp]
    unfold p
    rw [sum_neg_distrib, neg_le_neg_iff, ← sum_div, le_div_iff₀ hΩ]
    exact_mod_cast he r
  have ht : (Fintype.card R : ℝ) * Real.exp (-(↑m + 1)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h : (2 : ℝ)^m ≤ Real.exp m := by
      simpa only [← Real.exp_nat_mul, mul_one] using
        pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 1 |>.trans' (by norm_num : (2:ℝ) ≤ 1+1)) m
    exact lt_of_le_of_lt ((show (Fintype.card R : ℝ) ≤ 2^m by exact_mod_cast hr).trans h)
      (Real.exp_lt_exp.mpr (by linarith))
  obtain ⟨x, hx⟩ := avoid (fun r i => univ \ ok r i) (fun r i => Real.exp (p r i)) _ hc hm ht
  exact ⟨x, by simpa using hx⟩

-- A list of at most t colors can be decoded from a uniform index in Fin t.
-- A request with (m+1)t trials therefore has miss probability below 2^(-m).
private lemma repair {C : Type} [Nonempty C] [DecidableEq C] (L : J → Finset C)
    (useAt : R → J → Prop) [∀ r, DecidablePred (useAt r)]
    (target : R → C) (m t : ℕ) (ht : 0 < t)
    (hr : Fintype.card R ≤ 2 ^ m) :
    ∃ f : J → C, ∀ r, (m+1) * t ≤
        #{i | useAt r i ∧ target r ∈ L i ∧ #(L i) ≤ t} →
      ∃ i, useAt r i ∧ f i = target r := by
  have dec (i : J) : ∃ d : Fin t → C, #(L i) ≤ t → ∀ c ∈ L i, ∃ j, d j = c := by
    by_cases h : #(L i) ≤ t
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (L i) ≤ Fintype.card (Fin t) by simpa)
      refine ⟨Function.extend e Subtype.val (fun _ => Classical.arbitrary C), fun _ c hc =>
        ⟨e ⟨c,hc⟩, e.injective.extend_apply _ _ _⟩⟩
    · exact ⟨fun _ => Classical.arbitrary C, fun h' => (h h').elim⟩
  choose d hd using dec
  let trials (r : R) := univ.filter fun i => useAt r i ∧ target r ∈ L i ∧ #(L i) ≤ t
  let S := {r : R // (m+1)*t ≤ #(trials r)}
  let ok (s : S) (i : J) := univ.filter fun j => useAt s.val i ∧ d i j = target s.val
  have he (s : S) : (m+1) * Fintype.card (Fin t) ≤ ∑ i, #(ok s i) := by
    rw [Fintype.card_fin]
    refine s.property.trans ?_
    rw [card_eq_sum_ones]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (subset_univ (trials s.val)))
    intro i hi
    obtain ⟨hu, hc, hl⟩ := (mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := hd i hl _ hc
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hu, hj⟩⟩
  let _ : NeZero t := ⟨ht.ne'⟩
  obtain ⟨x, hx⟩ := hit ok m ((Fintype.card_subtype_le _).trans hr) he
  refine ⟨fun i => d i (x i), fun r h => ?_⟩
  obtain ⟨i, hi⟩ := hx ⟨r,h⟩
  exact ⟨i, (mem_filter.mp hi).2⟩
end Sampling

private abbrev Label (I F : Type) [Field F] [Algebra B F] := Vec I →ₗ[B] F × F

section Ratios
variable {I F G : Type} [Fintype I] [Field F] [Algebra B F] [Fintype F]
  [Field G] [Algebra B G] [Fintype G]

private def diff (a : F) : F × F →ₗ[B] F :=
  LinearMap.fst B F F - a • LinearMap.snd B F F

private def eqn (a : F) (p : Label I F) := (diff a).comp p

omit [Fintype I] [Fintype F] in
private lemma eqn_zero (a : F) (p : Label I F) (v : Vec I) :
    eqn a p v = 0 ↔ (p v).1 = a * (p v).2 := by
  simp [eqn, diff, smul_eq_mul, sub_eq_zero]

private def common (s : Finset I) (p : Label I F) := boxSpace s ⊓ ker p
private def outerEq (s : Finset I) (p : Label I F) (a : F) := boxSpace s ⊓ ker (eqn a p)

private lemma count_space (H : Space I) :
    2 ^ dim H = ∑ v : Vec I, if v ∈ H then 1 else 0 := by
  rw [← size H, sum_boole, Nat.cast_id]
  exact Fintype.card_subtype _

-- A vector determines at most one ratio unless both coordinates vanish.
private lemma ratio_sum (s : Finset I) (p : Label I F) :
    ∑ a : F, 2 ^ dim (outerEq s p a) ≤ 2 ^ #s + Fintype.card F * 2 ^ dim (common s p) := by
  simp_rw [count_space]
  rw [← box_dim s, count_space, sum_comm, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases hv : v ∈ boxSpace s
  · by_cases hz : (p v).2 = 0
    · by_cases hu : (p v).1 = 0
      · have h : p v = 0 := Prod.ext hu hz
        simp [outerEq, common, hv, eqn_zero, h]
      · simp [outerEq, common, hv, eqn_zero, hz, hu]
    · have h (a : F) : v ∈ outerEq s p a ↔ a = (p v).1 / (p v).2 := by
        rw [eq_comm (a := a), div_eq_iff hz]
        simp [outerEq, hv, eqn_zero]
      simp [h, hv]
  · simp [outerEq, common, hv]

private def firstEvent (s : Finset I) (p : Label I F) (a : F) : Finset (Label I G) :=
  univ.filter fun q => 1 ≤ dim (outerEq s p a ⊓ ker q : Space I)

private def secondEvent (K : Space I) : Finset (Label I G) :=
  univ.biUnion fun b : G => univ.filter fun q => 3 ≤ dim (K ⊓ ker (eqn b q) : Space I)

private lemma first_sum (s : Finset I) (p : Label I F)
    (h : 2 ^ #s + Fintype.card F * 2 ^ dim (common s p) ≤ 2 ^ (dim G + dim G)) :
    ∑ a : F, #(firstEvent (G := G) s p a) ≤ Fintype.card (Label I G) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ) ^ (dim G + dim G) by positivity)
  rw [sum_mul]
  have ha (a : F) : #(firstEvent (G := G) s p a) * 2 ^ (dim G + dim G) ≤
      2 ^ dim (outerEq s p a) * Fintype.card (Label I G) := by
    have hh := rank_count (outerEq s p a) 1 (LinearMap.id (M := Label I G))
      Function.surjective_id
    rw [one_mul, one_mul, Module.finrank_prod] at hh
    exact hh
  refine (sum_le_sum fun a _ => ha a).trans ?_
  rw [← sum_mul, mul_comm (Fintype.card _)]
  exact Nat.mul_le_mul_right _ ((ratio_sum s p).trans h)

omit [Field F] [Algebra B F] in
private lemma second_sum (K : Space I)
    (h : Fintype.card F * Fintype.card G * 2 ^ (3 * dim K) ≤ 2 ^ (3 * dim G)) :
    ∑ _a : F, #(secondEvent (G := G) K) ≤ Fintype.card (Label I G) := by
  let event (b : G) := univ.filter fun q : Label I G => 3 ≤ dim (K ⊓ ker (eqn b q) : Space I)
  have hb (b : G) : #(event b) * 2 ^ (3 * dim G) ≤
      2 ^ (3 * dim K) * Fintype.card (Label I G) := by
    let P : Label I G →ₗ[B] (Vec I →ₗ[B] G) := (diff b).compRight B
    have hs : Function.Surjective P := by
      intro f
      refine ⟨f.prod 0, ?_⟩
      apply LinearMap.ext
      intro v
      change diff b (f v, 0) = f v
      simp [diff]
    exact rank_count K 3 P hs
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ) ^ (3 * dim G) by positivity)
  have he : #(secondEvent (G := G) K) * 2 ^ (3 * dim G) ≤
      Fintype.card G * (2 ^ (3 * dim K) * Fintype.card (Label I G)) := by
    refine (Nat.mul_le_mul_right _ (card_biUnion_le (s := univ) (t := event))).trans ?_
    rw [sum_mul]
    simpa using sum_le_sum (s := univ) (fun b _ => hb b)
  rw [sum_const, card_univ, smul_eq_mul, mul_assoc]
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_comm (Fintype.card (Label I G))]
  exact Nat.mul_le_mul_right _ h

private def width (m : ℕ) := 100*m + 10
private def budget (m : ℕ) := 20000*m*m
private def sources (I : Type) [Fintype I] (m : ℕ) : Finset (Finset I) :=
  univ.powersetCard (width m)

private lemma width_eq {m : ℕ} (Y : sources I m) : #Y.val = width m :=
  (mem_powersetCard.mp Y.property).2

private lemma budget_small {m : ℕ} (hm : 100 ≤ m) : budget m + 2 ≤ 2^m := by
  unfold budget
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

private lemma source_count (m : ℕ) (hi : Fintype.card I = 2 ^ width m) :
    Fintype.card (sources I m) ≤ 2 ^ (width m * width m) := by
  rw [Fintype.card_coe, sources, card_powersetCard, card_univ, hi, pow_mul]
  exact Nat.choose_le_pow _ _

private lemma within_budget {m : ℕ} (hm : 100 ≤ m) :
    1 + (width m * width m + width m) ≤ budget m := by
  unfold width budget
  nlinarith

-- Choose a fixed number of outer systems. Each Y needs just one system
-- for which the common zero space on Y has dimension at most m.
private lemma choose_outer {m : ℕ} (hm : 100 ≤ m) (hi : Fintype.card I = 2 ^ width m)
    (hf : dim F = 60*m) :
    ∃ p : Fin 3000 → Label I F, ∀ Y : sources I m, ∃ j, dim (common Y.val (p j)) ≤ m := by
  let bad (Y : sources I m) := univ.filter fun p : Label I F => m ≤ dim (common Y.val p)
  let d := 10*m*m
  have hc (Y : sources I m) :
      (#(bad Y) : ℝ) ≤ ((2:ℝ)^d)⁻¹ * Fintype.card (Label I F) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    suffices 2^d * #(bad Y) ≤ Fintype.card (Label I F) by exact_mod_cast this
    have h := rank_count (boxSpace Y.val) m
      (LinearMap.id : Label I F →ₗ[B] Label I F) Function.surjective_id
    rw [box_dim, width_eq, Module.finrank_prod, hf] at h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(m * width m) by positivity)
    rw [← mul_assoc, ← pow_add, mul_comm _ #(bad Y)]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)) h
    unfold width d
    nlinarith
  have ht : (Fintype.card (sources I m) : ℝ) * (((2:ℝ)^d)⁻¹)^3000 < 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity), ← pow_mul]
    have h : width m * width m < d * 3000 := by unfold width d; nlinarith
    exact_mod_cast (source_count m hi).trans_lt (Nat.pow_lt_pow_right (by decide) h)
  obtain ⟨p, hp⟩ := avoid (fun Y (_ : Fin 3000) => bad Y) (fun _ _ => ((2:ℝ)^d)⁻¹) _
    (fun Y _ => hc Y) (by intro; simp) ht
  refine ⟨p, fun Y => ?_⟩
  obtain ⟨j, hj⟩ := hp Y
  exact ⟨j, (lt_of_not_ge fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)).le⟩

private lemma choose_inner {m : ℕ} (hm : 100 ≤ m) (hi : Fintype.card I = 2 ^ width m)
    (hf : dim F = 60*m) (hg : dim G = 40*m) (p : Label I F) :
    ∃ q : F → Label I G, ∀ Y : sources I m, ∀ s ⊆ Y.val, dim (common s p) ≤ m →
      (#s ≤ 75*m → #{a | q a ∈ firstEvent s p a} ≤ 2^m) ∧
      #{a | q a ∈ secondEvent (common s p)} ≤ 2^m := by
  let R := Bool × (Σ Y : sources I m, ↥Y.val.powerset)
  have hr : Fintype.card R ≤ 2 ^ budget m := by
    have hc (Y : sources I m) : Fintype.card Y.val.powerset = 2 ^ width m := by
      rw [Fintype.card_coe, card_powerset, width_eq]
    unfold R
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
    simp_rw [hc]
    rw [sum_const, card_univ, smul_eq_mul]
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (source_count m hi))).trans ?_
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by have := within_budget hm; omega)
  let E (r : R) (a : F) : Finset (Label I G) :=
    let s := r.2.2.val
    if dim (common s p) ≤ m then
      if r.1 then secondEvent (common s p) else
      if #s ≤ 75*m then firstEvent s p a else ∅
    else ∅
  have he (r : R) : ∑ a : F, #(E r a) ≤ Fintype.card (Label I G) := by
    rcases r with ⟨b, Y, s⟩
    by_cases h : dim (common s.val p) ≤ m
    · cases b
      · by_cases hs : #s.val ≤ 75*m
        · simp only [E, h, hs, ↓reduceIte, Bool.false_eq_true]
          apply first_sum
          rw [size F, hf, hg, ← pow_add]
          have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hs
          have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2)
            (show 60*m + dim (common s.val p) ≤ 75*m by omega)
          refine (Nat.add_le_add h₁ h₂).trans ?_
          rw [← mul_two, ← pow_succ]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        · simp [E, h, hs]
      · simp only [E, h, ↓reduceIte]
        apply second_sum
        rw [size F, size G, hf, hg, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp [E, h]
  obtain ⟨q, hq⟩ := few_events E _ hr he
  refine ⟨q, fun Y s hs h => ⟨fun hc => ?_, ?_⟩⟩
  · have h' := hq (false, ⟨Y, ⟨s, mem_powerset.mpr hs⟩⟩)
    simpa [E, h, hc] using h'.le.trans (budget_small hm)
  · have h' := hq (true, ⟨Y, ⟨s, mem_powerset.mpr hs⟩⟩)
    simpa [E, h] using h'.le.trans (budget_small hm)

private def ratio (x : F × F) := x.1 / x.2

private def mainColor (p : Label I F) (q : F → Label I G) (A : Finset I) : F × G :=
  let a := ratio (p (bits A))
  (a, ratio (q a (bits A)))

private def list₁ (p : Label I F) (q : F → Label I G) (s : Finset I) :=
  (univ.filter fun a => q a ∈ firstEvent s p a) ×ˢ (univ : Finset G)

private def list₂ (p : Label I F) (q : F → Label I G) (s : Finset I) :=
  let K := common s p
  (univ.filter fun a => q a ∈ secondEvent K).biUnion fun a =>
    univ.image fun v : K => (a, ratio (q a v.val))

private lemma one_dim (H : Space I) {v : Vec I} (hv : v ∈ H) (h : v ≠ 0) : 1 ≤ dim H := by
  have hl : (⊥ : Space I) < H :=
    lt_of_le_not_ge bot_le fun hle => h (Submodule.mem_bot B |>.mp (hle hv))
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  rw [finrank_bot] at hd
  exact hd

-- Either the inner denominator vanishes on a large subspace, or we can
-- start a short triple with a vector whose denominator is nonzero.
omit [Fintype G] in
private lemma markers {m : ℕ} (hm : 100 ≤ m) (Y : sources I m)
    (H : Space I) (hy : H ≤ boxSpace Y.val) (hh : 10 ≤ dim H) (z : Vec I →ₗ[B] G) :
    (∃ v ∈ H, v ≠ 0 ∧ z v = 0 ∧ #(mask v) ≤ 53*m) ∨
    (∃ C ⊆ Y.val, #C ≤ 91*m ∧ 3 ≤ dim (H ⊓ boxSpace C : Space I) ∧
      ∃ v ∈ H, v ∈ boxSpace C ∧ z v ≠ 0) := by
  have hw : #Y.val = 100*m + 10 := width_eq Y
  have hmask (v : Vec I) (hv : v ∈ H) :
      (Y.val.filter fun i => v i ≠ 0) = mask v := by
    ext i
    simp only [mask, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => mask_sub.mpr (hy hv) (mem_filter.mpr ⟨mem_univ _,h⟩)
  let E := H ⊓ ker z
  by_cases he : 5 ≤ dim E
  · obtain ⟨v,hv,hn,hc⟩ := short E ⊥ Y.val (by rw [finrank_bot]; exact he)
    rw [hmask v hv.1] at hc
    exact Or.inl ⟨v, hv.1, by simpa using hn, hv.2, by omega⟩
  obtain ⟨v,hv,hn,hc⟩ := short H E Y.val (by omega)
  rw [hmask v hv] at hc
  have hz : z v ≠ 0 := fun h => hn ⟨hv,h⟩
  have hd : 1 ≤ dim (H ⊓ boxSpace (mask v) : Space I) :=
    one_dim _ (show v ∈ (H ⊓ boxSpace (mask v) : Space I) from ⟨hv, mask_sub.mp Subset.rfl⟩)
      (fun h => hz (by rw [h, map_zero]))
  obtain ⟨A, hA, hAY, ha, hda⟩ := grow H hy (mask_sub.mpr (hy hv)) hh
  obtain ⟨C, hC, hCY, hcc, hdc⟩ := grow H hy hAY hh
  exact Or.inr ⟨C, hCY, by omega, by omega, v, hv, mask_sub.mp (hA.trans hC), hz⟩

private lemma classify {m : ℕ} (hm : 100 ≤ m) (hf : dim F = 60*m) (hg : dim G = 40*m)
    (p : Label I F) (q : F → Label I G) (Y : sources I m) (a : F) (b : G) :
    (∃ A ⊆ Y.val, mainColor p q A = (a,b)) ∨
    (∃ A ⊆ Y.val, #A ≤ 53*m ∧ ∀ s, A ⊆ s → (a,b) ∈ list₁ p q s) ∨
    (∃ A ⊆ Y.val, #A ≤ 91*m ∧ ∀ s, A ⊆ s → (a,b) ∈ list₂ p q s) := by
  let H := outerEq Y.val p a ⊓ ker (eqn b (q a))
  let z := (LinearMap.snd B G G).comp (q a)
  have hy : H ≤ boxSpace Y.val := fun _ hv => hv.1.1
  have hh : 10 ≤ dim H := by
    have h₁ := cut_dim (boxSpace Y.val) (eqn a p)
    have h₂ := cut_dim (outerEq Y.val p a) (eqn b (q a))
    rw [box_dim, width_eq, width] at h₁
    unfold H outerEq at *
    omega
  have ho (v : Vec I) (hv : v ∈ H) : (p v).1 = a * (p v).2 :=
    (eqn_zero _ _ _).mp hv.1.2
  have hi (v : Vec I) (hv : v ∈ H) : (q a v).1 = b * (q a v).2 :=
    (eqn_zero _ _ _).mp hv.2
  by_cases h : ∃ v ∈ H, (p v).2 ≠ 0 ∧ z v ≠ 0
  · obtain ⟨v,hv,hu,hz⟩ := h
    have h₁ : ratio (p v) = a := (div_eq_iff hu).mpr (ho v hv)
    have h₂ : ratio (q a v) = b := (div_eq_iff (show (q a v).2 ≠ 0 from hz)).mpr (hi v hv)
    exact Or.inl ⟨mask v, mask_sub.mpr (hy hv), by simp [mainColor, bits_mask, h₁, h₂]⟩
  right
  rcases markers hm Y H hy hh z with ⟨v,hv,hn,hz,hc⟩ | ⟨A,hA,hc,hd,v,hv,hva,hz⟩
  · left
    refine ⟨mask v, mask_sub.mpr (hy hv), hc, fun s hs => ?_⟩
    have hq : q a v = 0 := by
      change (q a v).2 = 0 at hz
      exact Prod.ext (by rw [hi v hv, hz, mul_zero]; rfl) hz
    have hdim : 1 ≤ dim (outerEq s p a ⊓ ker (q a) : Space I) :=
      one_dim _ ⟨⟨mask_sub.mp hs, hv.1.2⟩, hq⟩ hn
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hdim⟩⟩,
      mem_univ _⟩
  · right
    have vanish (w : Vec I) (hw : w ∈ H) (hwz : z w ≠ 0) : p w = 0 := by
      have h0 : (p w).2 = 0 := by_contra fun hn => h ⟨w, hw, hn, hwz⟩
      exact Prod.ext (by rw [ho w hw, h0, mul_zero]; rfl) h0
    have allZero (w : Vec I) (hw : w ∈ H) : p w = 0 := by
      by_cases hwz : z w = 0
      · have he := vanish (w+v) (H.add_mem hw hv) (by rw [map_add, hwz, zero_add]; exact hz)
        rwa [map_add, vanish v hv hz, add_zero] at he
      exact vanish w hw hwz
    refine ⟨A, hA, hc, fun s hs => ?_⟩
    have hle : H ⊓ boxSpace A ≤ common s p ⊓ ker (eqn b (q a)) :=
      fun w hw => ⟨⟨box_mono hs hw.2, allZero w hw.1⟩, hw.1.2⟩
    have hm₂ : q a ∈ secondEvent (common s p) :=
      mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr
        ⟨mem_univ _, hd.trans (Submodule.finrank_mono hle)⟩⟩
    have he : ratio (q a v) = b := (div_eq_iff (show (q a v).2 ≠ 0 from hz)).mpr (hi v hv)
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hm₂⟩,
      mem_image.mpr ⟨⟨v, box_mono hs hva, allZero v hv⟩, mem_univ _, Prod.ext rfl he⟩⟩

private lemma repair_color {m : ℕ} (hm : 100 ≤ m) (hi : Fintype.card I = 2 ^ width m)
    (hf : dim F = 60*m) (hg : dim G = 40*m) (L : Finset I → Finset (F × G))
    (t n : ℕ) (hgap : m + t + 1 ≤ 2*n) :
    ∃ f : Finset I → F × G, ∀ Y : sources I m, ∀ c A, A ⊆ Y.val → #A + 2*n ≤ #Y.val →
      (∀ s, A ⊆ s → s ⊆ Y.val → #s ≤ #A + n → c ∈ L s ∧ #(L s) ≤ 2^t) →
      ∃ s ⊆ Y.val, f s = c := by
  let R := ↥(sources I m) × (F × G)
  have hr : Fintype.card R ≤ 2 ^ budget m := by
    unfold R
    rw [Fintype.card_prod, Fintype.card_prod, size F, size G, hf, hg]
    refine (Nat.mul_le_mul_right _ (source_count m hi)).trans ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := within_budget hm
    unfold width at *
    omega
  have ht : 2 * ((budget m + 1) * 2^t) ≤ (2:ℕ) ^ (2*n) := by
    have hb : budget m + 1 ≤ 2^m := by have := budget_small hm; omega
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)).trans ?_
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hgap
  obtain ⟨f, h⟩ := repair L (fun r : R => fun s => s ⊆ r.1.val) Prod.snd
    (budget m) (2^t) (by positivity) hr
  refine ⟨f, fun Y c A ha hn hl => h (Y,c) ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine ht.trans (extensions ha n hn _ ?_)
  exact fun s hs hY hc => ⟨hY, hl s hs hY hc⟩

private lemma branch {m : ℕ} (hm : 100 ≤ m) (hi : Fintype.card I = 2 ^ width m)
    (hf : dim F = 60*m) (hg : dim G = 40*m) (p : Label I F) :
    ∃ f : Fin 3 → Finset I → F × G, ∀ Y : sources I m, dim (common Y.val p) ≤ m →
      ∀ c, ∃ i, ∃ A ⊆ Y.val, f i A = c := by
  obtain ⟨q, hq⟩ := choose_inner hm hi hf hg p
  obtain ⟨f₁, h₁⟩ := repair_color hm hi hf hg (list₁ p q) (41*m) (22*m) (by omega)
  obtain ⟨f₂, h₂⟩ := repair_color hm hi hf hg (list₂ p q) (2*m) (4*m) (by omega)
  refine ⟨![mainColor p q, f₁, f₂], ?_⟩
  rintro Y hY ⟨a,b⟩
  have hw : #Y.val = 100*m + 10 := width_eq Y
  have good (s : Finset I) (hs : s ⊆ Y.val) : dim (common s p) ≤ m :=
    (Submodule.finrank_mono (inf_le_inf_right _ (box_mono hs))).trans hY
  rcases classify hm hf hg p q Y a b with h | ⟨A,ha,hc,hl⟩ | ⟨A,ha,hc,hl⟩
  · exact ⟨0,h⟩
  · refine ⟨1, h₁ Y (a,b) A ha (by omega) ?_⟩
    intro s hs hsy hcard
    refine ⟨hl s hs, ?_⟩
    rw [list₁, card_product, card_univ, size G, hg]
    refine (Nat.mul_le_mul_right _ ((hq Y s hsy (good s hsy)).1 (by omega))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨2, h₂ Y (a,b) A ha (by omega) ?_⟩
    intro s hs hsy _
    refine ⟨hl s hs, ?_⟩
    let K := common s p
    have hK : Fintype.card K ≤ 2^m := by
      rw [size]
      exact Nat.pow_le_pow_right (by decide) (good s hsy)
    let U := univ.filter fun a => q a ∈ secondEvent K
    have hU : #U ≤ 2^m := (hq Y s hsy (good s hsy)).2
    let Z (a : F) := univ.image fun v : K => (a, ratio (q a v.val))
    have hz (a : F) : #(Z a) ≤ 2^m := card_image_le.trans (card_univ.le.trans hK)
    change #(U.biUnion Z) ≤ _
    refine card_biUnion_le.trans ((sum_le_sum fun a _ => hz a).trans ?_)
    rw [sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hU).trans ?_
    rw [← pow_add, two_mul]
end Ratios

private abbrev Tracks := Fin 3000 × Fin 3 × Fin (2 ^ 10)

private lemma cover {m : ℕ} (hm : 100 ≤ m) {I F G : Type} [Fintype I]
    [Field F] [Algebra B F] [Fintype F] [Field G] [Algebra B G] [Fintype G]
    (hi : Fintype.card I = 2 ^ width m) (hf : dim F = 60*m) (hg : dim G = 40*m) :
    ∃ g : Tracks → Finset I → I, ∀ Y : Finset I, #Y = width m →
      ∀ u : I, ∃ i, ∃ A ⊆ Y, g i A = u := by
  have hc : Fintype.card ((F × G) × Fin (2^10)) = Fintype.card I := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, size F, size G,
      hf, hg, hi, ← pow_add, ← pow_add, width]
    congr 1
    omega
  let e := Fintype.equivOfCardEq hc
  obtain ⟨p,hp⟩ := choose_outer hm hi hf
  choose f h using fun j => branch hm hi hf hg (p j)
  refine ⟨fun i A => e (f i.1 i.2.1 A, i.2.2), fun Y hY u => ?_⟩
  let y : sources I m := ⟨Y, mem_powersetCard.mpr ⟨subset_univ _, hY⟩⟩
  obtain ⟨j, hj⟩ := hp y
  obtain ⟨i,A,ha,he⟩ := h j y hj (e.symm u).1
  refine ⟨(j,i,(e.symm u).2), A, ha, ?_⟩
  change e (f j i A, (e.symm u).2) = u
  rw [he, Prod.mk.eta, e.apply_symm_apply]
end
end TrackCover

open TrackCover in
theorem solution : ¬ (∀ r : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ g : Fin r → Finset (Fin (2 ^ k)) → Fin (2 ^ k),
      ∃ Y : Finset (Fin (2 ^ k)), #Y = k ∧ ∃ u : Fin (2 ^ k), ∀ i, ∀ A ⊆ Y, g i A ≠ u) := by
  intro h
  obtain ⟨K,hK⟩ := h (Fintype.card Tracks)
  let m := K + 100
  have hm : 100 ≤ m := by omega
  let F := GaloisField 2 (60*m)
  let G := GaloisField 2 (40*m)
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype G := Fintype.ofFinite G
  have hf : Module.finrank (ZMod 2) F = 60*m := GaloisField.finrank 2 (n := 60*m) (by omega)
  have hg : Module.finrank (ZMod 2) G = 40*m := GaloisField.finrank 2 (n := 40*m) (by omega)
  obtain ⟨g, hg'⟩ := cover hm (Fintype.card_fin (2 ^ width m)) hf hg
  let e := Fintype.equivFin Tracks
  have hk : K ≤ width m := by unfold width m; omega
  obtain ⟨Y, hy, u, hu⟩ := hK _ hk (fun i => g (e.symm i))
  obtain ⟨i,A,ha,he⟩ := hg' Y hy u
  exact hu (e i) A ha (by simpa using he)

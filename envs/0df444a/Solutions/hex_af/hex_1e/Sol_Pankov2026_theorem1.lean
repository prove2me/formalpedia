-- Prove2me | solution 1 for Pankov2026.theorem1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:43:08.553618+00:00
-- url     : https://prove2.me/submissions/45235c44-59b6-4ada-9363-76826305c028

import Theorems.hex_8d.hex_11.Thm_Pankov2026_prop1

open Pankov2026 Finset Module
open scoped Classical

namespace Replacement

local notation "𝔽" => ZMod 2
private abbrev Code (n : ℕ) := Submodule 𝔽 (Fin n → 𝔽)
private abbrev Point (n : ℕ) := Option (Fin n) × 𝔽
private def origin (n : ℕ) : Point n := (none, 0)
private abbrev Labels (n N : ℕ) := Fin N ≃ {p : Point n // p ≠ origin n}

variable {n N d : ℕ}

private theorem bits : ∀ a : 𝔽, a = 0 ∨ a = 1 := by decide

private def sign (a : 𝔽) : ℤ := if a = 0 then 1 else -1

private theorem unit_sign (a : 𝔽) : sign a * sign a = 1 := by
  unfold sign
  split <;> norm_num

private theorem support_inverse (x : Fin N → 𝔽) : indVec (supp x) = x := by
  funext i
  rcases bits (x i) with h | h <;> simp [indVec, supp, h]

-- The zero row accounts for the whole second moment of the row sums.
private theorem balanced {P W : Type} [Fintype P] [Fintype W]
    (f : W → P → 𝔽) (z : W) (hz : ∀ p, f z p = 0)
    (hc : Fintype.card W = Fintype.card P)
    (orth : ∀ p q, p ≠ q → ∑ w, sign (f w p) * sign (f w q) = 0)
    (w : W) (hw : w ≠ z) : ∑ p, sign (f w p) = 0 := by
  let t := fun u => ∑ p, sign (f u p)
  have dot (p q : P) : ∑ u, sign (f u p) * sign (f u q) =
      if p = q then (Fintype.card P : ℤ) else 0 := by
    by_cases h : p = q
    · subst q
      simp [unit_sign, hc]
    · simp [h, orth p q h]
  have total : ∑ u, t u ^ 2 = (Fintype.card P : ℤ) ^ 2 := by
    simp only [t, pow_two, sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _p : P, (Fintype.card P : ℤ) := by
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
        simp_rw [dot]
        simp
      _ = _ := by simp
  have tz : t z = Fintype.card P := by simp [t, hz, sign]
  have rest := sum_erase_add univ (fun u => t u ^ 2) (mem_univ z)
  rw [total, tz] at rest
  have le := single_le_sum (f := fun u => t u ^ 2) (fun u _ => sq_nonneg (t u))
    (mem_erase.mpr ⟨hw, mem_univ w⟩)
  change t w = 0
  nlinarith

private theorem design {P W : Type} [Fintype P] [Fintype W]
    (o : P) (e : Fin N ≃ {p : P // p ≠ o}) (z : W) (f : W → P → 𝔽)
    (ho : ∀ w, f w o = 0) (hz : ∀ p, f z p = 0)
    (hi : Function.Injective (fun w i => f w (e i).val))
    (hp : Fintype.card P = N + 1) (hw : Fintype.card W = N + 1)
    (m : ℕ) (hm : 1 < m) (hN : N + 1 = 4 * m)
    (orth : ∀ p q, p ≠ q → ∑ w, sign (f w p) * sign (f w q) = 0) :
    ∃ B, IsSymmetricDesign (univ : Finset (Fin N)) B N (2 * m) m ∧
      ∀ x, (∃ w, w ≠ z ∧ (fun i => f w (e i).val) = x) ↔ ∃ b ∈ B, indVec b = x := by
  let g := fun w i => f w (e i).val
  let b := fun w => supp (g w)
  have binj : Function.Injective b := by
    intro u v he
    apply hi
    exact (support_inverse (g u)).symm.trans ((congrArg indVec he).trans (support_inverse (g v)))
  let B := (univ.erase z).image b
  have col (p : P) (h : p ≠ o) : ∑ w, sign (f w p) = 0 := by
    simpa [ho, show sign 0 = 1 by rfl] using orth p o h
  refine ⟨B, ⟨by omega, by omega, by omega, by simp, ?_, ?_, ?_⟩, ?_⟩
  · simp [B, card_image_of_injective _ binj, card_erase_of_mem, hw]
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    refine ⟨subset_univ _, ?_⟩
    have bal := balanced f z hz (hw.trans hp.symm) orth u (mem_erase.mp hu).1
    have partialSum : ∑ i, sign (g u i) = -1 := by
      have h := sum_erase_add univ (fun p => sign (f u p)) (mem_univ o)
      rw [sum_subtype (p := fun p => p ≠ o) _ (by simp), bal, ho, show sign 0 = 1 by rfl] at h
      rw [show (∑ i, sign (g u i)) = ∑ p : {p : P // p ≠ o}, sign (f u p.val) from
        e.sum_comp (fun p => sign (f u p.val))]
      linarith
    have sumwt : (∑ i, sign (g u i)) = (N : ℤ) - 2 * (b u).card := by
      have formula (a : 𝔽) : sign a = 1 - 2 * (if a ≠ 0 then (1 : ℤ) else 0) := by
        rcases bits a with rfl | rfl <;> norm_num [sign]
      simp_rw [formula]
      rw [sum_sub_distrib, ← mul_sum, sum_boole]
      simp [b, supp]
    omega
  · intro i _ j _ hij
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    have pair := orth _ _ hne
    have ci := col _ (e i).property
    have cj := col _ (e j).property
    have formula (a c : 𝔽) :
        4 * (if a ≠ 0 ∧ c ≠ 0 then (1 : ℤ) else 0) = 1 - sign a - sign c + sign a * sign c := by
      rcases bits a with rfl | rfl <;> rcases bits c with rfl | rfl <;> norm_num [sign]
    have hcount : 4 * ((univ.filter (fun w => g w i ≠ 0 ∧ g w j ≠ 0)).card : ℤ) =
        (Fintype.card W : ℤ) := by
      rw [natCast_card_filter, mul_sum]
      simp_rw [formula]
      simp only [g, sum_add_distrib, sum_sub_distrib, pair, ci, cj, sub_zero, add_zero,
        sum_const, card_univ, nsmul_eq_mul, mul_one]
    have nomem : z ∉ univ.filter (fun w => g w i ≠ 0 ∧ g w j ≠ 0) := by simp [g, hz]
    dsimp only [B]
    rw [filter_image, card_image_of_injective _ binj]
    simp only [b, supp, mem_filter, mem_univ, true_and]
    rw [filter_erase, erase_eq_of_notMem nomem]
    omega
  · intro x
    constructor
    · rintro ⟨w, h, rfl⟩
      exact ⟨b w, mem_image_of_mem _ (mem_erase.mpr ⟨h, mem_univ _⟩), support_inverse _⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨w, hw', rfl⟩ := mem_image.mp hs
      exact ⟨w, (mem_erase.mp hw').1, (support_inverse (g w)).symm⟩

-- Adjoin a zero coordinate to the old alphabet of columns before doubling it.
private def atOld (x : Fin n → 𝔽) : Option (Fin n) → 𝔽
  | none => 0
  | some i => x i

private def Separates (U : Code n) : Prop :=
  ∀ i j, i ≠ j → ∃ x : U, atOld x.val i ≠ atOld x.val j

private theorem old_properties {U : Code n} (h : IsSimplexCode d U) :
    finrank 𝔽 U = d ∧ Separates U := by
  obtain ⟨_, M, li, span, hn, hi⟩ := h
  have mem (i) : M i ∈ U := span.symm ▸ Submodule.subset_span (Set.mem_range_self i)
  refine ⟨by rw [span, finrank_span_eq_card li, Fintype.card_fin], ?_⟩
  intro i j ne
  by_contra! he
  have eq (a) := he (⟨M a, mem a⟩ : U)
  cases i <;> cases j
  · exact ne rfl
  · rename_i j
    exact hn j (funext fun a => (eq a).symm)
  · rename_i i
    exact hn i (funext eq)
  · exact ne (congrArg some (hi (funext eq)))

private def coord (U : Code n) (p : Point n) : U × 𝔽 →ₗ[𝔽] 𝔽 where
  toFun a := atOld a.1.val p.1 + a.2 * p.2
  map_add' a b := by
    rcases p with ⟨_ | i, t⟩ <;> simp [atOld, add_mul]
    ring
  map_smul' c a := by
    rcases p with ⟨_ | i, t⟩ <;> simp [atOld, mul_add, mul_assoc]

private theorem coord_inj {U : Code n} (h : Separates U) : Function.Injective (coord U) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  have st := DFunLike.congr_fun he (0, 1)
  have ij : i = j := by
    by_contra hne
    obtain ⟨a, ha⟩ := h i j hne
    exact ha (by simpa [coord] using DFunLike.congr_fun he (a, 0))
  subst j
  have h0 : atOld (0 : Fin n → 𝔽) i = 0 := by cases i <;> rfl
  simpa [coord, h0] using st

private theorem coord_origin (U : Code n) : coord U (origin n) = 0 := by
  apply LinearMap.ext
  intro a
  simp [coord, origin, atOld]

private def encode (e : Labels n N) (U : Code n) : U × 𝔽 →ₗ[𝔽] (Fin N → 𝔽) :=
  LinearMap.pi (fun i => coord U (e i).val)

private def duplicate (e : Labels n N) (U : Code n) : U →ₗ[𝔽] (Fin N → 𝔽) :=
  (encode e U).comp (LinearMap.inl 𝔽 U 𝔽)

private theorem recover {e : Labels n N} {U V : Code n} {a : U × 𝔽} {b : V × 𝔽}
    (he : encode e U a = encode e V b) : a.1.val = b.1.val ∧ a.2 = b.2 := by
  have eq (p : Point n) (hp : p ≠ origin n) : coord U p a = coord V p b := by
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
    have h : coord U (e i).val a = coord V (e i).val b := congrFun he i
    rwa [hi] at h
  constructor
  · funext i
    simpa [coord, atOld] using eq (some i, 0) (by simp [origin])
  · simpa [coord, atOld] using eq (none, 1) (by simp [origin])

private theorem encode_inj (e : Labels n N) (U : Code n) : Function.Injective (encode e U) := by
  intro a b he
  exact Prod.ext (Subtype.ext (recover he).1) (recover he).2

private theorem duplicate_dim (e : Labels n N) (U : Code n) :
    finrank 𝔽 (LinearMap.range (duplicate e U)) = finrank 𝔽 U := by
  apply LinearMap.finrank_range_of_inj
  intro a b h
  exact congrArg Prod.fst (encode_inj e U (show encode e U (a, 0) = encode e U (b, 0) from h))

private theorem hyperplane (e : Labels n N) (U : Code n) :
    IsHyperplaneOf (LinearMap.range (duplicate e U)) (LinearMap.range (encode e U)) := by
  constructor
  · rintro _ ⟨a, rfl⟩
    exact ⟨(a, 0), rfl⟩
  · rw [duplicate_dim, LinearMap.finrank_range_of_inj (encode_inj e U), finrank_prod, finrank_self]

private theorem simplex (e : Labels n N) {U : Code n} (hd : finrank 𝔽 U = d)
    (hs : Separates U) (hN : N = 2 ^ (d + 1) - 1) :
    IsSimplexCode (d + 1) (LinearMap.range (encode e U)) := by
  let b := finBasisOfFinrankEq 𝔽 (U × 𝔽) (n := d + 1) (by simp [hd])
  refine ⟨hN, (encode e U) ∘ b,
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot_of_injective (encode_inj e U)), ?_, ?_, ?_⟩
  · rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top]
  · intro j hj
    apply (e j).property
    apply coord_inj hs
    rw [coord_origin]
    exact b.ext fun i => congrFun hj i
  · intro i j he
    apply e.injective
    apply Subtype.ext
    apply coord_inj hs
    exact b.ext fun a => congrFun he a

private theorem away (e : Labels n N) (U V : Code n) (a : U) :
    encode e U (a, 1) ∉ LinearMap.range (duplicate e V) := by
  rintro ⟨b, hb⟩
  exact zero_ne_one (recover (show encode e V (b, 0) = encode e U (a, 1) from hb)).2

private theorem cross (e : Labels n N) {U V : Code n} (h : U ⊓ V = ⊥) :
    LinearMap.range (encode e U) ⊓ LinearMap.range (duplicate e V) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have he := (recover (show encode e U a = encode e V (b, 0) from ha.trans hb.symm)).1
  have hmem : b.val ∈ U ⊓ V := ⟨he ▸ a.1.property, b.property⟩
  rw [h, Submodule.mem_bot] at hmem
  rw [← hb, show b = 0 from Subtype.ext hmem, map_zero]
  exact Submodule.zero_mem _

private def table (U V : Code n) (w : U ⊕ V) (p : Point n) : 𝔽 :=
  match w with
  | .inl a => coord U p (a, 1)
  | .inr b => coord V p (b, 0)

private theorem table_inj (e : Labels n N) (U V : Code n) :
    Function.Injective (fun w i => table U V w (e i).val) := by
  rintro (a | a) (b | b) he
  · have h : encode e U (a, 1) = encode e U (b, 1) := he
    exact congrArg Sum.inl (congrArg Prod.fst (encode_inj e U h))
  · exact (away e U V a ⟨b, he.symm⟩).elim
  · exact (away e U V b ⟨a, he⟩).elim
  · have h : encode e V (a, 0) = encode e V (b, 0) := he
    exact congrArg Sum.inr (congrArg Prod.fst (encode_inj e V h))

private theorem cancel {U : Code n} (hs : Separates U) (s : 𝔽) (p q : Point n)
    (hne : p.1 ≠ q.1) :
    ∑ a : U, sign (coord U p (a, s)) * sign (coord U q (a, s)) = 0 := by
  obtain ⟨b, hb⟩ := hs p.1 q.1 hne
  let f := fun a : U => sign (coord U p (a, s)) * sign (coord U q (a, s))
  have shift (a : U) (r : Point n) : coord U r (a + b, s) = coord U r (a, s) + atOld b.val r.1 := by
    have eq : (a + b, s) = (a, s) + (b, (0 : 𝔽)) := by simp
    rw [eq, map_add]
    simp [coord]
  have flip : ∀ x y c d : 𝔽, c ≠ d → sign (x+c) * sign (y+d) = -(sign x * sign y) := by decide
  have neg (a : U) : f (a + b) = -f a := by
    dsimp only [f]
    rw [shift, shift]
    exact flip _ _ _ _ hb
  have eq : ∑ a : U, f (a + b) = ∑ a : U, f a := Equiv.sum_comp (Equiv.addRight b) f
  simp_rw [neg, sum_neg_distrib] at eq
  change ∑ a : U, f a = 0
  omega

private theorem orthogonal {U V : Code n} (hu : Separates U) (hv : Separates V)
    (hc : Fintype.card U = Fintype.card V) (p q : Point n) (hne : p ≠ q) :
    ∑ w, sign (table U V w p) * sign (table U V w q) = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [table]
  by_cases he : p.1 = q.1
  · have ht : p.2 ≠ q.2 := fun h => hne (Prod.ext he h)
    have neg : ∀ a s t : 𝔽, s ≠ t → sign (a + s) * sign (a + t) = -1 := by decide
    simp [coord, he, neg _ _ _ ht, unit_sign, hc]
  · rw [cancel hu _ p q he, cancel hv _ p q he, add_zero]

private theorem membership (e : Labels n N) (U V : Code n) (x : Fin N → 𝔽) :
    x ∈ ((LinearMap.range (encode e U) : Set (Fin N → 𝔽)) \ LinearMap.range (duplicate e U)) ∪
      ((LinearMap.range (duplicate e V) : Set (Fin N → 𝔽)) \ {0}) ↔
    ∃ w : U ⊕ V, w ≠ .inr 0 ∧ (fun i => table U V w (e i).val) = x := by
  constructor
  · rintro (⟨⟨⟨a, t⟩, rfl⟩, hn⟩ | ⟨⟨b, rfl⟩, hn⟩)
    · rcases bits t with rfl | rfl
      · exact (hn ⟨a, rfl⟩).elim
      · exact ⟨.inl a, by simp, rfl⟩
    · refine ⟨.inr b, ?_, rfl⟩
      intro h
      exact hn (by rw [Sum.inr.inj h, map_zero]; rfl)
  · rintro ⟨a | b, hn, rfl⟩
    · exact Or.inl ⟨⟨(a, 1), rfl⟩, away e U U a⟩
    · refine Or.inr ⟨⟨b, rfl⟩, ?_⟩
      intro hz
      apply hn
      apply table_inj e U V
      change duplicate e V b = duplicate e V 0
      rw [map_zero]
      exact hz

end Replacement

open Replacement

theorem solution (k : ℕ) (hk : 4 ≤ k) :
    ∃ (S S' H X : Submodule (ZMod 2) (Fin (2 ^ k - 1) → ZMod 2))
      (B : Finset (Finset (Fin (2 ^ k - 1)))),
      IsSimplexCode k S ∧ IsSimplexCode k S' ∧ S ≠ S' ∧
      IsHyperplaneOf H S ∧ IsHyperplaneOf X S' ∧ S ⊓ X = ⊥ ∧
      Disjoint ((S : Set (Fin (2 ^ k - 1) → ZMod 2)) \ H) ((X : Set (Fin (2 ^ k - 1) → ZMod 2)) \ {0}) ∧
      IsSymmetricDesign Finset.univ B (2 ^ k - 1) (2 ^ (k - 1)) (2 ^ (k - 2)) ∧
      ∀ x, x ∈ ((S : Set (Fin (2 ^ k - 1) → ZMod 2)) \ H) ∪ ((X : Set (Fin (2 ^ k - 1) → ZMod 2)) \ {0}) ↔
        ∃ b ∈ B, indVec b = x := by
  obtain _ | d := k
  · omega
  obtain ⟨U, V, hu, hv, huv⟩ := prop1 d (by omega)
  obtain ⟨du, su⟩ := old_properties hu
  obtain ⟨dv, sv⟩ := old_properties hv
  let n := 2 ^ d - 1
  let N := 2 ^ (d + 1) - 1
  let m := 2 ^ (d - 1)
  have hm : 1 < m := one_lt_pow₀ (by decide) (by omega)
  have hd : 2 ^ d = 2 * m := by
    dsimp [m]
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hN : N + 1 = 4 * m := by dsimp [N]; rw [pow_succ, hd]; omega
  have hp : Fintype.card (Point n) = N + 1 := by
    simp only [Point, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ZMod.card, n]
    omega
  let e : Labels n N := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype_compl (fun p => p = origin n),
      Fintype.card_subtype_eq, hp, Nat.add_sub_cancel])
  have cu : Fintype.card U = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), du, ZMod.card]
  have cv : Fintype.card V = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dv, ZMod.card]
  have hw : Fintype.card (U ⊕ V) = N + 1 := by rw [Fintype.card_sum, cu, cv]; omega
  obtain ⟨B, hB, hb⟩ := design (origin n) e (.inr 0) (table U V)
    (by rintro (a | b) <;> simp [table, coord, origin, atOld])
    (by intro p; change coord V p 0 = 0; exact map_zero _)
    (table_inj e U V) hp hw m hm hN (orthogonal su sv (cu.trans cv.symm))
  have meet := cross e huv
  have hx := hyperplane e V
  refine ⟨_, _, _, _, B, simplex e du su rfl, simplex e dv sv rfl, ?_, hyperplane e U,
    hx, meet, ?_, ?_, fun x => (membership e U V x).trans (hb x)⟩
  · intro he
    rw [he, inf_eq_right.mpr hx.1] at meet
    have hdim := duplicate_dim e V
    rw [meet, finrank_bot, dv] at hdim
    omega
  · refine Set.disjoint_left.mpr ?_
    intro x hs hx'
    have hmem : x ∈ LinearMap.range (encode e U) ⊓ LinearMap.range (duplicate e V) := ⟨hs.1, hx'.1⟩
    rw [meet, Submodule.mem_bot] at hmem
    exact hx'.2 hmem
  · simpa only [Nat.add_sub_cancel, hd, show d + 1 - 2 = d - 1 by omega] using hB

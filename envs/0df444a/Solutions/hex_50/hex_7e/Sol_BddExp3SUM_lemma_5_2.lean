-- Prove2me | solution 2 for BddExp3SUM.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:49:26.531041+00:00
-- url     : https://prove2.me/submissions/e33f9528-1726-4cba-bd59-5fabd236cf69

import Definitions.hex_43.hex_67.Def_BddExp3SUM_Blocks
import Theorems.hex_1f.hex_93.Thm_BddExp3SUM_lemma_3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open BddExp3SUM Finset
open scoped BigOperators

set_option maxHeartbeats 1200000

theorem solution {M r n k q e p : ℕ} {S U : Fin 3 → Finset (Grp M r)}
    (h : Cert M r n S U k q e p) (u : Fin (k + q) → Grp M r)
    (parts₂ parts₃ : Finset (Finset (Grp M r)))
    (hb₂ : IsBlockCut (piHash h.p_dvd e u) (U 1) (σ M n) parts₂)
    (hb₃ : IsBlockCut (piHash h.p_dvd e u) (U 2) (σ M n) parts₃)
    (z : Finset (Grp M r) → Grp M r) (hz₂ : ∀ b ∈ parts₂, z b ∈ b) (hz₃ : ∀ b ∈ parts₃, z b ∈ b) :
    ((probes (piHash h.p_dvd e u) (U 0) parts₂ parts₃ z).card : ℝ) ≤
      n * classCount (U 1) (piHash h.p_dvd e u) + 2 * (n : ℝ) ^ 2 / σ M n +
        countKer U (piHash h.p_dvd e u) / (σ M n : ℝ) ^ 2 ∧
    (GoodEvent n U (piHash h.p_dvd e u) (KHash e u) →
      ((probes (piHash h.p_dvd e u) (U 0) parts₂ parts₃ z).card : ℝ) ≤
        Acoef M * (n : ℝ) ^ 2 / σ M n) := by
  classical
  have canonicalFilter {X : Type} (xs : Finset X) (P : X → Prop) (d : DecidablePred P) :
      @Finset.filter X P d xs = @Finset.filter X P (fun x => Classical.propDecidable (P x)) xs :=
    @Finset.filter_congr_decidable X xs P d (fun x => Classical.propDecidable (P x))
  let φ := piHash h.p_dvd e u
  let T := PiTarget M r e k q p
  let labels := (U 1).image φ
  let space : ℝ := σ M n
  have hσ : (1 : ℝ) ≤ space := by
    have hbase : (1 : ℝ) ≤ R M n := by exact_mod_cast (show 1 ≤ R M n by
      have hcl := h.two_le
      have hrg := h.R_ge
      omega)
    have he : 0 ≤ α := by norm_num [α, γ]
    have hfloor : 1 ≤ σ M n := Nat.le_floor (by simpa using Real.one_le_rpow hbase he)
    change (1 : ℝ) ≤ (σ M n : ℝ)
    exact_mod_cast hfloor
  have hσ0 : 0 < space := lt_of_lt_of_le zero_lt_one hσ
  have hsize (i : Fin 3) : (U i).card ≤ n := by
    obtain ⟨x, _, hx⟩ := h.isProfile i
    rw [hx]
    exact card_le_card (filter_subset _ _) |>.trans (h.card_le i)
  have countBy {X Y Z V : Type} [AddCommGroup V]
      (xs : Finset X) (ys : Finset Y) (zs : Finset Z)
      (f : X → V) (g : Y → V) (j : Z → V) (classes : Finset V)
      (hclass : ∀ y ∈ ys, g y ∈ classes) :
      ((xs ×ˢ ys ×ˢ zs).filter fun a => f a.1 + g a.2.1 + j a.2.2 = 0).card =
        ∑ x ∈ xs, ∑ t ∈ classes,
          (ys.filter fun y => g y = t).card * (zs.filter fun a => j a = -f x - t).card := by
    let all := (xs ×ˢ ys ×ˢ zs).filter fun a => f a.1 + g a.2.1 + j a.2.2 = 0
    have hfst (a : X × Y × Z) (ha : a ∈ all) : a.1 ∈ xs := (mem_product.mp (mem_filter.mp ha).1).1
    change all.card = _
    rw [card_eq_sum_card_fiberwise hfst]
    apply sum_congr rfl
    intro x hx
    let row := (ys ×ˢ zs).filter fun v => f x + g v.1 + j v.2 = 0
    have hrow : all.filter (fun a => a.1 = x) = ({x} : Finset X) ×ˢ row := by
      ext ⟨xa, ya, za⟩
      simp only [all, row, mem_filter, mem_product, mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hy, hz⟩, hp⟩, ha⟩
        subst xa
        exact ⟨rfl, ⟨hy,hz⟩, hp⟩
      · rintro ⟨ha, ⟨hy,hz⟩, hp⟩
        subst xa
        exact ⟨⟨⟨hx,hy,hz⟩,hp⟩,rfl⟩
    rw [hrow, card_product, card_singleton, one_mul]
    have hlabels (v : Y × Z) (hv : v ∈ row) : g v.1 ∈ classes :=
      hclass v.1 (mem_product.mp (mem_filter.mp hv).1).1
    rw [card_eq_sum_card_fiberwise hlabels]
    apply sum_congr rfl
    intro t _
    have hc :
        (row.filter fun v => g v.1 = t) =
          (ys.filter fun y => g y = t) ×ˢ (zs.filter fun a => j a = -f x - t) := by
      ext ⟨y, a⟩
      simp only [row, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hy, ha⟩, hh⟩, rfl⟩
        refine ⟨⟨hy, rfl⟩, ha, ?_⟩
        calc
          j a = -(f x + g y) + ((f x + g y) + j a) := by abel
          _ = -f x - g y := by rw [hh, add_zero]; abel
      · rintro ⟨⟨hy, rfl⟩, ha, hh⟩
        refine ⟨⟨⟨hy, ha⟩, ?_⟩, rfl⟩
        rw [hh]
        abel
    rw [hc, card_product]
  let a (i : Fin 3) (y : T) := ((U i).filter fun x => φ x = y).card
  let b (parts : Finset (Finset (Grp M r))) (y : T) := (parts.filter fun s => φ (z s) = y).card
  have hceiling (i : Fin 3) (parts : Finset (Finset (Grp M r)))
      (cut : IsBlockCut φ (U i) (σ M n) parts) (rep : ∀ s ∈ parts, z s ∈ s) (y : T) :
      b parts y = ⌈(a i y : ℝ) / space⌉₊ := by
    change (parts.filter fun s => φ (z s) = y).card =
      ⌈(((U i).filter fun x => φ x = y).card : ℝ) / (σ M n : ℝ)⌉₊
    have hc := cut.count y
    simp only [canonicalFilter] at hc ⊢
    rw [← hc]
    apply congrArg Finset.card
    ext block
    simp only [mem_filter]
    constructor
    · intro ⟨hb, hz⟩
      exact ⟨hb, fun x hx => (cut.same_label block hb x hx (z block) (rep block hb)).trans hz⟩
    · intro ⟨hb, hall⟩
      exact ⟨hb, hall _ (rep block hb)⟩
  have hcountBlock :
      ((probes φ (U 0) parts₂ parts₃ z).card : ℝ) =
        ∑ x ∈ U 0, ∑ y ∈ labels, (b parts₂ y : ℝ) * b parts₃ (-φ x - y) := by
    have hlabel (s : Finset (Grp M r)) (hs : s ∈ parts₂) : φ (z s) ∈ labels :=
      mem_image_of_mem _ (hb₂.subset s hs (hz₂ s hs))
    have hh := countBy (U 0) parts₂ parts₃ φ (fun s => φ (z s))
      (fun s => φ (z s)) labels hlabel
    have hc := congrArg (fun a : ℕ => (a : ℝ)) hh
    push_cast at hc
    simpa only [probes, b, canonicalFilter] using hc
  have hcountActual :
      (countKer U φ : ℝ) =
        ∑ x ∈ U 0, ∑ y ∈ labels, (a 1 y : ℝ) * a 2 (-φ x - y) := by
    have hh := countBy (U 0) (U 1) (U 2) φ φ φ labels (fun _ hy => mem_image_of_mem _ hy)
    have hc := congrArg (fun a : ℕ => (a : ℝ)) hh
    push_cast at hc
    simpa only [countKer, map_add, a, canonicalFilter] using hc
  have hmass₂ : (∑ y ∈ labels, (a 1 y : ℝ)) ≤ n := by
    have he := (card_eq_sum_card_fiberwise (s := U 1) (t := labels)
      (f := fun x => φ x) (fun _ hx => mem_image_of_mem _ hx)).symm
    have he' : (∑ y ∈ labels, (a 1 y : ℝ)) = (U 1).card := by exact_mod_cast he
    rw [he']
    exact_mod_cast hsize 1
  have hmass₃ (x : Grp M r) : (∑ y ∈ labels, (a 2 (-φ x - y) : ℝ)) ≤ n := by
    let f : T → T := fun y => -φ x - y
    have hf : Function.Injective f := by
      intro y y' he
      change -φ x - y = -φ x - y' at he
      simpa [sub_eq_add_neg] using he
    have he : (∑ y ∈ labels, a 2 (f y)) ≤ (U 2).card := by
      rw [← sum_image (fun _ _ _ _ h => hf h)]
      rw [sum_card_fiberwise_eq_card_filter]
      apply card_le_card
      exact filter_subset _ _
    exact_mod_cast he.trans (hsize 2)
  have hbnd (i : Fin 3) (parts : Finset (Finset (Grp M r)))
      (cut : IsBlockCut φ (U i) (σ M n) parts) (rep : ∀ s ∈ parts, z s ∈ s) (y : T) :
      (b parts y : ℝ) ≤ (a i y : ℝ) / space + 1 := by
    rw [hceiling i parts cut rep]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hprod (x : Grp M r) (y : T) :
      (b parts₂ y : ℝ) * b parts₃ (-φ x - y) ≤
      (a 1 y : ℝ) * a 2 (-φ x - y) / space ^ 2 +
        ((a 1 y : ℝ) / space + ((a 2 (-φ x - y) : ℝ) / space + 1)) := by
    calc
      _ ≤ ((a 1 y : ℝ) / space + 1) * ((a 2 (-φ x - y) : ℝ) / space + 1) :=
        mul_le_mul (hbnd 1 parts₂ hb₂ hz₂ y) (hbnd 2 parts₃ hb₃ hz₃ _) (by positivity) (by positivity)
      _ = _ := by field_simp <;> ring
  have hrow (x : Grp M r) :
      (∑ y ∈ labels, (b parts₂ y : ℝ) * b parts₃ (-φ x - y)) ≤
        (∑ y ∈ labels, (a 1 y : ℝ) * a 2 (-φ x - y)) / space ^ 2 +
          (2 * (n : ℝ) / space + labels.card) := by
    have hs := sum_le_sum (fun y (_ : y ∈ labels) => hprod x y)
    simp_rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one] at hs
    have h₂ := div_le_div_of_nonneg_right hmass₂ hσ0.le
    have h₃ := div_le_div_of_nonneg_right (hmass₃ x) hσ0.le
    rw [two_mul, add_div]
    linarith only [hs, h₂, h₃]
  have hraw : ((probes φ (U 0) parts₂ parts₃ z).card : ℝ) ≤
      n * classCount (U 1) φ + 2 * (n : ℝ) ^ 2 / space + countKer U φ / space ^ 2 := by
    rw [hcountBlock, hcountActual]
    have hs := sum_le_sum (fun x (_ : x ∈ U 0) => hrow x)
    rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul] at hs
    have h0 : ((U 0).card : ℝ) ≤ n := by exact_mod_cast hsize 0
    have hc : (0 : ℝ) ≤ 2 * (n : ℝ) / space + labels.card := by positivity
    have hm := mul_le_mul_of_nonneg_right h0 hc
    have hc' : classCount (U 1) φ = labels.card := by
      unfold classCount labels
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_image]
    rw [hc']
    linarith only [hs, hm, show (n : ℝ) * (2 * (n : ℝ) / space + labels.card) =
      n * labels.card + 2 * (n : ℝ) ^ 2 / space by ring]
  refine ⟨hraw, ?_⟩
  intro hg
  have hzero : (countZero U : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hlim :
        ((U 0 ×ˢ U 1 ×ˢ U 2).filter fun a => a.1 + a.2.1 + a.2.2 = 0).card ≤ (U 0 ×ˢ U 1).card := by
      apply card_le_card_of_injOn (fun a => (a.1, a.2.1))
      · intro a ha
        obtain ⟨ha₁, hab⟩ := mem_product.mp (mem_filter.mp ha).1
        have ha₂ := (mem_product.mp hab).1
        exact mem_product.mpr ⟨ha₁, ha₂⟩
      · intro a ha b hb he
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        have ha' := (mem_filter.mp ha).2
        have hb' := (mem_filter.mp hb).2
        change a.1 = b.1 at h₁
        change a.2.1 = b.2.1 at h₂
        rw [← h₁, ← h₂] at hb'
        exact Prod.ext h₁ (Prod.ext h₂ (add_left_cancel (ha'.trans hb'.symm)))
    unfold countZero
    rw [card_product] at hlim
    have hh := hlim.trans (Nat.mul_le_mul (hsize 0) (hsize 1))
    exact_mod_cast (by simpa [pow_two] using hh :
      ((U 0 ×ˢ U 1 ×ˢ U 2).filter fun a => a.1 + a.2.1 + a.2.2 = 0).card ≤ n ^ 2)
  have hclasses := (BddExp3SUM.lemma_3 h u 1).1.le
  change (classCount (U 1) φ : ℝ) ≤ (M : ℝ) ^ 2 * n / space at hclasses
  have hker : (countKer U φ : ℝ) / space ^ 2 ≤
      (1 + 24 * Lcard M) * (n : ℝ) ^ 2 / space := by
    have hg' : (countKer U φ : ℝ) - countZero U ≤
        24 * Lcard M * space * (n : ℝ) ^ 2 := hg.2
    have hm := mul_le_mul_of_nonneg_right hσ (by positivity : 0 ≤ (n : ℝ)^2)
    apply (div_le_iff₀ (pow_pos hσ0 2)).mpr
    calc
      (countKer U φ : ℝ) ≤ (n : ℝ) ^ 2 + 24 * Lcard M * space * (n : ℝ) ^ 2 := by linarith only [hg', hzero]
      _ ≤ space * (n : ℝ)^2 + 24 * Lcard M * space * (n : ℝ)^2 := by linarith only [hm]
      _ = _ := by field_simp <;> ring
  calc
    _ ≤ n * classCount (U 1) φ + 2 * (n : ℝ) ^ 2 / space + countKer U φ / space ^ 2 := hraw
    _ ≤ (n : ℝ) * ((M : ℝ) ^ 2 * n / space) + 2 * (n : ℝ) ^ 2 / space +
        (1 + 24 * Lcard M) * (n : ℝ) ^ 2 / space := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hclasses
        (show 0 ≤ (n : ℝ) by positivity)) le_rfl) hker
    _ = _ := by change _ = (Acoef M : ℝ) * (n : ℝ)^2 / space
                push_cast [Acoef]
                ring




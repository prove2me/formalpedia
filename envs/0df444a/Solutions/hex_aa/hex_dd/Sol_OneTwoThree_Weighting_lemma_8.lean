-- Prove2me | solution 1 for OneTwoThree.Weighting.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:31:03.104382+00:00
-- url     : https://prove2.me/submissions/a14a6192-b77c-4e02-b654-bdae574222b6

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_7b.hex_1b.Thm_OneTwoThree_Weighting_lemma_3
import Theorems.hex_18.hex_cd.Thm_OneTwoThree_Weighting_lemma_5

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortLem8

private lemma sum_mod_two_eq_card_filter_odd {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ x ∈ s, g x) % 2 = (s.filter fun x => Odd (g x)).card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
  refine congrArg (· % 2) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hodd : Odd (g x)
  · simp [hodd, Nat.odd_iff.mp hodd]
  · simp [hodd, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)]

private lemma one_le_degree_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x y : V} (hxy : x ≠ y) (v : V) :
    1 ≤ G.degree v := by
  have ⟨u, huv⟩ : ∃ u : V, u ≠ v := if hvx : v = x then ⟨y, hvx ▸ hxy.symm⟩ else ⟨x, Ne.symm hvx⟩
  obtain ⟨p⟩ := hG v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩

private lemma card_filter_ge_fin {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun i : Fin k => m ≤ i.val).card = k - m := by
  have hbij : (Finset.univ.filter fun i : Fin k => m ≤ i.val) =
      (Finset.univ : Finset (Fin (k - m))).image (fun j : Fin (k - m) => ⟨m + j.val, by omega⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi => ⟨⟨i.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨j, hj⟩ => by subst hj; dsimp; omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)), Finset.card_fin]

private lemma monotone_eq_arith_of_surj {k s₀ : ℕ} {a : Fin k → ℕ} (hmono : Monotone a)
    (hsurj : ∀ y : Fin k, ∃ i : Fin k, a i = s₀ + 2 * y.val) :
    ∀ i : Fin k, a i = s₀ + 2 * i.val := by
  classical
  let g : Fin k → ℕ := fun y => s₀ + 2 * y.val
  have hsub : Finset.univ.image g ⊆ Finset.univ.image a := fun z hz => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi⟩ := hsurj y; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hcard_g : (Finset.univ.image g).card = k := by
    rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by dsimp only [g] at h; omega)),
      Finset.card_fin]
  have hcard_le := Finset.card_le_card hsub
  have hcard_a_le : (Finset.univ.image a).card ≤ k := Finset.card_image_le.trans (by simp)
  have himg_eq : Finset.univ.image g = Finset.univ.image a :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have ha_strict : StrictMono a := hmono.strictMono_of_injective fun x y hxy =>
    Finset.card_image_iff.mp (by simpa using (by omega : (Finset.univ.image a).card = k))
      (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hmem : ∀ i : Fin k, ∃ y : Fin k, a i = s₀ + 2 * y.val := fun i => by
    have hi : a i ∈ Finset.univ.image g := himg_eq ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hi; exact ⟨y, hy.symm⟩
  have hstep : ∀ d : ℕ, ∀ i : Fin k, ∀ h : i.val + d < k, a i + 2 * d ≤ a ⟨i.val + d, h⟩ := by
    intro d; induction d with
    | zero => intro i h; simp
    | succ d ih =>
      intro i h; have h1 := ih i (by omega)
      have hlt := ha_strict (Fin.lt_def.mpr (show i.val + d < i.val + (d + 1) by omega) :
        (⟨i.val + d, by omega⟩ : Fin k) < ⟨i.val + (d + 1), h⟩)
      obtain ⟨y₁, hy₁⟩ := hmem ⟨i.val + d, by omega⟩
      obtain ⟨y₂, hy₂⟩ := hmem ⟨i.val + (d + 1), h⟩; omega
  intro i
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨y₀, hy₀⟩ := hmem ⟨0, hk0⟩; obtain ⟨yk, hyk⟩ := hmem ⟨k - 1, by omega⟩
  have hlo : a ⟨0, hk0⟩ + 2 * i.val ≤ a i := by
    convert hstep i.val ⟨0, hk0⟩ (by dsimp; omega) using 2; exact Fin.ext (by simp)
  have hhi : a i + 2 * (k - 1 - i.val) ≤ a ⟨k - 1, by omega⟩ := by
    convert hstep (k - 1 - i.val) i (by omega) using 2; exact Fin.ext (by dsimp; omega)
  have := yk.isLt; omega

private lemma exists_shift_subset_avoiding {k : ℕ} (hk : 2 ≤ k) (s₀ : ℕ) (a : Fin k → ℕ) :
    ∃ T : Finset (Fin k), ∀ i : Fin k, a i + (if i ∈ T then 2 else 0) ≠ s₀ + 2 * T.card := by
  classical
  suffices hmono_case : ∀ b : Fin k → ℕ, Monotone b →
      ∃ T : Finset (Fin k), ∀ i : Fin k, b i + (if i ∈ T then 2 else 0) ≠ s₀ + 2 * T.card by
    let e : Equiv.Perm (Fin k) := Tuple.sort a
    obtain ⟨T', hT'⟩ := hmono_case (a ∘ e) (Tuple.monotone_sort a)
    refine ⟨T'.map e.toEmbedding, fun i => ?_⟩
    have hi : i ∈ T'.map e.toEmbedding ↔ e.symm i ∈ T' := by simp
    have hspec := hT' (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Finset.card_map] at hspec ⊢
    simpa only [hi] using hspec
  intro b hmono
  by_cases hfree : ∀ i : Fin k, b i ≠ s₀
  · exact ⟨∅, fun i => by simpa using hfree i⟩
  push Not at hfree; obtain ⟨i₀, hi₀⟩ := hfree
  have hx_ex : ∃ x : ℕ, 1 ≤ x ∧ x ≤ k ∧ ∀ i : Fin k, b i ≠ s₀ + 2 * x := by
    by_contra hall; push Not at hall
    have hsub : (Finset.range (k + 1)).image (fun y => s₀ + 2 * y) ⊆ Finset.univ.image b := by
      intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; rw [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, by simpa [hy0] using hi₀⟩
      · obtain ⟨i, hi⟩ := hall y (by omega) (by omega)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    have h1 : ((Finset.range (k + 1)).image (fun y => s₀ + 2 * y)).card = k + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    have h2 : (Finset.univ.image b).card ≤ k := Finset.card_image_le.trans (by simp)
    have := Finset.card_le_card hsub; omega
  let x : ℕ := Nat.find hx_ex
  have ⟨hx_pos, hx_le, hx_avoid⟩ := Nat.find_spec hx_ex
  have hx_min : ∀ y : ℕ, y < x → ∃ i : Fin k, b i = s₀ + 2 * y := fun y hy => by
    by_cases hy0 : y = 0
    · exact ⟨i₀, by simpa [hy0] using hi₀⟩
    · have hnot := Nat.find_min hx_ex hy; push Not at hnot; exact hnot (by omega) (by omega)
  by_cases hxk : x = k
  · have hb_eq := monotone_eq_arith_of_surj hmono fun y : Fin k => hx_min y.val (by omega)
    let i₁ : Fin k := ⟨1, by omega⟩
    refine ⟨{i₁}, fun i => ?_⟩
    rw [Finset.card_singleton, hb_eq i]
    by_cases hi1 : i = i₁
    · subst hi1; simp [i₁]
    · have hne : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      simp only [Finset.mem_singleton, hi1, ↓reduceIte, add_zero]; omega
  · have hx_lt : x < k := lt_of_le_of_ne hx_le hxk
    let I : Finset (Fin k) := Finset.univ.filter fun i => b i < s₀ + 2 * x
    have hI_ne : I.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by omega⟩⟩
    let i' : Fin k := I.max' hI_ne
    have hi'_lt : b i' < s₀ + 2 * x := (Finset.mem_filter.mp (Finset.max'_mem I hI_ne)).2
    by_cases hcase : i'.val < k - x
    · let T : Finset (Fin k) := Finset.univ.filter fun i => k - x ≤ i.val
      refine ⟨T, fun i => ?_⟩
      rw [show T.card = x by rw [card_filter_ge_fin (Nat.sub_le k x)]; omega]
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte]
        have hi_ge : k - x ≤ i.val := (Finset.mem_filter.mp hiT).2
        have hnot : i ∉ I :=
          fun hm => not_lt_of_ge (Finset.le_max' I i hm) (Fin.lt_def.mpr (by omega))
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := hx_avoid i; omega
      · simp only [hiT, ↓reduceIte, add_zero]; exact hx_avoid i
    · let T : Finset (Fin k) := Finset.univ.filter fun i => k - x - 1 ≤ i.val
      refine ⟨T, fun i => ?_⟩
      rw [show T.card = x + 1 by rw [card_filter_ge_fin (by omega)]; omega]
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte]; have := hx_avoid i; omega
      · simp only [hiT, ↓reduceIte, add_zero]
        have hi_lt : i.val < k - x - 1 := by
          have := mt (fun hle => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩) hiT; omega
        have := lt_of_le_of_lt (hmono (show i ≤ i' from Fin.le_def.mpr (by omega))) hi'_lt; omega

end OneTwoThreePortLem8

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (_hconn : (G.induce ({v₀}ᶜ : Set V)).Connected)
    (R B : Finset V) (hRB : IsGoodPartition G {v₀}ᶜ R B)
    (h2 : 2 ≤ #(G.neighborFinset v₀ ∩ R))
    (hpar : Even #(G.neighborFinset v₀ ∩ R) ∨ 1 ≤ #(G.neighborFinset v₀ ∩ B)) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  rcases hRB with ⟨hdisj, hunion, hRindep, hbip_conn, hBeven⟩
  have hv₀_notR : v₀ ∉ R := fun h => by
    have : v₀ ∈ R ∪ B := Finset.mem_union_left B h
    rw [hunion] at this; simp at this
  have hv₀_notB : v₀ ∉ B := fun h => by
    have : v₀ ∈ R ∪ B := Finset.mem_union_right R h
    rw [hunion] at this; simp at this
  have hmem_RB : ∀ {x : V}, x ≠ v₀ → x ∈ R ∨ x ∈ B := fun {x} hx => by
    have : x ∈ R ∪ B := by rw [hunion]; simp [hx]
    exact Finset.mem_union.mp this
  let W : Finset V := R ∪ B
  let H₂ : SimpleGraph ↥W := (G.between (R : Set V) (B : Set V)).induce (W : Set V)
  let B_W : Finset ↥W := univ.filter fun x => x.1 ∈ B
  let R' : Finset V := G.neighborFinset v₀ ∩ R
  let R'_W : Finset ↥W := univ.filter fun x => x.1 ∈ R'
  have hB_W_card : #B_W = #B := by
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, Finset.mem_union_right R hv⟩, by simp [B_W, hv], rfl⟩)
  have hR'_W_card : #R'_W = #R' := by
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, Finset.mem_union_left B (Finset.mem_inter.mp hv).2⟩, by simp [R'_W, hv], rfl⟩)
  have hH₂_bip : ∀ u v : ↥W, H₂.Adj u v → (u ∈ B_W ↔ v ∉ B_W) := by
    intro u v huv
    simp only [B_W, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
    · have huR' : u.1 ∈ R := Finset.mem_coe.mp huR
      have hvB' : v.1 ∈ B := Finset.mem_coe.mp hvB
      simp [Finset.disjoint_left.mp hdisj huR', hvB']
    · have huB' : u.1 ∈ B := Finset.mem_coe.mp huB
      have hvR' : v.1 ∈ R := Finset.mem_coe.mp hvR
      simp [huB', Finset.disjoint_left.mp hdisj hvR']
  have hdeg_H₂ : ∀ (v : V) (hvB : v ∈ B),
      H₂.degree ⟨v, Finset.mem_union_right R hvB⟩ = #(G.neighborFinset v ∩ R) := by
    intro v hvB
    rw [← H₂.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      rw [H₂.mem_neighborFinset] at hu
      rcases hu.2 with ⟨hvR, _⟩ | ⟨_, huR⟩
      · exact absurd (Finset.mem_coe.mp hvR) (Finset.disjoint_right.mp hdisj hvB)
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u.1).mpr hu.1, Finset.mem_coe.mp huR⟩
    · intro u hu
      rw [Finset.mem_inter, G.mem_neighborFinset] at hu
      refine ⟨⟨u, Finset.mem_union_left B hu.2⟩, ?_, rfl⟩
      rw [H₂.mem_neighborFinset]
      exact ⟨hu.1, Or.inr ⟨hvB, hu.2⟩⟩
  have hdeg_pos : ∀ (v : V) (hvB : v ∈ B), 1 ≤ #(G.neighborFinset v ∩ R) := by
    have h2' : 2 ≤ #R' := h2
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (by omega : 1 < #R')
    have hr₁W : r₁ ∈ W := Finset.mem_union_left B (Finset.mem_inter.mp hr₁).2
    have hr₂W : r₂ ∈ W := Finset.mem_union_left B (Finset.mem_inter.mp hr₂).2
    intro v hvB
    rw [← hdeg_H₂ v hvB]
    exact OneTwoThreePortLem8.one_le_degree_of_connected hbip_conn
      (fun h => hrne (congr_arg Subtype.val h) : (⟨r₁, hr₁W⟩ : ↥W) ≠ ⟨r₂, hr₂W⟩)
      ⟨v, Finset.mem_union_right R hvB⟩
  -- Step 1: Apply Lemma 3 to G[B] with h(v) = 2 * (|N_G(v) ∩ R| + 1_{v₀ ~ v})
  let GB : SimpleGraph ↥B := G.induce (B : Set V)
  let hB_fn : ↥B → ℕ := fun v => 2 * (#(G.neighborFinset v.1 ∩ R) + if G.Adj v₀ v.1 then 1 else 0)
  obtain ⟨ω₁, f, hω₁, hf_odd, hf_adj, hf_diff⟩ :=
    OneTwoThree.Weighting.lemma_3 GB hB_fn (fun v => even_two_mul _)
  have hf_nat : ∀ (v : V) (hvB : v ∈ B),
      let δ := if G.Adj v₀ v then 2 else 0
      f ⟨v, hvB⟩ = wdeg GB ω₁ ⟨v, hvB⟩ + 2 * #(G.neighborFinset v ∩ R) + δ - 1 ∨
      f ⟨v, hvB⟩ = wdeg GB ω₁ ⟨v, hvB⟩ + 2 * #(G.neighborFinset v ∩ R) + δ + 1 := by
    intro v hvB
    have hd := hdeg_pos v hvB; have hdiff := hf_diff ⟨v, hvB⟩; dsimp only [hB_fn] at hdiff
    by_cases hadj : G.Adj v₀ v <;> simp only [hadj, ↓reduceIte] at hdiff ⊢ <;>
      rcases eq_or_eq_neg_of_abs_eq hdiff with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  -- Step 2: Choose targets α on B and v₀-B edge weights val₀
  have htargets : ∃ (α val₀ : V → ℕ),
      (∀ v ∈ B, (α v : ℤ) = 2 * (#(G.neighborFinset v ∩ R) : ℤ) - 1 ∨
        (α v : ℤ) = 2 * (#(G.neighborFinset v ∩ R) : ℤ) ∨
        (α v : ℤ) = 2 * (#(G.neighborFinset v ∩ R) : ℤ) + 1) ∧
      (∀ (v : V) (hvB : v ∈ B),
        wdeg GB ω₁ ⟨v, hvB⟩ + α v + (if G.Adj v₀ v then val₀ v else 0) = f ⟨v, hvB⟩) ∧
      (∀ v ∈ G.neighborFinset v₀ ∩ B, val₀ v ∈ Finset.Icc 1 3) ∧
      Even (#R'_W + ∑ w ∈ B_W, α w.1) ∧
      Even (#R' + ∑ w ∈ G.neighborFinset v₀ ∩ B, val₀ w) := by
    let α₀ : V → ℕ := fun v =>
      if hvB : v ∈ B then
        f ⟨v, hvB⟩ - wdeg GB ω₁ ⟨v, hvB⟩ - (if G.Adj v₀ v then 2 else 0)
      else 0
    have hα₀_spec : ∀ (v : V) (hvB : v ∈ B),
        ((α₀ v : ℤ) = 2 * (#(G.neighborFinset v ∩ R) : ℤ) - 1 ∨
          (α₀ v : ℤ) = 2 * (#(G.neighborFinset v ∩ R) : ℤ) ∨
          (α₀ v : ℤ) = 2 * (#(G.neighborFinset v ∩ R) : ℤ) + 1) ∧
        Odd (α₀ v) ∧
        wdeg GB ω₁ ⟨v, hvB⟩ + α₀ v + (if G.Adj v₀ v then 2 else 0) = f ⟨v, hvB⟩ := by
      intro v hvB
      have hd := hdeg_pos v hvB; have hf := hf_nat v hvB
      have hαv : α₀ v = f ⟨v, hvB⟩ - wdeg GB ω₁ ⟨v, hvB⟩ - (if G.Adj v₀ v then 2 else 0) := by
        simp [α₀, hvB]
      by_cases hadj : G.Adj v₀ v <;> simp only [hadj, ↓reduceIte] at hf hαv ⊢ <;>
        rcases hf with h1 | h2
      · exact ⟨Or.inl (by omega), Nat.odd_iff.mpr (by omega), by omega⟩
      · exact ⟨Or.inr (Or.inr (by omega)), Nat.odd_iff.mpr (by omega), by omega⟩
      · exact ⟨Or.inl (by omega), Nat.odd_iff.mpr (by omega), by omega⟩
      · exact ⟨Or.inr (Or.inr (by omega)), Nat.odd_iff.mpr (by omega), by omega⟩
    by_cases hR'_ev : Even #R'
    · refine ⟨α₀, fun _ => 2, fun v hv => (hα₀_spec v hv).1, fun v hv => (hα₀_spec v hv).2.2,
        fun _ _ => by simp, ?_, ?_⟩
      · rw [Nat.even_iff, Nat.add_mod, OneTwoThreePortLem8.sum_mod_two_eq_card_filter_odd,
          hR'_W_card, Finset.filter_eq_self.mpr fun w hw => (hα₀_spec w.1 (Finset.mem_filter.mp hw).2).2.1,
          hB_W_card, Nat.even_iff.mp hR'_ev, Nat.even_iff.mp hBeven]
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact hR'_ev.add (even_two_mul _)
    · have hNB_pos : 0 < #(G.neighborFinset v₀ ∩ B) := by
        rcases hpar with hev | h1
        · exact absurd hev hR'_ev
        · omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hNB_pos
      have hu₀_adj : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (Finset.mem_inter.mp hu₀).1
      have hu₀B : u₀ ∈ B := (Finset.mem_inter.mp hu₀).2
      let c₀ : ℕ := f ⟨u₀, hu₀B⟩ - wdeg GB ω₁ ⟨u₀, hu₀B⟩ - 2 * #(G.neighborFinset u₀ ∩ R)
      have hc₀_or : (c₀ = 1 ∨ c₀ = 3) ∧
          wdeg GB ω₁ ⟨u₀, hu₀B⟩ + 2 * #(G.neighborFinset u₀ ∩ R) + c₀ = f ⟨u₀, hu₀B⟩ := by
        have hd := hdeg_pos u₀ hu₀B; have hf := hf_nat u₀ hu₀B
        simp only [hu₀_adj, ↓reduceIte] at hf
        rcases hf with h1 | h2
        · exact ⟨Or.inl (by omega), by omega⟩
        · exact ⟨Or.inr (by omega), by omega⟩
      let α : V → ℕ := fun v => if v = u₀ then 2 * #(G.neighborFinset u₀ ∩ R) else α₀ v
      let val₀ : V → ℕ := fun v => if v = u₀ then c₀ else 2
      refine ⟨α, val₀, fun v hv => ?_, fun v hv => ?_, fun v _ => ?_, ?_, ?_⟩
      · by_cases hv0 : v = u₀
        · subst hv0; exact Or.inr (Or.inl (by simp [α]))
        · simp only [α, hv0, ↓reduceIte]; exact (hα₀_spec v hv).1
      · by_cases hv0 : v = u₀
        · subst hv0; simp only [α, val₀, hu₀_adj, ↓reduceIte]; exact hc₀_or.2
        · simp only [α, val₀, hv0, ↓reduceIte]; exact (hα₀_spec v hv).2.2
      · rw [Finset.mem_Icc]
        by_cases hv0 : v = u₀
        · subst hv0; simp only [val₀, ↓reduceIte]; rcases hc₀_or.1 with h1 | h3 <;> omega
        · simp only [val₀, hv0, ↓reduceIte]; omega
      · rw [Nat.even_iff, Nat.add_mod, OneTwoThreePortLem8.sum_mod_two_eq_card_filter_odd, hR'_W_card]
        let u₀W : ↥W := ⟨u₀, Finset.mem_union_right R hu₀B⟩
        have hu₀W_mem : u₀W ∈ B_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀B⟩
        have hfilt : (B_W.filter fun w => Odd (α w.1)) = B_W.erase u₀W := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase, B_W, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hwB, hodd⟩ => ⟨fun heq => (Nat.not_even_iff_odd.mpr hodd)
            (by rw [heq]; simp [α, u₀W]), hwB⟩, fun ⟨hne, hwB⟩ => ⟨hwB, ?_⟩⟩
          have hne' : w.1 ≠ u₀ := fun h => hne (Subtype.ext h)
          simp only [α, hne', ↓reduceIte]; exact (hα₀_spec w.1 hwB).2.1
        rw [hfilt, Finset.card_erase_of_mem hu₀W_mem, hB_W_card]
        have hposB : 1 ≤ #B := Finset.card_pos.mpr ⟨u₀, hu₀B⟩
        have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hR'_ev)
        have := Nat.even_iff.mp hBeven; omega
      · rw [Nat.even_iff, Nat.add_mod, OneTwoThreePortLem8.sum_mod_two_eq_card_filter_odd]
        have hfilt : ((G.neighborFinset v₀ ∩ B).filter fun w => Odd (val₀ w)) = {u₀} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨_, hodd⟩ => by_contra fun hne => by
            simp only [val₀, hne, ↓reduceIte] at hodd; exact absurd hodd (by decide),
            fun h => h ▸ ⟨hu₀, by
              simp only [val₀, ↓reduceIte]
              rcases hc₀_or.1 with h1 | h3
              · exact h1 ▸ ⟨0, rfl⟩
              · exact h3 ▸ ⟨1, rfl⟩⟩⟩
        rw [hfilt, Finset.card_singleton]
        have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hR'_ev); omega
  obtain ⟨α, val₀, hα_mem, hsum_B, hval₀_bd, heven_H₂, heven_v₀⟩ := htargets
  -- Step 3: Apply Lemma 5 to H₂ with B_W and R'_W
  have hR'_W_sub : R'_W ⊆ B_Wᶜ := fun x hx => by
    rw [Finset.mem_compl]; simp only [R'_W, B_W, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).2
  obtain ⟨ω₂, hω₂, hω₂_R, hω₂_R', hω₂_B⟩ :=
    OneTwoThree.Weighting.lemma_5 H₂ hbip_conn B_W hH₂_bip (fun x => α x.1)
      (fun x hx => by
        have hxB : x.1 ∈ B := (Finset.mem_filter.mp hx).2
        have hdeg_eq : H₂.degree x = #(G.neighborFinset x.1 ∩ R) := by
          have : x = ⟨x.1, Finset.mem_union_right R hxB⟩ := rfl
          rw [this]; exact hdeg_H₂ x.1 hxB
        rw [hdeg_eq]; exact hα_mem x.1 hxB)
      R'_W hR'_W_sub heven_H₂
  -- Step 4: Parametric weighting ω S for S ⊆ R'
  let val : Finset V → V → ℕ := fun S w => if w ∈ R then (if w ∈ S then 3 else 1) else val₀ w
  let wPair : Finset V → V → V → ℕ := fun S u v =>
    if u = v₀ then val S v
    else if v = v₀ then val S u
    else if hu : u ∈ B then
      if hv : v ∈ B then ω₁ s(⟨u, hu⟩, ⟨v, hv⟩)
      else if hvR : v ∈ R then ω₂ s(⟨u, Finset.mem_union_right R hu⟩, ⟨v, Finset.mem_union_left B hvR⟩)
      else 2
    else if huR : u ∈ R then
      if hv : v ∈ B then ω₂ s(⟨u, Finset.mem_union_left B huR⟩, ⟨v, Finset.mem_union_right R hv⟩)
      else 2
    else 2
  have hwPair_symm : ∀ S u v, wPair S u v = wPair S v u := fun S u v => by
    dsimp only [wPair]
    by_cases hu0 : u = v₀ <;> by_cases hv0 : v = v₀
    · subst hu0; subst hv0; simp
    · simp [hu0, hv0]
    · simp [hu0, hv0]
    · simp only [hu0, hv0, ↓reduceIte]
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
      · simp only [huB, hvB, ↓reduceDIte]; rw [Sym2.eq_swap]
      · by_cases hvR : v ∈ R
        · simp only [huB, hvB, hvR, ↓reduceDIte]; rw [Sym2.eq_swap]
        · simp [huB, hvB, hvR]
      · by_cases huR : u ∈ R
        · simp only [huB, hvB, huR, ↓reduceDIte]; rw [Sym2.eq_swap]
        · simp [huB, hvB, huR]
      · simp [huB, hvB]
  let ω : Finset V → Sym2 V → ℕ := fun S => Sym2.lift ⟨wPair S, hwPair_symm S⟩
  have hω_bd : ∀ S, IsWeighting G 3 (ω S) := by
    intro S e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    change wPair S u v ∈ Finset.Icc 1 3
    dsimp only [wPair]
    by_cases hu0 : u = v₀
    · subst hu0; simp only [↓reduceIte, val]
      by_cases hvR : v ∈ R
      · simp only [hvR, ↓reduceIte]; split_ifs <;> simp
      · simp only [hvR, ↓reduceIte]
        have hvB : v ∈ B := (hmem_RB hadj.ne.symm).resolve_left hvR
        exact hval₀_bd v (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hvB⟩)
    · by_cases hv0 : v = v₀
      · subst hv0; simp only [hu0, ↓reduceIte, val]
        by_cases huR : u ∈ R
        · simp only [huR, ↓reduceIte]; split_ifs <;> simp
        · simp only [huR, ↓reduceIte]
          have huB : u ∈ B := (hmem_RB hadj.ne).resolve_left huR
          exact hval₀_bd u (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj.symm, huB⟩)
      · simp only [hu0, hv0, ↓reduceIte]
        rcases hmem_RB hu0 with huR | huB <;> rcases hmem_RB hv0 with hvR | hvB
        · exact absurd hadj (hRindep huR hvR hadj.ne)
        · have huNB : u ∉ B := Finset.disjoint_left.mp hdisj huR
          simp only [huNB, huR, hvB, ↓reduceDIte]
          exact hω₂ _ (H₂.mem_edgeSet.mpr ⟨hadj, Or.inl ⟨huR, hvB⟩⟩)
        · have hvNB : v ∉ B := Finset.disjoint_left.mp hdisj hvR
          simp only [huB, hvNB, hvR, ↓reduceDIte]
          exact hω₂ _ (H₂.mem_edgeSet.mpr ⟨hadj, Or.inr ⟨huB, hvR⟩⟩)
        · simp only [huB, hvB, ↓reduceDIte]
          exact hω₁ _ (GB.mem_edgeSet.mpr hadj)
  have hω_v₀ : ∀ S, wdeg G (ω S) v₀ = ∑ w ∈ G.neighborFinset v₀, val S w := fun S => by
    unfold wdeg
    refine Finset.sum_congr rfl fun w _ => by change wPair S v₀ w = _; simp [wPair]
  have hω_R : ∀ (S : Finset V) (v : V) (hvR : v ∈ R),
      wdeg G (ω S) v =
        wdeg H₂ ω₂ ⟨v, Finset.mem_union_left B hvR⟩ + if G.Adj v₀ v then val S v else 0 := by
    intro S v hvR
    have hv0 : v ≠ v₀ := fun h => hv₀_notR (h ▸ hvR)
    have hvNB : v ∉ B := Finset.disjoint_left.mp hdisj hvR
    have hsplit : G.neighborFinset v =
        ((G.neighborFinset v).filter (· ≠ v₀)) ∪ ((G.neighborFinset v).filter (· = v₀)) := by
      ext w; simp; tauto
    have hdisjN : Disjoint ((G.neighborFinset v).filter (· ≠ v₀))
        ((G.neighborFinset v).filter (· = v₀)) :=
      Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hpart1 : ∑ w ∈ (G.neighborFinset v).filter (· ≠ v₀), ω S s(v, w) =
        wdeg H₂ ω₂ ⟨v, Finset.mem_union_left B hvR⟩ := by
      unfold wdeg
      refine Finset.sum_bij
        (fun w hw => ⟨w, by
          have hw0 : w ≠ v₀ := (Finset.mem_filter.mp hw).2
          rcases hmem_RB hw0 with h | h
          · exact Finset.mem_union_left B h
          · exact Finset.mem_union_right R h⟩) ?_ (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
      · intro w hw
        rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        have hwB : w ∈ B := (hmem_RB hw.2).resolve_left fun hwR => hRindep hvR hwR hw.1.ne hw.1
        rw [H₂.mem_neighborFinset]
        exact ⟨hw.1, Or.inl ⟨hvR, hwB⟩⟩
      · intro u hu
        rw [H₂.mem_neighborFinset] at hu
        have hu0 : u.1 ≠ v₀ := fun h => by
          have := u.2; rw [h] at this
          rcases Finset.mem_union.mp this with hR | hB
          · exact hv₀_notR hR
          · exact hv₀_notB hB
        exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u.1).mpr hu.1, hu0⟩, rfl⟩
      · intro w hw
        rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        have hwB : w ∈ B := (hmem_RB hw.2).resolve_left fun hwR => hRindep hvR hwR hw.1.ne hw.1
        change wPair S v w = _
        simp only [wPair, hv0, hw.2, hvNB, hvR, hwB, ↓reduceIte, ↓reduceDIte]
    have hpart2 : ∑ w ∈ (G.neighborFinset v).filter (· = v₀), ω S s(v, w) =
        if G.Adj v₀ v then val S v else 0 := by
      by_cases hadj : G.Adj v₀ v
      · have hsing : (G.neighborFinset v).filter (· = v₀) = {v₀} := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hadj.symm, rfl⟩⟩
        rw [hsing, Finset.sum_singleton]
        change wPair S v v₀ = _
        simp [wPair, hv0, hadj]
      · have hempty : (G.neighborFinset v).filter (· = v₀) = ∅ := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1.symm
        simp [hempty, hadj]
    change ∑ w ∈ G.neighborFinset v, ω S s(v, w) = _
    rw [hsplit, Finset.sum_union hdisjN, hpart1, hpart2]
  have hω_B : ∀ (S : Finset V) (v : V) (hvB : v ∈ B), wdeg G (ω S) v = f ⟨v, hvB⟩ := by
    intro S v hvB
    have hv0 : v ≠ v₀ := fun h => hv₀_notB (h ▸ hvB)
    have hvNR : v ∉ R := Finset.disjoint_right.mp hdisj hvB
    have hsplit1 : G.neighborFinset v =
        ((G.neighborFinset v).filter (· ∈ B)) ∪
        (((G.neighborFinset v).filter (· ∈ R)) ∪ ((G.neighborFinset v).filter (· = v₀))) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
      constructor
      · intro hadj
        by_cases hw0 : w = v₀
        · exact Or.inr (Or.inr ⟨hadj, hw0⟩)
        · rcases hmem_RB hw0 with hwR | hwB
          · exact Or.inr (Or.inl ⟨hadj, hwR⟩)
          · exact Or.inl ⟨hadj, hwB⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint ((G.neighborFinset v).filter (· ∈ B))
        (((G.neighborFinset v).filter (· ∈ R)) ∪ ((G.neighborFinset v).filter (· = v₀))) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwB : w ∈ B := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with hR | h0
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hR).2 hwB
        · exact hv₀_notB ((Finset.mem_filter.mp h0).2 ▸ hwB)
    have hd2 : Disjoint ((G.neighborFinset v).filter (· ∈ R))
        ((G.neighborFinset v).filter (· = v₀)) :=
      Finset.disjoint_left.mpr fun w h1 h2 => hv₀_notR ((Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).2)
    have hpartB : ∑ w ∈ (G.neighborFinset v).filter (· ∈ B), ω S s(v, w) = wdeg GB ω₁ ⟨v, hvB⟩ := by
      unfold wdeg
      refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_
        (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
      · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        exact (GB.mem_neighborFinset ⟨v, hvB⟩ ⟨w, hw.2⟩).mpr hw.1
      · intro u hu; rw [GB.mem_neighborFinset] at hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u.1).mpr hu, u.2⟩, rfl⟩
      · intro w hw
        have hwB : w ∈ B := (Finset.mem_filter.mp hw).2
        have hw0 : w ≠ v₀ := fun h => hv₀_notB (h ▸ hwB)
        change wPair S v w = _; simp [wPair, hv0, hw0, hvB, hwB]
    have hpartR : ∑ w ∈ (G.neighborFinset v).filter (· ∈ R), ω S s(v, w) =
        wdeg H₂ ω₂ ⟨v, Finset.mem_union_right R hvB⟩ := by
      unfold wdeg
      refine Finset.sum_bij (fun w hw => ⟨w, Finset.mem_union_left B (Finset.mem_filter.mp hw).2⟩) ?_
        (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
      · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        rw [H₂.mem_neighborFinset]; exact ⟨hw.1, Or.inr ⟨hvB, hw.2⟩⟩
      · intro u hu; rw [H₂.mem_neighborFinset] at hu
        rcases hu.2 with ⟨hvR', _⟩ | ⟨_, huR⟩
        · exact absurd (Finset.mem_coe.mp hvR') hvNR
        · exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u.1).mpr hu.1, Finset.mem_coe.mp huR⟩, rfl⟩
      · intro w hw
        have hwR : w ∈ R := (Finset.mem_filter.mp hw).2
        have hw0 : w ≠ v₀ := fun h => hv₀_notR (h ▸ hwR)
        have hwNB : w ∉ B := Finset.disjoint_left.mp hdisj hwR
        change wPair S v w = _; simp [wPair, hv0, hw0, hvB, hwNB, hwR]
    have hpart0 : ∑ w ∈ (G.neighborFinset v).filter (· = v₀), ω S s(v, w) =
        if G.Adj v₀ v then val₀ v else 0 := by
      by_cases hadj : G.Adj v₀ v
      · have hsing : (G.neighborFinset v).filter (· = v₀) = {v₀} := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hadj.symm, rfl⟩⟩
        rw [hsing, Finset.sum_singleton]
        change wPair S v v₀ = _
        simp [wPair, hv0, hadj, val, hvNR]
      · have hempty : (G.neighborFinset v).filter (· = v₀) = ∅ := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hadj h1.symm
        simp [hempty, hadj]
    have hB_W_mem : (⟨v, Finset.mem_union_right R hvB⟩ : ↥W) ∈ B_W :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩
    unfold wdeg
    rw [hsplit1, Finset.sum_union hd1, Finset.sum_union hd2, hpartB, hpartR, hpart0,
      hω₂_B _ hB_W_mem, ← add_assoc]
    exact hsum_B v hvB
  have hω_R_even : ∀ (S : Finset V) (v : V) (hvR : v ∈ R), Even (wdeg G (ω S) v) := by
    intro S v hvR
    rw [hω_R S v hvR]
    by_cases hadj : G.Adj v₀ v
    · simp only [hadj, ↓reduceIte, val, hvR]
      have hmemR' : (⟨v, Finset.mem_union_left B hvR⟩ : ↥W) ∈ R'_W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ v).mpr hadj, hvR⟩⟩
      have hodd : Odd (wdeg H₂ ω₂ ⟨v, Finset.mem_union_left B hvR⟩) := hω₂_R' _ hmemR'
      split_ifs
      · exact hodd.add_odd ⟨1, rfl⟩
      · exact hodd.add_odd ⟨0, rfl⟩
    · simp only [hadj, ↓reduceIte, add_zero]
      have hmemSdiff : (⟨v, Finset.mem_union_left B hvR⟩ : ↥W) ∈ B_Wᶜ \ R'_W := by
        rw [Finset.mem_sdiff, Finset.mem_compl]
        refine ⟨?_, ?_⟩
        · simp [B_W, Finset.disjoint_left.mp hdisj hvR]
        · simp [R'_W, R', G.mem_neighborFinset, hadj]
      exact hω₂_R _ hmemSdiff
  have hω_v₀_eq : ∀ S : Finset V, S ⊆ R' → wdeg G (ω S) v₀ = wdeg G (ω ∅) v₀ + 2 * #S := by
    intro S hSR'
    rw [hω_v₀ S, hω_v₀ ∅]
    have hpt : ∀ w ∈ G.neighborFinset v₀, val S w = val ∅ w + (if w ∈ S then 2 else 0) := fun w _ => by
      by_cases hwS : w ∈ S
      · simp [val, (Finset.mem_inter.mp (hSR' hwS)).2, hwS]
      · simp [val, hwS]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]; congr 1
    have hfilt : (G.neighborFinset v₀).filter (· ∈ S) = S := by
      ext w; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_inter.mp (hSR' h)).1, h⟩⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm, hfilt]
  have hω_v₀_even : ∀ S : Finset V, S ⊆ R' → Even (wdeg G (ω S) v₀) := by
    intro S hSR'
    rw [hω_v₀_eq S hSR']
    refine Even.add ?_ (even_two_mul #S)
    rw [hω_v₀ ∅]
    have hunion_N : G.neighborFinset v₀ = R' ∪ (G.neighborFinset v₀ ∩ B) := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset, R']
      refine ⟨fun hadj => ?_, fun h => h.elim And.left And.left⟩
      rcases hmem_RB hadj.ne.symm with hwR | hwB
      · exact Or.inl ⟨hadj, hwR⟩
      · exact Or.inr ⟨hadj, hwB⟩
    have hdisj_N : Disjoint R' (G.neighborFinset v₀ ∩ B) :=
      Finset.disjoint_left.mpr fun w h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [hunion_N, Finset.sum_union hdisj_N,
      Finset.sum_congr rfl fun w hw => (by simp [val, (Finset.mem_inter.mp hw).2] : val ∅ w = 1),
      Finset.sum_congr rfl fun w hw => (by
        have hwNR : w ∉ R := Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp hw).2
        simp [val, hwNR] : val ∅ w = val₀ w),
      Finset.sum_const, smul_eq_mul, mul_one]
    exact heven_v₀
  -- Step 5: Choose shift subset S ⊆ R' avoiding all conflicts with v₀
  let eR' : Fin #R' ≃ ↥R' := (Fintype.equivFinOfCardEq (Fintype.card_coe R')).symm
  obtain ⟨T, hT⟩ := OneTwoThreePortLem8.exists_shift_subset_avoiding h2
    (wdeg G (ω ∅) v₀) (fun i => wdeg G (ω ∅) (eR' i).1)
  let S : Finset V := T.image fun i => (eR' i).1
  have hS_sub : S ⊆ R' := fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv; exact (eR' i).2
  have hS_card : #S = #T := Finset.card_image_of_injective T (Subtype.val_injective.comp eR'.injective)
  have hno_conflict : ∀ v ∈ R', wdeg G (ω S) v ≠ wdeg G (ω S) v₀ := fun v hvR' => by
    let i : Fin #R' := eR'.symm ⟨v, hvR'⟩
    have hv_eq : (eR' i).1 = v := by simp [i]
    have hi_mem : v ∈ S ↔ i ∈ T := by
      simp only [S, Finset.mem_image]
      exact ⟨fun ⟨j, hjT, hjv⟩ => (eR'.injective (Subtype.ext (hjv.trans hv_eq.symm))) ▸ hjT,
        fun hiT => ⟨i, hiT, hv_eq⟩⟩
    have hshift : wdeg G (ω S) v = wdeg G (ω ∅) v + if v ∈ S then 2 else 0 := by
      have hvR : v ∈ R := (Finset.mem_inter.mp hvR').2
      have hadj : G.Adj v₀ v := (G.mem_neighborFinset v₀ v).mp (Finset.mem_inter.mp hvR').1
      rw [hω_R S v hvR, hω_R ∅ v hvR]
      simp only [hadj, ↓reduceIte, val, hvR, Finset.notMem_empty]; split_ifs <;> omega
    rw [hshift, hω_v₀_eq S hS_sub, hS_card]
    by_cases hiT : i ∈ T <;> simpa [hv_eq, hiT, hi_mem] using hT i
  -- Step 6: Verify ω S is vertex-coloring
  have hcol_even : ∀ {x y : V}, G.Adj x y → (x = v₀ ∨ x ∈ R) → wdeg G (ω S) x ≠ wdeg G (ω S) y := by
    intro x y hxy hx
    have hx_ev : Even (wdeg G (ω S) x) :=
      hx.elim (fun h => h ▸ hω_v₀_even S hS_sub) (hω_R_even S x)
    by_cases hy0 : y = v₀
    · subst hy0; rcases hx with rfl | hxR
      · exact absurd rfl hxy.ne
      · exact hno_conflict x (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxR⟩)
    · rcases hmem_RB hy0 with hyR | hyB
      · rcases hx with rfl | hxR
        · exact (hno_conflict y (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyR⟩)).symm
        · exact absurd hxy (hRindep hxR hyR hxy.ne)
      · exact fun heq => (Nat.not_even_iff_odd.mpr (hω_B S y hyB ▸ hf_odd ⟨y, hyB⟩)) (heq ▸ hx_ev)
  refine ⟨ω S, hω_bd S, fun u v huv => ?_⟩
  by_cases hu : u = v₀ ∨ u ∈ R
  · exact hcol_even huv hu
  · by_cases hv : v = v₀ ∨ v ∈ R
    · exact (hcol_even huv.symm hv).symm
    · have huB : u ∈ B := (hmem_RB fun h => hu (Or.inl h)).resolve_left fun h => hu (Or.inr h)
      have hvB : v ∈ B := (hmem_RB fun h => hv (Or.inl h)).resolve_left fun h => hv (Or.inr h)
      rw [hω_B S u huB, hω_B S v hvB]; exact hf_adj ⟨u, huB⟩ ⟨v, hvB⟩ huv

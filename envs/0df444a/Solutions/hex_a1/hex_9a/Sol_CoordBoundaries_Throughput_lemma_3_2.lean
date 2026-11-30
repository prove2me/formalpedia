-- Prove2me | solution 1 for CoordBoundaries.Throughput.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:05:22.515945+00:00
-- url     : https://prove2.me/submissions/0dca0860-05da-4362-b635-df44e6cbf7f8

import Mathlib
import Definitions.hex_65.hex_ba.Def_CoordBoundaries_Throughput_Rounding
import Theorems.hex_ce.hex_6b.Thm_CoordBoundaries_Throughput_lemma_3_1


open Classical

namespace L32Int

variable {α β : Type} [Fintype α] [Fintype β]


noncomputable def nbhd (adj : α → β → Prop) (S : Finset α) : Finset β :=
  S.biUnion fun a => Finset.univ.filter (adj a)

theorem frac_le_cover (adj : α → β → Prop) (f : α → β → ℝ) (hnn : ∀ a b, 0 ≤ f a b)
    (hsupp : ∀ a b, f a b ≠ 0 → adj a b) (hrow : ∀ a, ∑ b, f a b ≤ 1)
    (hcol : ∀ b, ∑ a, f a b ≤ 1) (S : Finset α) :
    ∑ a, ∑ b, f a b ≤ ((Finset.univ \ S).card : ℝ) + (nbhd adj S).card := by
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  apply add_le_add
  · calc ∑ a ∈ Finset.univ \ S, ∑ b, f a b ≤ ∑ a ∈ Finset.univ \ S, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => hrow a
      _ = _ := by simp
  · have h1 : ∀ a ∈ S, ∑ b, f a b = ∑ b ∈ nbhd adj S, f a b := by
      intro a ha
      rw [← Finset.sum_subset (Finset.subset_univ (nbhd adj S))]
      intro b _ hb
      by_contra hne
      exact hb (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsupp a b hne⟩⟩)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    calc ∑ b ∈ nbhd adj S, ∑ a ∈ S, f a b ≤ ∑ b ∈ nbhd adj S, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro b _
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun a _ _ => hnn a b)) (hcol b)
      _ = _ := by simp

theorem deficiency_matching (adj : α → β → Prop) (δ : ℕ)
    (hδ : ∀ S : Finset α, S.card ≤ (nbhd adj S).card + δ) :
    ∃ M : Finset (α × β), (∀ e ∈ M, adj e.1 e.2) ∧ (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧
      (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') ∧ Fintype.card α ≤ M.card + δ := by
  let t : α → Finset (β ⊕ Fin δ) := fun a =>
    (Finset.univ.filter (adj a)).disjSum (Finset.univ : Finset (Fin δ))
  have hall : ∀ S : Finset α, S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with h | ⟨a0, ha0⟩
    · simp [h]
    · have hsub : (nbhd adj S).disjSum (Finset.univ : Finset (Fin δ)) ⊆ S.biUnion t := by
        intro x hx
        rcases x with b | i
        · rw [Finset.inl_mem_disjSum] at hx
          obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.1 hx
          exact Finset.mem_biUnion.2 ⟨a, ha, Finset.inl_mem_disjSum.2 hb⟩
        · exact Finset.mem_biUnion.2 ⟨a0, ha0, Finset.inr_mem_disjSum.2 (Finset.mem_univ _)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at this
      exact le_trans (hδ S) this
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let M : Finset (α × β) := Finset.univ.filter fun e => g e.1 = Sum.inl e.2
  let A : Finset α := Finset.univ.filter fun a => ∃ b, g a = Sum.inl b
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro e he
    have h := hgt e.1
    rw [(Finset.mem_filter.1 he).2, Finset.inl_mem_disjSum] at h
    exact (Finset.mem_filter.1 h).2
  · intro e he e' he' h
    have h1 := (Finset.mem_filter.1 he).2; have h2 := (Finset.mem_filter.1 he').2
    rw [h] at h1; rw [h1] at h2
    exact Prod.ext h (Sum.inl_injective h2)
  · intro e he e' he' h
    have h1 := (Finset.mem_filter.1 he).2; have h2 := (Finset.mem_filter.1 he').2
    rw [h] at h1
    exact Prod.ext (hg (h1.trans h2.symm)) h
  · have hMA : M.card = A.card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e.2, (Finset.mem_filter.1 he).2⟩
      · intro e he e' he' h
        have h1 := (Finset.mem_filter.1 he).2; have h2 := (Finset.mem_filter.1 he').2
        rw [h] at h1; rw [h1] at h2
        exact Prod.ext h (Sum.inl_injective h2)
      · intro a ha
        obtain ⟨b, hb⟩ := (Finset.mem_filter.1 ha).2
        exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩
    have hAc : (Finset.univ \ A).card ≤ δ := by
      have : (Finset.univ \ A).card ≤ ((Finset.univ : Finset (Fin δ)).map (Function.Embedding.inr (α := β))).card := by
        apply Finset.card_le_card_of_injOn g
        · intro a ha
          have ha' : ¬ ∃ b, g a = Sum.inl b := by
            simpa [A] using ha
          rcases hga : g a with b | i
          · exact absurd ⟨b, hga⟩ ha'
          · simp
        · intro a _ a' _ h; exact hg h
      simpa using this
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ] at this
    omega

theorem frac_le_matching (adj : α → β → Prop) (f : α → β → ℝ) (hnn : ∀ a b, 0 ≤ f a b)
    (hsupp : ∀ a b, f a b ≠ 0 → adj a b) (hrow : ∀ a, ∑ b, f a b ≤ 1)
    (hcol : ∀ b, ∑ a, f a b ≤ 1) :
    ∃ M : Finset (α × β), (∀ e ∈ M, adj e.1 e.2) ∧ (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧
      (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') ∧ ∑ a, ∑ b, f a b ≤ M.card := by
  let φ : Finset α → ℕ := fun S => S.card - (nbhd adj S).card
  obtain ⟨S0, -, hS0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset α))
    Finset.univ_nonempty φ
  set δ := (Finset.univ : Finset (Finset α)).sup φ
  have hδ : ∀ S : Finset α, S.card ≤ (nbhd adj S).card + δ := by
    intro S
    have : φ S ≤ δ := Finset.le_sup (Finset.mem_univ S)
    simp only [φ] at this; omega
  obtain ⟨M, h1, h2, h3, h4⟩ := deficiency_matching adj δ hδ
  refine ⟨M, h1, h2, h3, ?_⟩
  have hc := frac_le_cover adj f hnn hsupp hrow hcol S0
  have hcard : ((Finset.univ \ S0).card : ℝ) = Fintype.card α - S0.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ _)]
  rw [hcard] at hc
  have h4' : (Fintype.card α : ℝ) ≤ M.card + δ := by exact_mod_cast h4
  by_cases hle : (nbhd adj S0).card ≤ S0.card
  · have : (δ : ℝ) = S0.card - (nbhd adj S0).card := by
      rw [hS0]; simp only [φ]; rw [Nat.cast_sub hle]
    linarith
  · have : δ = 0 := by rw [hS0]; simp only [φ]; omega
    have hrows : ∑ a, ∑ b, f a b ≤ Fintype.card α := by
      calc ∑ a, ∑ b, f a b ≤ ∑ a : α, (1 : ℝ) := Finset.sum_le_sum fun a _ => hrow a
        _ = _ := by simp
    rw [this] at h4'; push_cast at h4'; linarith

end L32Int


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} (P : Partition I.T)

theorem hi_mono {k k' : Fin P.len} (h : k ≤ k') : P.hi k ≤ P.hi k' :=
  P.pt_mono.monotone (Fin.succ_le_succ_iff.2 h)

theorem lt_BL_iff (j : Fin I.n) (k : Fin P.len) : (k : ℕ) < P.BL j ↔ P.hi k ≤ I.r j := by
  unfold Partition.BL
  constructor
  · intro hk
    by_contra hc
    push Not at hc
    have hsub : Finset.univ.filter (fun k' : Fin P.len => P.hi k' ≤ I.r j) ⊆ Finset.Iio k := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      rw [Finset.mem_Iio]
      by_contra h2; push Not at h2
      have := hi_mono P h2; omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega
  · intro hk
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun k' : Fin P.len => P.hi k' ≤ I.r j) := by
      intro k' hk'
      rw [Finset.mem_Iic] at hk'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (hi_mono P hk') hk⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega

theorem lt_BR_iff (j : Fin I.n) (k : Fin P.len) : (k : ℕ) < P.BR j ↔ P.hi k < I.d j := by
  unfold Partition.BR
  constructor
  · intro hk
    by_contra hc
    push Not at hc
    have hsub : Finset.univ.filter (fun k' : Fin P.len => P.hi k' < I.d j) ⊆ Finset.Iio k := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      rw [Finset.mem_Iio]
      by_contra h2; push Not at h2
      have := hi_mono P h2; omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega
  · intro hk
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun k' : Fin P.len => P.hi k' < I.d j) := by
      intro k' hk'
      rw [Finset.mem_Iic] at hk'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (hi_mono P hk') hk⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega

theorem d_le_T (j : Fin I.n) : I.d j ≤ I.T :=
  Finset.le_sup (f := I.d) (Finset.mem_univ j)

theorem len_pos (hI : I.Valid) (j : Fin I.n) : 0 < P.len := by
  by_contra h
  have h0 : P.len = 0 := by omega
  have e : P.pt 0 = P.pt (Fin.last P.len) := by
    congr 1; ext; simp [h0]
  rw [P.pt_zero, P.pt_last] at e
  have := d_le_T j; have := (hI j).2; omega

theorem hi_last (hI : I.Valid) (j : Fin I.n) :
    P.hi ⟨P.len - 1, by have := len_pos P hI j; omega⟩ = I.T := by
  unfold Partition.hi
  have := len_pos P hI j
  refine Eq.trans ?_ P.pt_last; congr 1; ext; simp; omega

theorem BL_lt (hI : I.Valid) (j : Fin I.n) : P.BL j < P.len := by
  have hp := len_pos P hI j
  have h := hi_last P hI j
  have : ¬ ((P.len - 1 : ℕ) < P.BL j) := by
    intro hc
    have := (lt_BL_iff P j ⟨P.len - 1, by omega⟩).1 hc
    have := d_le_T j; have := (hI j).2; omega
  omega

theorem BR_lt (hI : I.Valid) (j : Fin I.n) : P.BR j < P.len := by
  have hp := len_pos P hI j
  have h := hi_last P hI j
  have : ¬ ((P.len - 1 : ℕ) < P.BR j) := by
    intro hc
    have := (lt_BR_iff P j ⟨P.len - 1, by omega⟩).1 hc
    have := d_le_T j; omega
  omega


theorem window_of_between (j : Fin I.n) (k : Fin P.len) (h1 : P.BL j < k) (h2 : (k : ℕ) < P.BR j) :
    I.r j ≤ P.lo k ∧ P.hi k ≤ I.d j := by
  constructor
  · have hk0 : 0 < (k : ℕ) := by omega
    have hprev := (lt_BL_iff P j ⟨k - 1, by omega⟩).not.1 (by simp; omega)
    push Not at hprev
    have : P.lo k = P.hi ⟨k - 1, by omega⟩ := by
      unfold Partition.lo Partition.hi; congr 1; ext; simp; omega
    omega
  · have := (lt_BR_iff P j k).1 h2; omega

end L32
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)

theorem prodProb_nonneg (ω : Tuple I P) : 0 ≤ s.prodProb ω :=
  Finset.prod_nonneg fun B _ => s.x_nonneg B (ω B)

theorem eprod_add (f g : Tuple I P → ℝ) : s.Eprod (fun ω => f ω + g ω) = s.Eprod f + s.Eprod g := by
  unfold ConfigSol.Eprod; rw [← Finset.sum_add_distrib]; congr 1; ext ω; ring

theorem eprod_sum {ι : Type} (A : Finset ι) (f : ι → Tuple I P → ℝ) :
    s.Eprod (fun ω => ∑ i ∈ A, f i ω) = ∑ i ∈ A, s.Eprod (f i) := by
  unfold ConfigSol.Eprod; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

theorem eprod_const_mul (c : ℝ) (f : Tuple I P → ℝ) : s.Eprod (fun ω => c * f ω) = c * s.Eprod f := by
  unfold ConfigSol.Eprod; rw [Finset.mul_sum]; congr 1; ext ω; ring

theorem eprod_mono (f g : Tuple I P → ℝ) (h : ∀ ω ∈ outcomes P K, f ω ≤ g ω) :
    s.Eprod f ≤ s.Eprod g := by
  unfold ConfigSol.Eprod
  exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (prodProb_nonneg s ω)

theorem eprod_congr (f g : Tuple I P → ℝ) (h : ∀ ω ∈ outcomes P K, f ω = g ω) :
    s.Eprod f = s.Eprod g := le_antisymm (eprod_mono s f g fun ω hω => (h ω hω).le)
  (eprod_mono s g f fun ω hω => (h ω hω).ge)


noncomputable def M (B : Fin P.len) (φ : Finset (Fin I.n) → ℝ) : ℝ :=
  ∑ C ∈ P.configs K B, s.x B C * φ C

theorem eprod_prod_blocks (S : Finset (Fin P.len)) (Φ : Fin P.len → Finset (Fin I.n) → ℝ) :
    s.Eprod (fun ω => ∏ B ∈ S, Φ B (ω B)) = ∏ B ∈ S, M s B (Φ B) := by
  unfold ConfigSol.Eprod ConfigSol.prodProb M outcomes
  let Ψ : Fin P.len → Finset (Fin I.n) → ℝ := fun B C => s.x B C * (if B ∈ S then Φ B C else 1)
  have h1 : ∀ ω : Tuple I P, (∏ B, s.x B (ω B)) * ∏ B ∈ S, Φ B (ω B) = ∏ B, Ψ B (ω B) := by
    intro ω
    simp only [Ψ]
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
    congr 2; ext B; simp
  simp_rw [h1]
  rw [← Finset.prod_univ_sum (fun B => P.configs K B) Ψ]
  simp only [Ψ]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun B => B ∈ S)]
  have h2 : ∏ B ∈ Finset.univ.filter (fun B => B ∉ S),
      ∑ C ∈ P.configs K B, s.x B C * (if B ∈ S then Φ B C else 1) = 1 := by
    apply Finset.prod_eq_one; intro B hB
    have hB' : B ∉ S := (Finset.mem_filter.1 hB).2
    simp only [hB', if_false, mul_one]; exact s.x_sum B
  rw [h2, mul_one]
  have : Finset.univ.filter (fun B => B ∈ S) = S := by ext; simp
  rw [this]
  apply Finset.prod_congr rfl; intro B hB; simp [hB]

theorem eprod_one_block (B : Fin P.len) (φ : Finset (Fin I.n) → ℝ) :
    s.Eprod (fun ω => φ (ω B)) = M s B φ := by
  have := eprod_prod_blocks s {B} (fun _ => φ)
  simpa using this

theorem eprod_two_blocks (B1 B2 : Fin P.len) (h : B1 ≠ B2) (φ1 φ2 : Finset (Fin I.n) → ℝ) :
    s.Eprod (fun ω => φ1 (ω B1) * φ2 (ω B2)) = M s B1 φ1 * M s B2 φ2 := by
  have := eprod_prod_blocks s {B1, B2} (fun B => if B = B1 then φ1 else φ2)
  rw [Finset.prod_pair h] at this
  simp only [if_true, if_neg h.symm] at this
  rw [← this]; apply eprod_congr; intro ω _
  rw [Finset.prod_pair h]; simp [if_neg h.symm]

theorem eprod_four_blocks (B1 B2 B3 B4 : Fin P.len) (h12 : B1 ≠ B2) (h13 : B1 ≠ B3)
    (h14 : B1 ≠ B4) (h23 : B2 ≠ B3) (h24 : B2 ≠ B4) (h34 : B3 ≠ B4)
    (φ1 φ2 φ3 φ4 : Finset (Fin I.n) → ℝ) :
    s.Eprod (fun ω => φ1 (ω B1) * φ2 (ω B2) * φ3 (ω B3) * φ4 (ω B4)) =
      M s B1 φ1 * M s B2 φ2 * M s B3 φ3 * M s B4 φ4 := by
  let Φ : Fin P.len → Finset (Fin I.n) → ℝ := fun B =>
    if B = B1 then φ1 else if B = B2 then φ2 else if B = B3 then φ3 else φ4
  have hS : ∀ g : Fin P.len → ℝ, ∏ B ∈ ({B1, B2, B3, B4} : Finset (Fin P.len)), g B =
      g B1 * g B2 * g B3 * g B4 := by
    intro g
    rw [Finset.prod_insert (by simp [h12, h13, h14]), Finset.prod_insert (by simp [h23, h24]),
      Finset.prod_pair h34]; ring
  have := eprod_prod_blocks s {B1, B2, B3, B4} Φ
  rw [hS] at this
  have e1 : Φ B1 = φ1 := by simp [Φ]
  have e2 : Φ B2 = φ2 := by simp [Φ, h12.symm]
  have e3 : Φ B3 = φ3 := by simp [Φ, h13.symm, h23.symm]
  have e4 : Φ B4 = φ4 := by simp [Φ, h14.symm, h24.symm, h34.symm]
  rw [e1, e2, e3, e4] at this
  rw [← this]; apply eprod_congr; intro ω _
  rw [hS, e1, e2, e3, e4]

theorem M_mem (B : Fin P.len) (j : Fin I.n) :
    M s B (fun C => if j ∈ C then 1 else 0) = s.y j B := by
  unfold M ConfigSol.y
  rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro C _; by_cases hj : j ∈ C <;> simp [hj]

theorem M_one (B : Fin P.len) : M s B (fun _ => 1) = 1 := by
  unfold M; simp only [mul_one]; exact s.x_sum B

theorem M_not_mem (B : Fin P.len) (j : Fin I.n) :
    M s B (fun C => if j ∈ C then 0 else 1) = 1 - s.y j B := by
  have h1 := M_one s B; have h2 := M_mem s B j
  unfold M at *
  have h3 : ∀ C, s.x B C * (if j ∈ C then 0 else 1) =
      s.x B C * 1 - s.x B C * (if j ∈ C then 1 else 0) := by
    intro C; by_cases hj : j ∈ C <;> simp [hj]
  rw [Finset.sum_congr rfl (fun C _ => h3 C), Finset.sum_sub_distrib]
  simp only at h1 h2; rw [h1, h2]

end L32
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)

noncomputable def slotInd (P : Partition I.T) (t : ℕ) (k : Fin I.n) (σ : Slot I P) : ℝ :=
  if (σ.1 : ℕ) = t ∧ σ.2 = k then 1 else 0

theorem slotInd_sum (t : ℕ) (ht : t < P.len) (k : Fin I.n) : ∑ σ, slotInd P t k σ = 1 := by
  rw [Fintype.sum_eq_single ((⟨t, ht⟩ : Fin P.len), k)]
  · simp [slotInd]
  · intro σ hσ
    unfold slotInd
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hσ (Prod.ext (Fin.ext h1) h2)

theorem slotInd_nonneg (t : ℕ) (k : Fin I.n) (σ : Slot I P) : 0 ≤ slotInd P t k σ := by
  unfold slotInd; split_ifs <;> norm_num

theorem exchange {E : Type} (ω : Tuple I P) (g : Fin I.n → Slot I P → ℝ)
    (hg : s.IsFracMatching ω g) (A : Finset E) (rr dd : E → Fin I.n) (inn out : E → ℕ)
    (hrr : ∀ e ∈ A, ∀ e' ∈ A, rr e = rr e' → e = e')
    (hdd : ∀ e ∈ A, ∀ e' ∈ A, dd e = dd e' → e = e')
    (hrd : ∀ e ∈ A, ∀ e' ∈ A, rr e ≠ dd e')
    (hin : ∀ e ∈ A, inn e < P.len) (hout : ∀ e ∈ A, out e < P.len)
    (hio : ∀ e ∈ A, inn e ≠ out e)
    (hcI : ∀ e ∈ A, ∀ σ : Slot I P, (σ.1 : ℕ) = inn e → σ.2 = dd e → s.Compat ω (rr e) σ)
    (hcO : ∀ e ∈ A, ∀ σ : Slot I P, (σ.1 : ℕ) = out e → σ.2 = dd e → s.Compat ω (dd e) σ)
    (hZ : ∀ e ∈ A, ∀ j σ, σ.2 = dd e → ((σ.1 : ℕ) = inn e ∨ (σ.1 : ℕ) = out e) → j ≠ dd e →
      g j σ = 0) :
    ∃ h : Fin I.n → Slot I P → ℝ, s.IsFracMatching ω h ∧
      ∑ j, ∑ σ, h j σ = ∑ j, ∑ σ, g j σ -
        ∑ e ∈ A, (∑ σ, g (rr e) σ + ∑ σ, g (dd e) σ) + 2 * A.card := by
  obtain ⟨hg0, hgc, hgr, hgcol⟩ := hg
  set J : Finset (Fin I.n) := A.image rr ∪ A.image dd with hJ
  let g' : Fin I.n → Slot I P → ℝ := fun j σ => if j ∈ J then 0 else g j σ
  let ind : E → Fin I.n → Slot I P → ℝ := fun e j σ =>
    (if j = rr e then slotInd P (inn e) (dd e) σ else 0) +
      (if j = dd e then slotInd P (out e) (dd e) σ else 0)
  let h : Fin I.n → Slot I P → ℝ := fun j σ => g' j σ + ∑ e ∈ A, ind e j σ
  have hg'0 : ∀ j σ, 0 ≤ g' j σ := by intro j σ; simp only [g']; split_ifs <;> simp [hg0]
  have hind0 : ∀ e j σ, 0 ≤ ind e j σ := by
    intro e j σ; simp only [ind]
    apply add_nonneg <;> split_ifs <;> simp [slotInd_nonneg]
  have hone : ∀ j, (A.filter fun e => rr e = j ∨ dd e = j).card ≤ 1 := by
    intro j
    rw [Finset.card_le_one]
    intro e he e' he'
    rw [Finset.mem_filter] at he he'
    rcases he.2 with h1 | h1 <;> rcases he'.2 with h2 | h2
    · exact hrr e he.1 e' he'.1 (h1.trans h2.symm)
    · exact absurd (h1.trans h2.symm) (hrd e he.1 e' he'.1)
    · exact absurd (h2.trans h1.symm) (hrd e' he'.1 e he.1)
    · exact hdd e he.1 e' he'.1 (h1.trans h2.symm)
  have hrow_ind : ∀ e ∈ A, ∀ j, ∑ σ, ind e j σ =
      (if rr e = j ∨ dd e = j then 1 else 0) := by
    intro e he j
    simp only [ind]
    rw [Finset.sum_add_distrib]
    by_cases h1 : j = rr e
    · have h2 : ¬ j = dd e := fun h2 => hrd e he e he (h1.symm.trans h2)
      simp only [if_pos h1, if_neg h2]
      rw [slotInd_sum _ (hin e he), if_pos (Or.inl h1.symm)]; simp
    · by_cases h2 : j = dd e
      · simp only [if_pos h2, if_neg h1]
        rw [slotInd_sum _ (hout e he), if_pos (Or.inr h2.symm)]; simp
      · simp only [if_neg h1, if_neg h2]
        rw [if_neg (by rintro (h | h); exact h1 h.symm; exact h2 h.symm)]; simp
  refine ⟨h, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j σ; exact add_nonneg (hg'0 j σ) (Finset.sum_nonneg fun e _ => hind0 e j σ)
  · intro j σ hne
    simp only [h] at hne
    by_cases h0 : g' j σ ≠ 0
    · have : g j σ ≠ 0 := by
        intro hz; apply h0; simp only [g']; split_ifs <;> simp [hz]
      exact hgc j σ this
    · push Not at h0
      rw [h0, zero_add] at hne
      obtain ⟨e, he, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      simp only [ind] at hne'
      by_cases h1 : j = rr e
      · have h2 : ¬ j = dd e := fun h2 => hrd e he e he (h1.symm.trans h2)
        simp only [if_pos h1, if_neg h2, add_zero] at hne'
        unfold slotInd at hne'
        by_cases h1' : (σ.1 : ℕ) = inn e ∧ σ.2 = dd e
        · rw [h1]; exact hcI e he σ h1'.1 h1'.2
        · rw [if_neg h1'] at hne'; exact absurd rfl hne'
      · simp only [if_neg h1, zero_add] at hne'
        by_cases h2 : j = dd e
        · simp only [if_pos h2] at hne'; unfold slotInd at hne'
          by_cases h2' : (σ.1 : ℕ) = out e ∧ σ.2 = dd e
          · rw [h2]; exact hcO e he σ h2'.1 h2'.2
          · rw [if_neg h2'] at hne'; exact absurd rfl hne'
        · simp only [if_neg h2] at hne'; exact absurd rfl hne'
  · intro j
    simp only [h]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun e he => hrow_ind e he j)]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hjJ : j ∈ J
    · have : ∑ σ, g' j σ = 0 := by simp [g', hjJ]
      rw [this, zero_add]; exact_mod_cast hone j
    · have h0 : (A.filter fun e => rr e = j ∨ dd e = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hc
        apply hjJ
        rcases hc with hc | hc
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, hc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, hc⟩)
      rw [h0]; simp only [g', if_neg hjJ, Finset.card_empty, Nat.cast_zero, add_zero]
      exact hgr j
  · intro σ
    simp only [h]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := A)]
    have hcolind : ∀ e ∈ A, ∑ j, ind e j σ = slotInd P (inn e) (dd e) σ + slotInd P (out e) (dd e) σ := by
      intro e he
      simp only [ind]; rw [Finset.sum_add_distrib]; simp
    rw [Finset.sum_congr rfl hcolind]
    by_cases hσ : ∃ e0 ∈ A, σ.2 = dd e0 ∧ ((σ.1 : ℕ) = inn e0 ∨ (σ.1 : ℕ) = out e0)
    · obtain ⟨e0, he0, hσ2, hσ1⟩ := hσ
      have hg'σ : ∑ j, g' j σ = 0 := by
        apply Finset.sum_eq_zero; intro j _
        simp only [g']; split_ifs with hj
        · rfl
        · apply hZ e0 he0 j σ hσ2 hσ1
          intro hjd; apply hj; rw [hjd]
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e0, he0, rfl⟩)
      rw [hg'σ, zero_add]
      rw [Finset.sum_eq_single_of_mem e0 he0]
      · unfold slotInd
        by_cases hi : (σ.1 : ℕ) = inn e0
        · have : ¬ ((σ.1 : ℕ) = out e0) := fun ho => hio e0 he0 (hi.symm.trans ho)
          simp [hi, hσ2, hio e0 he0]
        · simp [hi]; split_ifs <;> norm_num
      · intro e he hne
        have : dd e ≠ σ.2 := by rw [hσ2]; exact fun h => hne (hdd e he e0 he0 h)
        unfold slotInd; simp [Ne.symm this]
    · push Not at hσ
      have hz : ∀ e ∈ A, slotInd P (inn e) (dd e) σ + slotInd P (out e) (dd e) σ = 0 := by
        intro e he; unfold slotInd
        rw [if_neg, if_neg, add_zero]
        · rintro ⟨h1, h2⟩; exact hσ e he h2 |>.2 h1
        · rintro ⟨h1, h2⟩; exact hσ e he h2 |>.1 h1
      rw [Finset.sum_eq_zero hz, add_zero]
      calc ∑ j, g' j σ ≤ ∑ j, g j σ := Finset.sum_le_sum fun j _ => by
              simp only [g']; split_ifs <;> simp [hg0]
        _ ≤ 1 := hgcol σ
  · -- value
    simp only [h]
    simp_rw [Finset.sum_add_distrib]
    have hswap : ∑ x, ∑ x1, ∑ e ∈ A, ind e x x1 = ∑ e ∈ A, ∑ x, ∑ x1, ind e x x1 := by
      calc _ = ∑ x, ∑ e ∈ A, ∑ x1, ind e x x1 := by
              apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    have hval : ∀ e ∈ A, ∑ j, ∑ σ, ind e j σ = 2 := by
      intro e he
      rw [Finset.sum_congr rfl (fun j _ => hrow_ind e he j)]
      rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter fun j => rr e = j ∨ dd e = j) = {rr e, dd e} := by
        ext j; simp [eq_comm]
      rw [this, Finset.card_pair (hrd e he e he)]; norm_num
    rw [Finset.sum_congr rfl hval]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hsplit : ∑ j, ∑ σ, g' j σ = ∑ j, ∑ σ, g j σ - ∑ j ∈ J, ∑ σ, g j σ := by
      have e1 := Finset.sum_sdiff (Finset.subset_univ J) (f := fun j => ∑ σ, g' j σ)
      have e2 := Finset.sum_sdiff (Finset.subset_univ J) (f := fun j => ∑ σ, g j σ)
      have h1 : ∑ j ∈ J, ∑ σ, g' j σ = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [g', hj]
      have h3 : ∑ j ∈ Finset.univ \ J, ∑ σ, g' j σ = ∑ j ∈ Finset.univ \ J, ∑ σ, g j σ := by
        apply Finset.sum_congr rfl; intro j hj
        have : j ∉ J := (Finset.mem_sdiff.1 hj).2
        simp [g', this]
      linarith
    have hJsum : ∑ j ∈ J, ∑ σ, g j σ = ∑ e ∈ A, (∑ σ, g (rr e) σ + ∑ σ, g (dd e) σ) := by
      rw [hJ, Finset.sum_union]
      · rw [Finset.sum_image (fun e he e' he' h => hrr e he e' he' h),
          Finset.sum_image (fun e he e' he' h => hdd e he e' he' h), ← Finset.sum_add_distrib]
      · rw [Finset.disjoint_left]
        intro j h1 h2
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨e', he', h⟩ := Finset.mem_image.1 h2
        exact hrd e he e' he' h.symm
    rw [hsplit, hJsum, Finset.sum_add_distrib]; ring

end L32
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} (P : Partition I.T)

noncomputable def rr (e : Fin I.n × Fin I.n) : Fin I.n := if I.p e.1 ≤ I.p e.2 then e.1 else e.2
noncomputable def dd (e : Fin I.n × Fin I.n) : Fin I.n := if I.p e.1 ≤ I.p e.2 then e.2 else e.1

def Inside (e : Fin I.n × Fin I.n) : Prop :=
  P.BL (rr e) < P.BL (dd e) ∧ P.BL (dd e) < P.BR (rr e)

noncomputable def inn (e : Fin I.n × Fin I.n) : ℕ := if Inside P e then P.BL (dd e) else P.BR (dd e)
noncomputable def out (e : Fin I.n × Fin I.n) : ℕ := if Inside P e then P.BR (dd e) else P.BL (dd e)

theorem cross_symm {j k : Fin I.n} (h : P.Cross j k) : P.Cross k j := by
  unfold Partition.Cross at *; tauto

theorem cross_irrefl (j : Fin I.n) : ¬ P.Cross j j := by
  unfold Partition.Cross; omega

theorem cross_rd {e : Fin I.n × Fin I.n} (h : P.Cross e.1 e.2) : P.Cross (rr e) (dd e) := by
  unfold rr dd; split_ifs
  · exact h
  · exact cross_symm P h

theorem p_rd (e : Fin I.n × Fin I.n) : I.p (rr e) ≤ I.p (dd e) := by
  unfold rr dd; split_ifs <;> omega

theorem rr_mem (e : Fin I.n × Fin I.n) : rr e = e.1 ∨ rr e = e.2 := by
  unfold rr; split_ifs <;> simp

theorem dd_mem (e : Fin I.n × Fin I.n) : dd e = e.1 ∨ dd e = e.2 := by
  unfold dd; split_ifs <;> simp

theorem rd_prod (f : Fin I.n → ℝ) (e : Fin I.n × Fin I.n) : f e.1 * f e.2 = f (rr e) * f (dd e) := by
  unfold rr dd; split_ifs <;> ring

structure GeoFacts (e : Fin I.n × Fin I.n) : Prop where
  inn_lo : P.BL (rr e) < inn P e
  inn_hi : inn P e < P.BR (rr e)
  inn_mem : inn P e = P.BL (dd e) ∨ inn P e = P.BR (dd e)
  out_mem : out P e = P.BL (dd e) ∨ out P e = P.BR (dd e)
  io : inn P e ≠ out P e
  d1 : P.BL (rr e) ≠ P.BR (rr e)
  d2 : P.BL (rr e) ≠ P.BL (dd e)
  d3 : P.BL (rr e) ≠ P.BR (dd e)
  d4 : P.BR (rr e) ≠ P.BL (dd e)
  d5 : P.BR (rr e) ≠ P.BR (dd e)
  d6 : P.BL (dd e) ≠ P.BR (dd e)

theorem geo {e : Fin I.n × Fin I.n} (h : P.Cross e.1 e.2) : GeoFacts P e := by
  have hc := cross_rd P h
  unfold Partition.Cross at hc
  by_cases hin : Inside P e
  · have e1 : inn P e = P.BL (dd e) := if_pos hin
    have e2 : out P e = P.BR (dd e) := if_pos hin
    unfold Inside at hin
    constructor <;> (try rw [e1]) <;> (try rw [e2]) <;> omega
  · have e1 : inn P e = P.BR (dd e) := if_neg hin
    have e2 : out P e = P.BL (dd e) := if_neg hin
    unfold Inside at hin
    constructor <;> (try rw [e1]) <;> (try rw [e2]) <;> omega

end L32
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} (P : Partition I.T)

theorem own_eq (ω : Tuple I P) (j : Fin I.n) (t : ℕ) :
    ((toBlock P t).bind fun B => if j ∈ ω B then some (B, j) else none) =
      if h : t < P.len then (if j ∈ ω ⟨t, h⟩ then some (⟨t, h⟩, j) else none) else none := by
  unfold toBlock; split_ifs <;> simp_all

theorem atN_eq (ω : Tuple I P) (t : ℕ) (h : t < P.len) : atN ω t = ω ⟨t, h⟩ := by
  unfold atN; rw [dif_pos h]

theorem initSlot_snd (ω : Tuple I P) (j : Fin I.n) (σ : Slot I P) (h : initSlot P ω j = some σ) :
    σ.2 = j := by
  unfold initSlot at h
  simp only [own_eq] at h
  split_ifs at h <;> simp_all <;> (try (rcases h with h | h)) <;> simp_all

theorem initRow (ω : Tuple I P) (j : Fin I.n) :
    ∑ σ, initFrac P ω j σ = if (initSlot P ω j).isSome then 1 else 0 := by
  unfold initFrac
  cases h : initSlot P ω j with
  | none => simp
  | some σ => simp

theorem initSlot_isSome_local (ω : Tuple I P) (j : Fin I.n) (hl : P.IsLocal j) :
    (initSlot P ω j).isSome = true ↔ j ∈ atN ω (P.BL j) := by
  unfold initSlot atN
  simp only [own_eq, if_pos hl]
  split_ifs <;> simp_all

theorem initSlot_isSome_global (ω : Tuple I P) (j : Fin I.n) (hg : P.IsGlobal j) :
    (initSlot P ω j).isSome = true ↔ (j ∈ atN ω (P.BL j) ∨ j ∈ atN ω (P.BR j)) := by
  have hl : ¬ P.IsLocal j := hg
  unfold initSlot atN
  simp only [own_eq, if_neg hl]
  split_ifs <;> simp_all

end L32
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)

theorem y_nonneg (j : Fin I.n) (k : Fin P.len) : 0 ≤ s.y j k :=
  Finset.sum_nonneg fun C _ => s.x_nonneg k C

theorem yN_nonneg (j : Fin I.n) (t : ℕ) : 0 ≤ s.yN j t := by
  unfold ConfigSol.yN; split_ifs
  · exact y_nonneg s j _
  · exact le_refl 0

theorem yN_eq (j : Fin I.n) (t : ℕ) (h : t < P.len) : s.yN j t = s.y j ⟨t, h⟩ := by
  unfold ConfigSol.yN; rw [dif_pos h]

theorem yj_nonneg (j : Fin I.n) : 0 ≤ s.yj j := Finset.sum_nonneg fun k _ => y_nonneg s j k

theorem z_nonneg (j : Fin I.n) : 0 ≤ s.z j := Finset.sum_nonneg fun k _ => y_nonneg s j k

theorem z_le_yj (j : Fin I.n) : s.z j ≤ s.yj j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => y_nonneg s j k)

theorem F_nonneg : 0 ≤ s.F := Finset.sum_nonneg fun j _ => yj_nonneg s j

theorem Z_le_F : s.Z ≤ s.F := by
  unfold ConfigSol.Z ConfigSol.F
  calc ∑ j ∈ Finset.univ.filter P.IsGlobal, s.z j ≤ ∑ j ∈ Finset.univ.filter P.IsGlobal, s.yj j :=
        Finset.sum_le_sum fun j _ => z_le_yj s j
    _ ≤ ∑ j, s.yj j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => yj_nonneg s j)

theorem y_local_zero (j : Fin I.n) (hl : P.IsLocal j) (k : Fin P.len) (hk : (k : ℕ) ≠ P.BL j) :
    s.y j k = 0 := by
  unfold ConfigSol.y
  apply Finset.sum_eq_zero
  intro C hC
  rw [Finset.mem_filter] at hC
  have hel := ((Finset.mem_filter.1 hC.1).2).2.1 j hC.2
  rcases hel with ⟨_, h⟩ | ⟨hg, _⟩
  · exact absurd h hk
  · exact absurd hl hg

theorem yj_local (hI : I.Valid) (j : Fin I.n) (hl : P.IsLocal j) :
    s.yj j = s.y j ⟨P.BL j, BL_lt P hI j⟩ := by
  unfold ConfigSol.yj
  apply Finset.sum_eq_single
  · intro k _ hk
    apply y_local_zero s j hl k
    intro h; apply hk; exact Fin.ext h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem yj_global (hI : I.Valid) (j : Fin I.n) (hg : P.IsGlobal j) :
    s.yj j = s.a j + s.b j + s.z j := by
  unfold ConfigSol.yj ConfigSol.a ConfigSol.b ConfigSol.z
  rw [yN_eq s j _ (BL_lt P hI j), yN_eq s j _ (BR_lt P hI j)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin P.len => (k : ℕ) = P.BL j ∨ (k : ℕ) = P.BR j)]
  have hne : (⟨P.BL j, BL_lt P hI j⟩ : Fin P.len) ≠ ⟨P.BR j, BR_lt P hI j⟩ := by
    intro h; exact hg (congrArg Fin.val h)
  have h1 : Finset.univ.filter (fun k : Fin P.len => (k : ℕ) = P.BL j ∨ (k : ℕ) = P.BR j) =
      {⟨P.BL j, BL_lt P hI j⟩, ⟨P.BR j, BR_lt P hI j⟩} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    · rintro (h | h)
      · left; rw [h]
      · right; rw [h]
  rw [h1, Finset.sum_pair hne]
  have h2 : Finset.univ.filter (fun k : Fin P.len => ¬ ((k : ℕ) = P.BL j ∨ (k : ℕ) = P.BR j)) =
      Finset.univ.filter (fun k : Fin P.len => (k : ℕ) ≠ P.BL j ∧ (k : ℕ) ≠ P.BR j) := by
    ext k; simp [not_or]
  rw [h2]

theorem a_add_b_le (hI : I.Valid) (j : Fin I.n) (hg : P.IsGlobal j) : s.a j + s.b j + s.z j ≤ 1 := by
  rw [← yj_global s hI j hg]; exact s.job_le j


theorem eprod_init (hI : I.Valid) :
    s.Eprod (fun ω => ∑ j, ∑ σ, initFrac P ω j σ) = s.F - s.Z - s.W := by
  rw [eprod_sum]
  have hj : ∀ j, s.Eprod (fun ω => ∑ σ, initFrac P ω j σ) =
      s.yj j - (if P.IsGlobal j then s.z j + s.a j * s.b j else 0) := by
    intro j
    by_cases hg : P.IsGlobal j
    · have hl : ¬ P.IsLocal j := hg
      have hBL := BL_lt P hI j; have hBR := BR_lt P hI j
      have hne : (⟨P.BL j, hBL⟩ : Fin P.len) ≠ ⟨P.BR j, hBR⟩ := by
        intro h; exact hg (congrArg Fin.val h)
      let φ0 : Finset (Fin I.n) → ℝ := fun C => if j ∈ C then 0 else 1
      have hpt : ∀ ω ∈ outcomes P K, ∑ σ, initFrac P ω j σ =
          (fun _ => (1 : ℝ)) (ω ⟨P.BL j, hBL⟩) + (-1) * (φ0 (ω ⟨P.BL j, hBL⟩) * φ0 (ω ⟨P.BR j, hBR⟩)) := by
        intro ω _
        rw [initRow]
        have := initSlot_isSome_global P ω j hg
        rw [atN_eq P ω _ hBL, atN_eq P ω _ hBR] at this
        by_cases h1 : j ∈ ω ⟨P.BL j, hBL⟩ <;> by_cases h2 : j ∈ ω ⟨P.BR j, hBR⟩ <;>
          simp_all [φ0]
      rw [eprod_congr s _ _ hpt, eprod_add, eprod_const_mul,
        eprod_one_block s ⟨P.BL j, hBL⟩ (fun _ => (1 : ℝ)), eprod_two_blocks s _ _ hne,
        M_one]
      simp only [φ0, M_not_mem]
      rw [if_pos hg, yj_global s hI j hg]
      unfold ConfigSol.a ConfigSol.b; rw [yN_eq s j _ hBL, yN_eq s j _ hBR]; ring
    · have hl : P.IsLocal j := not_not.1 hg
      have hBL := BL_lt P hI j
      have hpt : ∀ ω ∈ outcomes P K, ∑ σ, initFrac P ω j σ =
          (fun C => if j ∈ C then (1 : ℝ) else 0) (ω ⟨P.BL j, hBL⟩) := by
        intro ω _
        rw [initRow]
        have := initSlot_isSome_local P ω j hl
        rw [atN_eq P ω _ hBL] at this
        by_cases h1 : j ∈ ω ⟨P.BL j, hBL⟩ <;> simp_all
      rw [eprod_congr s _ _ hpt, eprod_one_block s ⟨P.BL j, hBL⟩ (fun C => if j ∈ C then (1 : ℝ) else 0), M_mem, if_neg hg, yj_local s hI j hl]; ring
  rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_sub_distrib]
  unfold ConfigSol.F ConfigSol.Z ConfigSol.W
  rw [← Finset.sum_filter, Finset.sum_add_distrib]; ring

end L32
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)


def Ev (P : Partition I.T) (ω : Tuple I P) (e : Fin I.n × Fin I.n) : Prop :=
  P.AbsentBoth ω (rr e) ∧ dd e ∈ atN ω (P.BL (dd e)) ∧ dd e ∈ atN ω (P.BR (dd e))

theorem slot_exec (ω : Tuple I P) (hω : ω ∈ outcomes P K) (σ : Slot I P) (hmem : σ.2 ∈ ω σ.1) :
    ∃ (i : Fin I.m) (u : ℝ), s.slotExec ω σ = some (i, u) ∧ (P.lo σ.1 : ℝ) ≤ u ∧
      u + I.p σ.2 ≤ P.hi σ.1 ∧ (I.r σ.2 : ℝ) ≤ u ∧ u + I.p σ.2 ≤ I.d σ.2 := by
  have hC : ω σ.1 ∈ P.configs K σ.1 := Fintype.mem_piFinset.1 hω σ.1
  obtain ⟨hfeas, hsch, hexec⟩ := s.store_ok σ.1 (ω σ.1) hC
  have hs : (s.store σ.1 (ω σ.1) σ.2).isSome := by
    have : σ.2 ∈ scheduled (s.store σ.1 (ω σ.1)) := by rw [hsch]; exact hmem
    unfold scheduled at this; simpa using this
  obtain ⟨⟨i, u⟩, hv⟩ := Option.isSome_iff_exists.1 hs
  have hsl : s.slotExec ω σ = some (i, u) := by unfold ConfigSol.slotExec; rw [if_pos hmem, hv]
  obtain ⟨h1, h2⟩ := hexec σ.2 i u hv
  obtain ⟨h3, h4⟩ := hfeas.1 σ.2 i u hv
  exact ⟨i, u, hsl, h1, h2, h3, h4⟩

theorem jobs_distinct (X : Finset (Fin I.n × Fin I.n)) (hX : P.IsCrossCollection X)
    {e e' : Fin I.n × Fin I.n} (he : e ∈ X) (he' : e' ∈ X) (hne : e ≠ e') {u v : Fin I.n}
    (hu : u = e.1 ∨ u = e.2) (hv : v = e'.1 ∨ v = e'.2) : u ≠ v := by
  obtain ⟨h1, h2, h3, h4⟩ := hX.2 e he e' he' hne
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> assumption

theorem pointwise (hI : I.Valid) (X : Finset (Fin I.n × Fin I.n)) (hX : P.IsCrossCollection X)
    (ω : Tuple I P) (hω : ω ∈ outcomes P K) (f : Fin I.n → Slot I P → ℝ)
    (hint : ∀ j σ, f j σ ≠ 0 → P.IsInterior σ ∧ P.IsGlobal j)
    (hU : s.IsFracMatching ω (fun j σ => f j σ + initFrac P ω j σ)) :
    ∑ j, ∑ σ, f j σ + ∑ j, ∑ σ, initFrac P ω j σ +
      ∑ e ∈ X, (if Ev P ω e then 1 - ∑ σ, f (rr e) σ else 0) ≤ (s.Ax ω : ℝ) := by
  set g : Fin I.n → Slot I P → ℝ := fun j σ => f j σ + initFrac P ω j σ with hgdef
  set A := X.filter (Ev P ω) with hA
  have hAX : ∀ e ∈ A, e ∈ X := fun e he => (Finset.mem_filter.1 he).1
  have hAE : ∀ e ∈ A, Ev P ω e := fun e he => (Finset.mem_filter.1 he).2
  have hgeo : ∀ e ∈ A, GeoFacts P e := fun e he => geo P (hX.1 e (hAX e he)).2.2
  have hrrg : ∀ e ∈ X, P.IsGlobal (rr e) := by
    intro e he; rcases rr_mem e with h | h <;> rw [h]
    · exact (hX.1 e he).1
    · exact (hX.1 e he).2.1
  have hrd0 : ∀ e ∈ X, rr e ≠ dd e := by
    intro e he h
    have := cross_rd P (hX.1 e he).2.2
    rw [h] at this; exact cross_irrefl P _ this
  have hmem_inn : ∀ e ∈ A, ∀ σ : Slot I P, (σ.1 : ℕ) = inn P e ∨ (σ.1 : ℕ) = out P e →
      dd e ∈ ω σ.1 := by
    intro e he σ hσ
    have hev := hAE e he
    have hlt : (σ.1 : ℕ) < P.len := σ.1.isLt
    have key : dd e ∈ atN ω σ.1 := by
      rcases hσ with h | h
      · rcases (hgeo e he).inn_mem with h' | h' <;> rw [h, h']
        · exact hev.2.1
        · exact hev.2.2
      · rcases (hgeo e he).out_mem with h' | h' <;> rw [h, h']
        · exact hev.2.1
        · exact hev.2.2
    rwa [atN_eq P ω _ hlt] at key
  have hlen : ∀ e ∈ A, P.BL (dd e) < P.len ∧ P.BR (dd e) < P.len :=
    fun e _ => ⟨BL_lt P hI _, BR_lt P hI _⟩
  obtain ⟨h, hh, hval⟩ := exchange s ω g hU A rr dd (inn P) (out P)
    (by
      intro e he e' he' heq
      by_contra hne
      exact jobs_distinct X hX (hAX e he) (hAX e' he') hne (rr_mem e) (rr_mem e') heq)
    (by
      intro e he e' he' heq
      by_contra hne
      exact jobs_distinct X hX (hAX e he) (hAX e' he') hne (dd_mem e) (dd_mem e') heq)
    (by
      intro e he e' he'
      by_cases hne : e = e'
      · rw [← hne]; exact hrd0 e (hAX e he)
      · exact jobs_distinct X hX (hAX e he) (hAX e' he') hne (rr_mem e) (dd_mem e'))
    (by
      intro e he; rcases (hgeo e he).inn_mem with h' | h' <;> rw [h']
      · exact (hlen e he).1
      · exact (hlen e he).2)
    (by
      intro e he; rcases (hgeo e he).out_mem with h' | h' <;> rw [h']
      · exact (hlen e he).1
      · exact (hlen e he).2)
    (fun e he => (hgeo e he).io)
    (by
      intro e he σ h1 h2
      have hm := hmem_inn e he σ (Or.inl h1)
      rw [← h2] at hm
      obtain ⟨i, u, hsl, hlo, hhi, -, -⟩ := slot_exec s ω hω σ hm
      have hw := window_of_between P (rr e) σ.1 (by rw [h1]; exact (hgeo e he).inn_lo)
        (by rw [h1]; exact (hgeo e he).inn_hi)
      have hp : (I.p (rr e) : ℝ) ≤ I.p (dd e) := by exact_mod_cast p_rd e
      refine ⟨i, u, hsl, ?_⟩
      rw [h2] at hhi
      have hr : (I.r (rr e) : ℝ) ≤ P.lo σ.1 := by exact_mod_cast hw.1
      have hd : (P.hi σ.1 : ℝ) ≤ I.d (rr e) := by exact_mod_cast hw.2
      rw [max_eq_right (by linarith), h2]
      exact le_min (by linarith) (by linarith))
    (by
      intro e he σ h1 h2
      have hm := hmem_inn e he σ (Or.inr h1)
      rw [← h2] at hm
      obtain ⟨i, u, hsl, -, -, hr, hd⟩ := slot_exec s ω hω σ hm
      refine ⟨i, u, hsl, ?_⟩
      rw [h2] at hr hd
      rw [max_eq_right hr, h2]
      exact le_min hd (le_refl _))
    (by
      intro e he j σ hσ2 hσ1 hj
      simp only [hgdef]
      have hf : f j σ = 0 := by
        by_contra hne
        have := (hint j σ hne).1
        unfold Partition.IsInterior at this
        rw [hσ2] at this
        rcases hσ1 with h' | h'
        · rcases (hgeo e he).inn_mem with h'' | h'' <;> rw [h', h''] at this <;> simp at this
        · rcases (hgeo e he).out_mem with h'' | h'' <;> rw [h', h''] at this <;> simp at this
      have hi : initFrac P ω j σ = 0 := by
        unfold initFrac
        rw [if_neg]
        intro hs
        exact hj ((initSlot_snd P ω j σ hs).symm.trans hσ2)
      rw [hf, hi, add_zero])
  have hrow_r : ∀ e ∈ A, ∑ σ, g (rr e) σ = ∑ σ, f (rr e) σ := by
    intro e he
    simp only [hgdef, Finset.sum_add_distrib]
    rw [initRow]
    have hns : (initSlot P ω (rr e)).isSome = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      rw [initSlot_isSome_global P ω _ (hrrg e (hAX e he))] at hc
      rcases hc with hc | hc
      · exact (hAE e he).1.1 hc
      · exact (hAE e he).1.2 hc
    rw [hns]; simp
  have hrow_d : ∀ e ∈ A, ∑ σ, g (dd e) σ ≤ 1 := fun e _ => hU.2.2.1 (dd e)
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ := L32Int.frac_le_matching (s.Compat ω) h hh.1 hh.2.1 hh.2.2.1
    hh.2.2.2
  have hMm : s.IsMatching ω M := ⟨hM1, hM2, hM3⟩
  have hAx : (M.card : ℝ) ≤ s.Ax ω := by
    have : M.card ≤ s.Ax ω := Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hMm⟩)
    exact_mod_cast this
  have hsum : ∑ e ∈ X, (if Ev P ω e then 1 - ∑ σ, f (rr e) σ else 0) =
      ∑ e ∈ A, (1 - ∑ σ, f (rr e) σ) := by rw [hA, Finset.sum_filter]
  have hg_split : ∑ j, ∑ σ, g j σ = ∑ j, ∑ σ, f j σ + ∑ j, ∑ σ, initFrac P ω j σ := by
    simp only [hgdef, Finset.sum_add_distrib]
  have hle : ∑ e ∈ A, (∑ σ, g (rr e) σ + ∑ σ, g (dd e) σ) ≤
      ∑ e ∈ A, (∑ σ, f (rr e) σ + 1) :=
    Finset.sum_le_sum fun e he => by rw [hrow_r e he]; linarith [hrow_d e he]
  have hA1 : ∑ e ∈ A, (∑ σ, f (rr e) σ + 1) = ∑ e ∈ A, ∑ σ, f (rr e) σ + A.card := by
    rw [Finset.sum_add_distrib]; simp
  have hA2 : ∑ e ∈ A, (1 - ∑ σ, f (rr e) σ) = A.card - ∑ e ∈ A, ∑ σ, f (rr e) σ := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hsum, hA2, ← hg_split]
  linarith

end L32
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L32

variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)

theorem gain_alg (a b z ad bd : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (habz : a + b + z ≤ 1)
    (had : 0 ≤ ad) (hbd : 0 ≤ bd) :
    (a * b) * (ad * bd) ≤
      (1 - (if (1 - a) * (1 - b) = 0 then 0 else z / ((1 - a) * (1 - b)))) *
        ((1 - a) * (1 - b) * ad * bd) := by
  have hab : 0 ≤ ad * bd := mul_nonneg had hbd
  split_ifs with hD
  · rw [hD]
    rcases mul_eq_zero.1 hD with h | h
    · have : b = 0 := by linarith
      rw [this]; simp
    · have : a = 0 := by linarith
      rw [this]; simp
  · have e : (1 - z / ((1 - a) * (1 - b))) * ((1 - a) * (1 - b) * ad * bd) =
        ((1 - a) * (1 - b) - z) * (ad * bd) := by
      have e2 : (1 - a) * (1 - b) * (z / ((1 - a) * (1 - b))) = z := mul_div_cancel₀ z hD
      linear_combination (-(ad * bd)) * e2
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hab
    nlinarith

theorem eprod_ev (hI : I.Valid) (e : Fin I.n × Fin I.n) (he : P.Cross e.1 e.2) :
    s.Eprod (fun ω => if Ev P ω e then (1 : ℝ) else 0) =
      (1 - s.a (rr e)) * (1 - s.b (rr e)) * s.a (dd e) * s.b (dd e) := by
  have g := geo P he
  have l1 := BL_lt P hI (rr e); have l2 := BR_lt P hI (rr e)
  have l3 := BL_lt P hI (dd e); have l4 := BR_lt P hI (dd e)
  let B1 : Fin P.len := ⟨_, l1⟩
  let B2 : Fin P.len := ⟨_, l2⟩
  let B3 : Fin P.len := ⟨_, l3⟩
  let B4 : Fin P.len := ⟨_, l4⟩
  have ne : ∀ {x y : ℕ} (hx : x < P.len) (hy : y < P.len), x ≠ y →
      (⟨x, hx⟩ : Fin P.len) ≠ ⟨y, hy⟩ := fun _ _ h h' => h (congrArg Fin.val h')
  let φn : Finset (Fin I.n) → ℝ := fun C => if rr e ∈ C then 0 else 1
  let φm : Finset (Fin I.n) → ℝ := fun C => if dd e ∈ C then 1 else 0
  have hpt : ∀ ω ∈ outcomes P K, (if Ev P ω e then (1 : ℝ) else 0) =
      φn (ω B1) * φn (ω B2) * φm (ω B3) * φm (ω B4) := by
    intro ω _
    unfold Ev Partition.AbsentBoth
    rw [atN_eq P ω _ l1, atN_eq P ω _ l2, atN_eq P ω _ l3, atN_eq P ω _ l4]
    by_cases h1 : rr e ∈ ω B1 <;> by_cases h2 : rr e ∈ ω B2 <;> by_cases h3 : dd e ∈ ω B3 <;>
      by_cases h4 : dd e ∈ ω B4 <;> simp_all [φn, φm, B1, B2, B3, B4]
  rw [eprod_congr s _ _ hpt, eprod_four_blocks s B1 B2 B3 B4 (ne _ _ g.d1) (ne _ _ g.d2)
    (ne _ _ g.d3) (ne _ _ g.d4) (ne _ _ g.d5) (ne _ _ g.d6)]
  simp only [φn, φm, M_not_mem, M_mem]
  unfold ConfigSol.a ConfigSol.b
  rw [yN_eq s _ _ l1, yN_eq s _ _ l2, yN_eq s _ _ l3, yN_eq s _ _ l4]

theorem gain_bound (hI : I.Valid) (X : Finset (Fin I.n × Fin I.n)) (hX : P.IsCrossCollection X)
    (e : Fin I.n × Fin I.n) (he : e ∈ X) (f : Tuple I P → Fin I.n → Slot I P → ℝ)
    (hbd : ∀ ω ∈ outcomes P K, ∀ j, P.IsGlobal j →
          ∑ σ, f ω j σ ≤ (if s.Dabs j = 0 then 0 else s.z j / s.Dabs j) *
            (if P.AbsentBoth ω j then 1 else 0)) :
    (s.a e.1 * s.b e.1) * (s.a e.2 * s.b e.2) ≤
      s.Eprod (fun ω => if Ev P ω e then 1 - ∑ σ, f ω (rr e) σ else 0) := by
  have hc := (hX.1 e he).2.2
  have hrg : P.IsGlobal (rr e) := by
    rcases rr_mem e with h | h <;> rw [h]
    · exact (hX.1 e he).1
    · exact (hX.1 e he).2.1
  have hdg : P.IsGlobal (dd e) := by
    rcases dd_mem e with h | h <;> rw [h]
    · exact (hX.1 e he).1
    · exact (hX.1 e he).2.1
  set c := (if s.Dabs (rr e) = 0 then 0 else s.z (rr e) / s.Dabs (rr e)) with hcdef
  have hmono : s.Eprod (fun ω => (1 - c) * (if Ev P ω e then (1 : ℝ) else 0)) ≤
      s.Eprod (fun ω => if Ev P ω e then 1 - ∑ σ, f ω (rr e) σ else 0) := by
    apply eprod_mono; intro ω hω
    by_cases hev : Ev P ω e
    · rw [if_pos hev, if_pos hev, mul_one]
      have := hbd ω hω (rr e) hrg
      rw [if_pos hev.1, mul_one] at this
      linarith
    · rw [if_neg hev, if_neg hev, mul_zero]
  refine le_trans ?_ hmono
  rw [eprod_const_mul, eprod_ev s hI e hc]
  have h1 := rd_prod (fun j => s.a j * s.b j) e
  rw [h1]
  have hrz := a_add_b_le s hI (rr e) hrg
  have := gain_alg (s.a (rr e)) (s.b (rr e)) (s.z (rr e)) (s.a (dd e)) (s.b (dd e))
    (yN_nonneg s _ _) (yN_nonneg s _ _) (z_nonneg s _) hrz (yN_nonneg s _ _) (yN_nonneg s _ _)
  rw [hcdef]; unfold ConfigSol.Dabs
  linarith

end L32
end CoordBoundaries.Throughput

open CoordBoundaries.Throughput CoordBoundaries.Throughput.L32 in
theorem solution {I : Instance} (hI : I.Valid) {P : Partition I.T} {K Δ q : ℕ}
    (hq : 100 ≤ q) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (s : ConfigSol I P K)
    (hD₁ : s.DenseBlocks Δ q) (hD₂ : s.DenseSuper q)
    (X : Finset (Fin I.n × Fin I.n)) (hX : P.IsCrossCollection X) :
    s.F - s.W + (∑ e ∈ X, (s.a e.1 * s.b e.1) * (s.a e.2 * s.b e.2)) - 8 * eta q * s.F ≤
      s.Eprod (fun ω => (s.Ax ω : ℝ)) := by
  obtain ⟨f, hf, hEf⟩ := lemma_3_1 hI hq hK hΔ s hD₁ hD₂
  have hpt : ∀ ω ∈ outcomes P K,
      ∑ j, ∑ σ, f ω j σ + ∑ j, ∑ σ, initFrac P ω j σ +
        ∑ e ∈ X, (if Ev P ω e then 1 - ∑ σ, f ω (rr e) σ else 0) ≤ (s.Ax ω : ℝ) :=
    fun ω hω => pointwise s hI X hX ω hω (f ω) (hf ω hω).2.1 (hf ω hω).2.2.2
  have hE := eprod_mono s _ _ hpt
  rw [eprod_add, eprod_add, eprod_init s hI, eprod_sum s X] at hE
  have hgain : ∑ e ∈ X, (s.a e.1 * s.b e.1) * (s.a e.2 * s.b e.2) ≤
      ∑ e ∈ X, s.Eprod (fun ω => if Ev P ω e then 1 - ∑ σ, f ω (rr e) σ else 0) :=
    Finset.sum_le_sum fun e he => gain_bound s hI X hX e he f (fun ω hω => (hf ω hω).2.2.1)
  have hZF := Z_le_F s
  have hF0 := F_nonneg s
  have hZ0 : 0 ≤ s.Z := Finset.sum_nonneg fun j _ => z_nonneg s j
  set t := eta q with ht
  have ht0 : 0 < t := by rw [ht]; unfold eta; positivity
  have ht1 : t ≤ 1 / 100 := by
    rw [ht]; unfold eta
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hDS : (K : ℝ) * P.numSuper / t ^ 8 ≤ s.F := hD₂
  have hKS : 5 * (K : ℝ) * P.numSuper / t ^ 6 = 5 * ((K : ℝ) * P.numSuper / t ^ 8) * t ^ 2 := by
    field_simp
  have herr : 5 * (K : ℝ) * P.numSuper / t ^ 6 ≤ 2 * t * s.F := by
    rw [hKS]
    have h0 : 0 ≤ (K : ℝ) * P.numSuper / t ^ 8 := by positivity
    have : 5 * ((K : ℝ) * P.numSuper / t ^ 8) * t ^ 2 ≤ 5 * s.F * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right hDS (sq_nonneg t)
      nlinarith
    have h2 : 5 * s.F * t ^ 2 ≤ 2 * t * s.F := by
      have : 5 * t ≤ 2 := by linarith
      nlinarith [mul_nonneg hF0 ht0.le]
    linarith
  have h6 : 6 * t * s.Z ≤ 6 * t * s.F := by nlinarith
  linarith


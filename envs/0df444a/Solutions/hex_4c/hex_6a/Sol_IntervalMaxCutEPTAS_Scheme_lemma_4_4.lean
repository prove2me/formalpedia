-- Prove2me | solution 1 for IntervalMaxCutEPTAS.Scheme.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:22:33.396645+00:00
-- url     : https://prove2.me/submissions/20b1772a-f0ce-4fdd-b393-1ad9fb0cc157

import Mathlib
import Definitions.hex_ac.hex_ec.Def_IntervalMaxCutEPTAS_Scheme_Rank
import Definitions.hex_22.hex_cb.Def_IntervalMaxCutEPTAS_Scheme_Hierarchy

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

def owner : Fin n ⊕ Fin n → Fin n := Sum.elim id id

theorem card_filter_sum' (p : Fin n ⊕ Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter (fun u => p (Sum.inl u))).card +
      (Finset.univ.filter (fun u => p (Sum.inr u))).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

theorem rank_surj (ρ : RankRep n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    ∃ a, ρ.ends a = k := by
  have hsub : Finset.univ.image ρ.ends ⊆ Finset.Icc 1 (2 * n) := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    have := ρ.range a
    simp only [Finset.mem_Icc]; exact ⟨this.1, this.2⟩
  have hcard : (Finset.Icc 1 (2 * n)).card ≤ (Finset.univ.image ρ.ends).card := by
    have hinj : Function.Injective ρ.ends := ρ.inj
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Nat.card_Icc]; omega
  have := Finset.eq_of_subset_of_card_le hsub hcard
  have hk : k ∈ Finset.Icc 1 (2 * n) := Finset.mem_Icc.2 ⟨hk1, hk2⟩
  rw [← this] at hk
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hk
  exact ⟨a, ha⟩

theorem len_le_deg (ρ : RankRep n) (v : Fin n) : ρ.r v - ρ.l v ≤ 2 * ρ.graph.degree v + 1 := by
  set E := Finset.univ.filter (fun a => ρ.l v < ρ.ends a ∧ ρ.ends a < ρ.r v) with hE
  have h1 : ρ.r v - ρ.l v - 1 ≤ E.card := by
    have hsub : Finset.Ioo (ρ.l v) (ρ.r v) ⊆ E.image ρ.ends := by
      intro k hk
      rw [Finset.mem_Ioo] at hk
      have hl := ρ.range (Sum.inl v)
      have hr := ρ.range (Sum.inr v)
      simp only [RankRep.ends, endsOf, Sum.elim_inl, Sum.elim_inr] at hl hr
      obtain ⟨a, ha⟩ := rank_surj ρ k (by omega) (by omega)
      exact Finset.mem_image.2 ⟨a, by simp [hE, ha, hk], ha⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at this
    exact this.trans Finset.card_image_le
  have h2 : E ⊆ Finset.univ.filter (fun a => ρ.graph.Adj v (owner a)) := by
    intro a ha
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hlt := ρ.lt
    rcases a with u | u
    · simp only [RankRep.ends, endsOf, Sum.elim_inl] at ha
      have := hlt u
      refine ⟨fun h => ?_, ?_⟩
      · simp only [owner, Sum.elim_inl, id] at h; subst h; omega
      · simp only [owner, Sum.elim_inl, id, RankRep.toRep, max_le_iff, le_min_iff]
        have := hlt v
        omega
    · simp only [RankRep.ends, endsOf, Sum.elim_inr] at ha
      have := hlt u
      refine ⟨fun h => ?_, ?_⟩
      · simp only [owner, Sum.elim_inr, id] at h; subst h; omega
      · simp only [owner, Sum.elim_inr, id, RankRep.toRep, max_le_iff, le_min_iff]
        have := hlt v
        omega
  have h3 : (Finset.univ.filter (fun a => ρ.graph.Adj v (owner a))).card =
      2 * ρ.graph.degree v := by
    rw [card_filter_sum']
    simp only [owner, Sum.elim_inl, Sum.elim_inr, id]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [two_mul]
    congr 1 <;> congr 1 <;> ext <;> simp
  have := Finset.card_le_card h2
  omega

theorem lemma_4_1_core (ρ : RankRep n) :
    (∀ v, ρ.r v - ρ.l v ≤ 2 * ρ.graph.degree v + 1) ∧
    (∀ v, 2 ≤ ρ.r v - ρ.l v → 1 ≤ ρ.graph.degree v ∧ ρ.r v - ρ.l v ≤ 3 * ρ.graph.degree v) ∧
    ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ ρ.r v - ρ.l v), (ρ.r v - ρ.l v) ≤
      6 * ρ.graph.edgeFinset.card := by
  have h1 := len_le_deg ρ
  have h2 : ∀ v, 2 ≤ ρ.r v - ρ.l v → 1 ≤ ρ.graph.degree v ∧
      ρ.r v - ρ.l v ≤ 3 * ρ.graph.degree v := by
    intro v hv; have := h1 v; omega
  refine ⟨h1, h2, ?_⟩
  calc ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ ρ.r v - ρ.l v), (ρ.r v - ρ.l v)
      ≤ ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ ρ.r v - ρ.l v), 3 * ρ.graph.degree v :=
        Finset.sum_le_sum (fun v hv => (h2 v (Finset.mem_filter.1 hv).2).2)
    _ ≤ ∑ v, 3 * ρ.graph.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 6 * ρ.graph.edgeFinset.card := by
        rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]; ring

end IntervalMaxCutEPTAS.MA

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

def kM (n : ℕ) : ℕ := Nat.clog 2 (2 * n + 1)

theorem bigM_eq (n : ℕ) : bigM n = 2 ^ kM n := rfl

theorem bigM_ge (n : ℕ) : 2 * n + 1 ≤ bigM n := Nat.le_pow_clog (by norm_num) _

theorem four_bigM (n : ℕ) : 4 * bigM n = 2 ^ (kM n + 2) := by
  rw [bigM_eq, pow_add]; ring

theorem rankLen_pos (P : Setup n) (v : Fin n) : 1 ≤ rankLen P v := by
  unfold rankLen; have := P.ρ.lt v; omega

theorem scale_le (P : Setup n) (v : Fin n) : scale P v ≤ rankLen P v :=
  Nat.pow_log_le_self 2 (by have := rankLen_pos P v; omega)

theorem lt_two_scale (P : Setup n) (v : Fin n) : rankLen P v < 2 * scale P v := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (rankLen P v)
  unfold scale; rw [pow_succ] at this; linarith

theorem homeLen_pow (P : Setup n) (v : Fin n) :
    ∃ e, homeLen P v = 2 ^ e ∧ e ≤ kM n + 2 := by
  unfold homeLen scale
  rw [four_bigM, ← pow_add]
  rcases le_total (kM n + 2) (Nat.log 2 (rankLen P v) + P.b) with h | h
  · refine ⟨kM n + 2, ?_, le_rfl⟩
    rw [min_eq_left (Nat.pow_le_pow_right (by norm_num) h)]
  · refine ⟨Nat.log 2 (rankLen P v) + P.b, ?_, h⟩
    rw [min_eq_right (Nat.pow_le_pow_right (by norm_num) h)]

theorem homeLen_le (P : Setup n) (v : Fin n) : homeLen P v ≤ 4 * bigM n := min_le_left _ _

theorem cellLen_eq_pow (C e : ℕ) (_hC : 1 ≤ C) (he : e ≤ kM n + 2) :
    cellLen n C = 2 ^ e ↔ cellDepth C = kM n + 2 - e := by
  unfold cellLen
  rw [four_bigM]
  constructor
  · intro h
    by_cases hd : cellDepth C ≤ kM n + 2
    · rw [Nat.pow_div hd (by norm_num)] at h
      have := Nat.pow_right_injective (le_refl 2) h
      omega
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at h
      exact absurd h.symm (by positivity)
  · intro h
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega

theorem cellDepth_eq (d j : ℕ) (hj : j < 2 ^ d) : cellDepth (2 ^ d + j) = d := by
  unfold cellDepth
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  constructor
  · omega
  · rw [pow_succ]; omega

theorem exists_cell_iff (e : ℕ) (he : e ≤ kM n + 2) (x L : ℤ) (hx0 : 0 < x)
    (hx1 : x < 4 * bigM n) (hL : 0 ≤ L) :
    (∃ C, IsCell n C ∧ cellLen n C = 2 ^ e ∧
        CellContains n C (x - 2 * bigM n) (x - 2 * bigM n + L)) ↔
      (x % (2 ^ e : ℕ) ≠ 0 ∧ x % (2 ^ e : ℕ) + L < (2 ^ e : ℕ)) := by
  set D : ℕ := 2 ^ e with hD
  set d := kM n + 2 - e with hd
  have hDpos : (0 : ℤ) < D := by positivity
  have h4M : (4 * bigM n : ℤ) = (2 ^ d : ℕ) * D := by
    rw [hD, ← Nat.cast_mul, ← pow_add]
    have := four_bigM n
    have e1 : d + e = kM n + 2 := by omega
    rw [e1]; exact_mod_cast this
  constructor
  · rintro ⟨C, ⟨hC1, hC2⟩, hlen, hlo, hhi⟩
    unfold cellHi at hhi
    unfold cellLo at hlo hhi
    rw [hlen] at hlo hhi
    set j : ℕ := C - 2 ^ cellDepth C
    have hj : (j : ℤ) * D < x := by linarith
    have hj2 : x + L < (j : ℤ) * D + D := by linarith
    set r := x - j * D with hr
    have hr0 : 0 < r := by linarith
    have hr1 : r + L < D := by linarith
    have hmod : x % (D : ℤ) = r := by
      have : x = r + D * j := by rw [hr]; ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    rw [hmod]; exact ⟨hr0.ne', hr1⟩
  · rintro ⟨h0, h1⟩
    have hq0 : 0 ≤ x / D := Int.ediv_nonneg hx0.le hDpos.le
    have hmd := Int.emod_add_ediv_mul x D
    have hr0 : 0 ≤ x % D := Int.emod_nonneg _ hDpos.ne'
    have hrD : x % D < D := Int.emod_lt_of_pos _ hDpos
    have hq1 : x / D < (2 ^ d : ℕ) := by
      by_contra hc
      push Not at hc
      have : (2 ^ d : ℕ) * (D : ℤ) ≤ D * (x / D) := by nlinarith
      linarith
    set j : ℕ := (x / D).toNat with hjdef
    have hjz : (j : ℤ) = x / D := Int.toNat_of_nonneg hq0
    have hj : j < 2 ^ d := by have := hq1; rw [← hjz] at this; exact_mod_cast this
    have hdep := cellDepth_eq d j hj
    have hlen := (cellLen_eq_pow (2 ^ d + j) e (by have := Nat.one_le_two_pow (n := d); omega) he).2 hdep
    have hlo : cellLo n (2 ^ d + j) = -2 * (bigM n : ℤ) + (j : ℤ) * D := by
      unfold cellLo; rw [hdep, hlen]; simp only [Nat.add_sub_cancel_left, hD]
    have hrpos : 0 < x % D := lt_of_le_of_ne hr0 (Ne.symm h0)
    refine ⟨2 ^ d + j, ⟨by have := Nat.one_le_two_pow (n := d); omega, ?_⟩, hlen, ?_, ?_⟩
    · have : 2 ^ d + j < 2 ^ (d + 1) := by rw [pow_succ]; omega
      have h2 : 2 ^ (d + 1) ≤ 8 * bigM n := by
        rw [bigM_eq, show 8 * 2 ^ kM n = 2 ^ (kM n + 3) by rw [pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [hlo, hjz]; linarith
    · unfold cellHi; rw [hlo, hlen, hjz]; linarith

theorem rejected_iff_core (S : Setup n) (hθ : S.θ < 2 * bigM n) (v : Fin n) :
    Rejected S v ↔ homeLen S v < 4 * bigM n ∧
      (((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) = 0 ∨
        (homeLen S v : ℤ) ≤ ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) +
          rankLen S v) := by
  obtain ⟨e, hDe, he⟩ := homeLen_pow S v
  have hl := S.ρ.range (Sum.inl v)
  have hr := S.ρ.range (Sum.inr v)
  simp only [endsOf, Sum.elim_inl, Sum.elim_inr] at hl hr
  have hlt := S.ρ.lt v
  have hM := bigM_ge n
  have hsr : sr S v = sl S v + (rankLen S v : ℤ) := by
    unfold sr sl rankLen; push_cast [hlt.le]; ring
  have key := exists_cell_iff (n := n) e he ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) (rankLen S v)
    (by omega) (by omega) (by positivity)
  have hsl : sl S v = ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) - 2 * bigM n := by unfold sl; ring
  unfold Rejected
  rw [hDe, hsr, hsl, key]
  obtain ⟨a', ha'⟩ : ∃ a', a' = (S.ρ.l v : ℤ) - S.θ + 2 * bigM n := ⟨_, rfl⟩
  rw [← ha']
  constructor
  · intro h
    push Not at h
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le (show 2 ^ e ≤ 4 * bigM n from hDe ▸ homeLen_le S v) with h' | h'
      · exact h'
      · exfalso
        have hh : ((2 ^ e : ℕ) : ℤ) = 4 * (bigM n : ℤ) := by rw [h']; push_cast; ring
        have hmod : a' % ((2 ^ e : ℕ) : ℤ) = a' := by
          rw [hh]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have h2 := h (by rw [hmod]; omega)
        rw [hmod, hh] at h2
        have hrl : (rankLen S v : ℤ) = (S.ρ.r v : ℤ) - S.ρ.l v := by
          unfold rankLen; push_cast [hlt.le]; ring
        rw [hrl] at h2
        omega
    · by_cases h0 : a' % ((2 ^ e : ℕ) : ℤ) = 0
      · exact Or.inl h0
      · exact Or.inr (h h0)
  · rintro ⟨_, h⟩ ⟨h1, h2⟩
    rcases h with h | h
    · exact h1 h
    · linarith

theorem sum_periodic (D : ℕ) (g : ℕ → ℕ) (hg : ∀ i x, g (i * D + x) = g x) (c : ℕ) :
    ∑ θ ∈ Finset.range (c * D), g θ = c * ∑ t ∈ Finset.range D, g t := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show (c + 1) * D = c * D + D by ring, Finset.sum_range_add, ih]
    simp only [hg]
    ring

theorem res_count (D L : ℕ) (hD : 0 < D) (a z : ℤ) :
    ((Finset.range D).filter (fun t : ℕ => (a - t + z) % (D : ℤ) = 0 ∨
      (D : ℤ) ≤ (a - t + z) % (D : ℤ) + L)).card ≤ L + 1 := by
  set F := (Finset.range D).filter (fun t : ℕ => (a - t + z) % (D : ℤ) = 0 ∨
      (D : ℤ) ≤ (a - t + z) % (D : ℤ) + L)
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hinj : Set.InjOn (fun t : ℕ => (a - t + z) % (D : ℤ)) F := by
    intro t1 ht1 t2 ht2 h
    have ht1' : t1 < D := Finset.mem_range.1 (Finset.mem_filter.1 ht1).1
    have ht2' : t2 < D := Finset.mem_range.1 (Finset.mem_filter.1 ht2).1
    simp only at h
    have h1 : (t1 : ℤ) % D = (t2 : ℤ) % D := by
      have hm : (a + z) + -(t1 : ℤ) ≡ (a + z) + -(t2 : ℤ) [ZMOD D] := by
        have e1 : (a + z) + -(t1 : ℤ) = a - t1 + z := by ring
        have e2 : (a + z) + -(t2 : ℤ) = a - t2 + z := by ring
        rw [e1, e2]; exact h
      have := Int.ModEq.neg (Int.ModEq.add_left_cancel' (a + z) hm)
      simpa [Int.ModEq] using this
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht1'),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht2')] at h1
    exact_mod_cast h1
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : F.image (fun t : ℕ => (a - t + z) % (D : ℤ)) ⊆
      insert 0 (Finset.Ico ((D : ℤ) - L) D) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    simp only [F, Finset.mem_filter] at ht
    rcases ht.2 with h | h
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_Ico.2 ⟨by linarith, Int.emod_lt_of_pos _ hDz⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  rw [Int.card_Ico]; omega

open Classical in
theorem bad_count (ρ : RankRep n) (b : ℕ) (v : Fin n) :
    2 ^ b * ((Finset.range (2 * bigM n)).filter
      (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card ≤ 4 * bigM n := by
  set P0 : Setup n := ⟨ρ, b, 0⟩
  obtain ⟨e, hDe, he⟩ := homeLen_pow P0 v
  obtain ⟨D, hD⟩ : ∃ D, homeLen P0 v = D := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, rankLen P0 v = L := ⟨_, rfl⟩
  have hDle : D ≤ 4 * bigM n := hD ▸ homeLen_le P0 v
  rw [hD] at hDe
  have hind : ∀ θ, homeLen (⟨ρ, b, θ⟩ : Setup n) v = D := fun θ => hD
  have hindL : ∀ θ, rankLen (⟨ρ, b, θ⟩ : Setup n) v = L := fun θ => hL
  rcases lt_or_eq_of_le hDle with hlt | heq
  · have hDs : D = scale P0 v * 2 ^ b := by
      have : homeLen P0 v = min (4 * bigM n) (scale P0 v * 2 ^ b) := rfl
      rw [hD] at this; rw [this] at hlt ⊢; exact min_eq_right (by omega)
    have he1 : e ≤ kM n + 1 := by
      by_contra hc
      have : e = kM n + 2 := by omega
      rw [hDe, this, ← four_bigM] at hlt; omega
    have hdvd : D * 2 ^ (kM n + 1 - e) = 2 * bigM n := by
      rw [hDe, ← pow_add, bigM_eq, show e + (kM n + 1 - e) = kM n + 1 by omega, pow_succ]
      ring
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ (kM n + 1 - e) = c := ⟨_, rfl⟩
    rw [hc] at hdvd
    have hDpos : 0 < D := by rw [hDe]; positivity
    let bad : ℕ → Prop := fun t => ((ρ.l v : ℤ) - t + 2 * bigM n) % (D : ℤ) = 0 ∨
      (D : ℤ) ≤ ((ρ.l v : ℤ) - t + 2 * bigM n) % (D : ℤ) + L
    have hsub : (Finset.range (2 * bigM n)).filter (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v) ⊆
        (Finset.range (c * D)).filter bad := by
      intro θ hθ
      simp only [Finset.mem_filter, Finset.mem_range] at hθ ⊢
      have := (rejected_iff_core (⟨ρ, b, θ⟩ : Setup n) hθ.1 v).1 hθ.2
      rw [hind θ, hindL θ] at this
      refine ⟨by rw [mul_comm, hdvd]; exact hθ.1, ?_⟩
      exact this.2
    have hper : ∀ i t, (if bad (i * D + t) then 1 else 0) = (if bad t then 1 else 0) := by
      intro i t
      have : ((ρ.l v : ℤ) - ((i * D + t : ℕ) : ℤ) + 2 * bigM n) % (D : ℤ) =
          ((ρ.l v : ℤ) - (t : ℤ) + 2 * bigM n) % (D : ℤ) := by
        rw [show ((ρ.l v : ℤ) - ((i * D + t : ℕ) : ℤ) + 2 * bigM n) =
          ((ρ.l v : ℤ) - (t : ℤ) + 2 * bigM n) + (D : ℤ) * (-(i : ℤ)) by push_cast; ring]
        exact Int.add_mul_emod_self_left _ _ _
      simp only [bad, this]
    have hcount : ((Finset.range (c * D)).filter bad).card =
        c * ((Finset.range D).filter bad).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact sum_periodic D _ hper c
    have hres : ((Finset.range D).filter bad).card ≤ L + 1 :=
      res_count D L hDpos (ρ.l v) (2 * bigM n)
    have hL2 : L + 1 ≤ 2 * scale P0 v := hL ▸ lt_two_scale P0 v
    calc 2 ^ b * ((Finset.range (2 * bigM n)).filter
          (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card
        ≤ 2 ^ b * (c * (L + 1)) := by
          gcongr
          exact (Finset.card_le_card hsub).trans (hcount ▸ Nat.mul_le_mul_left c hres)
      _ ≤ 2 ^ b * (c * (2 * scale P0 v)) := by gcongr
      _ = 2 * (D * c) := by rw [hDs]; ring
      _ = 4 * bigM n := by rw [hdvd]; ring
  · have : (Finset.range (2 * bigM n)).filter (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro θ hθ hrej
      have := (rejected_iff_core (⟨ρ, b, θ⟩ : Setup n) (Finset.mem_range.1 hθ) v).1 hrej
      rw [hind θ] at this
      omega
    rw [this]; simp

open Classical in
theorem lemma_4_2_core (ρ : RankRep n) (b : ℕ) :
    ∃ θ : ℕ, θ < 2 * bigM n ∧ GoodShift (⟨ρ, b, θ⟩ : Setup n) := by
  have hsum : ∑ θ ∈ Finset.range (2 * bigM n),
      2 ^ b * ∑ v ∈ Z (⟨ρ, b, θ⟩ : Setup n), ρ.graph.degree v ≤
      ∑ θ ∈ Finset.range (2 * bigM n), 4 * ρ.graph.edgeFinset.card := by
    have e1 : ∀ θ, 2 ^ b * ∑ v ∈ Z (⟨ρ, b, θ⟩ : Setup n), ρ.graph.degree v =
        ∑ v, if Rejected (⟨ρ, b, θ⟩ : Setup n) v then 2 ^ b * ρ.graph.degree v else 0 := by
      intro θ
      unfold Z
      rw [Finset.mul_sum, Finset.sum_filter]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ v, ∑ θ ∈ Finset.range (2 * bigM n),
        (if Rejected (⟨ρ, b, θ⟩ : Setup n) v then 2 ^ b * ρ.graph.degree v else 0) =
        ((Finset.range (2 * bigM n)).filter
          (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card * (2 ^ b * ρ.graph.degree v) := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp only [e2]
    calc ∑ v, ((Finset.range (2 * bigM n)).filter
          (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card * (2 ^ b * ρ.graph.degree v)
        ≤ ∑ v, 4 * bigM n * ρ.graph.degree v := by
          apply Finset.sum_le_sum
          intro v _
          have := bad_count ρ b v
          calc _ = (2 ^ b * ((Finset.range (2 * bigM n)).filter
                (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card) * ρ.graph.degree v := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ this
      _ = ∑ θ ∈ Finset.range (2 * bigM n), 4 * ρ.graph.edgeFinset.card := by
          rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.sum_const,
            Finset.card_range, smul_eq_mul]; ring
  have hne : (Finset.range (2 * bigM n)).Nonempty := by
    rw [Finset.nonempty_range_iff]; have := bigM_ge n; omega
  obtain ⟨θ, hθ, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨θ, Finset.mem_range.1 hθ, hle⟩

end IntervalMaxCutEPTAS.MA

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

theorem cellLo_of (e : ℕ) (he : e ≤ kM n + 2) (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 4 * bigM n) :
    cellLo n (2 ^ (kM n + 2 - e) + (x / (2 ^ e : ℕ)).toNat) =
      -2 * (bigM n : ℤ) + x / (2 ^ e : ℕ) * (2 ^ e : ℕ) ∧
    cellLen n (2 ^ (kM n + 2 - e) + (x / (2 ^ e : ℕ)).toNat) = 2 ^ e := by
  set D : ℕ := 2 ^ e with hD
  set d := kM n + 2 - e with hd
  have hDpos : (0 : ℤ) < D := by positivity
  have h4M : (4 * bigM n : ℤ) = (2 ^ d : ℕ) * D := by
    rw [hD, ← Nat.cast_mul, ← pow_add]
    have := four_bigM n
    have e1 : d + e = kM n + 2 := by omega
    rw [e1]; exact_mod_cast this
  have hq0 : 0 ≤ x / D := Int.ediv_nonneg hx0 hDpos.le
  have hmd := Int.emod_add_ediv_mul x D
  have hr0 : 0 ≤ x % D := Int.emod_nonneg _ hDpos.ne'
  have hq1 : x / D < (2 ^ d : ℕ) := by
    by_contra hc
    push Not at hc
    have : (2 ^ d : ℕ) * (D : ℤ) ≤ D * (x / D) := by nlinarith
    linarith
  set j : ℕ := (x / D).toNat with hjdef
  have hjz : (j : ℤ) = x / D := Int.toNat_of_nonneg hq0
  have hj : j < 2 ^ d := by have := hq1; rw [← hjz] at this; exact_mod_cast this
  have hdep := cellDepth_eq d j hj
  have hlen := (cellLen_eq_pow (2 ^ d + j) e (by have := Nat.one_le_two_pow (n := d); omega) he).2 hdep
  refine ⟨?_, hlen⟩
  unfold cellLo; rw [hdep, hlen]; simp only [Nat.add_sub_cancel_left, hD, hjz]

theorem log_four_bigM (n : ℕ) : Nat.log 2 (4 * bigM n) = kM n + 2 := by
  rw [four_bigM, Nat.log_pow (by norm_num)]

theorem home_spec (P : Setup n) (v : Fin n) (hθ : P.θ < 2 * bigM n) (e : ℕ)
    (hDe : homeLen P v = 2 ^ e) (he : e ≤ kM n + 2) :
    cellLo n (home P v) = -2 * (bigM n : ℤ) +
      (sl P v + 2 * bigM n) / (2 ^ e : ℕ) * (2 ^ e : ℕ) ∧
    cellLen n (home P v) = 2 ^ e := by
  have hl := P.ρ.range (Sum.inl v)
  simp only [endsOf, Sum.elim_inl] at hl
  have hr := P.ρ.range (Sum.inr v)
  simp only [endsOf, Sum.elim_inr] at hr
  have hlt := P.ρ.lt v
  have hM := bigM_ge n
  have hhome : home P v = 2 ^ (kM n + 2 - e) + ((sl P v + 2 * bigM n) / (2 ^ e : ℕ)).toNat := by
    unfold home; rw [log_four_bigM, hDe, Nat.log_pow (by norm_num)]
  rw [hhome]
  exact cellLo_of e he _ (by unfold sl; omega) (by unfold sl; omega)

theorem retained_res (P : Setup n) (hθ : P.θ < 2 * bigM n) (v : Fin n) (hv : ¬ Rejected P v) :
    ((P.ρ.l v : ℤ) - P.θ + 2 * bigM n) % (homeLen P v : ℤ) ≠ 0 ∧
      ((P.ρ.l v : ℤ) - P.θ + 2 * bigM n) % (homeLen P v : ℤ) + rankLen P v < homeLen P v := by
  have key := rejected_iff_core P hθ v
  have hl := P.ρ.range (Sum.inl v)
  simp only [endsOf, Sum.elim_inl] at hl
  have hr := P.ρ.range (Sum.inr v)
  simp only [endsOf, Sum.elim_inr] at hr
  have hlt := P.ρ.lt v
  have hM := bigM_ge n
  have hrl : (rankLen P v : ℤ) = (P.ρ.r v : ℤ) - P.ρ.l v := by
    unfold rankLen; push_cast [hlt.le]; ring
  rcases lt_or_eq_of_le (homeLen_le P v) with h | h
  · have : ¬ (_ ∨ _) := fun hc => hv (key.2 ⟨h, hc⟩)
    push Not at this
    exact ⟨this.1, by linarith [this.2]⟩
  · rw [h]; push_cast
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    constructor <;> omega

theorem lemma_4_3_core (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (v : Fin n) (hv : ¬ Rejected P v) :
    (sl P v ≤ A P v ∧ A P v < sl P v + roundUnit P v ∧
      sr P v - roundUnit P v < B P v ∧ B P v ≤ sr P v ∧
      (roundUnit P v = 1 → A P v = sl P v ∧ B P v = sr P v)) ∧
    ((scale P v : ℤ) ≤ 2 * (B P v - A P v) ∧ B P v - A P v < 2 * (scale P v : ℤ) ∧
      A P v < B P v) ∧
    CellContains n (home P v) (A P v) (B P v) := by
  have hlt := P.ρ.lt v
  have hsr : sr P v = sl P v + (rankLen P v : ℤ) := by
    unfold sr sl rankLen; push_cast [hlt.le]; ring
  set h := roundUnit P v with hh
  have h1 : 1 ≤ h := le_max_left _ _
  have hq : (0 : ℚ) < h := by exact_mod_cast h1

  have hA1 : sl P v ≤ A P v := by
    have := Int.le_ceil ((sl P v : ℚ) / (h : ℚ))
    have h2 : (sl P v : ℚ) ≤ (h : ℚ) * ⌈(sl P v : ℚ) / (h : ℚ)⌉ := by
      rw [div_le_iff₀ hq] at this; linarith
    unfold A; exact_mod_cast h2
  have hA2 : A P v < sl P v + h := by
    have := Int.ceil_lt_add_one ((sl P v : ℚ) / (h : ℚ))
    have h2 : (h : ℚ) * ⌈(sl P v : ℚ) / (h : ℚ)⌉ < (sl P v : ℚ) + h := by
      have e1 : (h : ℚ) * ((sl P v : ℚ) / (h : ℚ) + 1) = sl P v + h := by field_simp
      nlinarith
    unfold A; exact_mod_cast h2
  have hB1 : B P v ≤ sr P v := by
    have := Int.floor_le ((sr P v : ℚ) / (h : ℚ))
    have h2 : (h : ℚ) * ⌊(sr P v : ℚ) / (h : ℚ)⌋ ≤ (sr P v : ℚ) := by
      rw [le_div_iff₀ hq] at this; linarith
    unfold B; exact_mod_cast h2
  have hB2 : sr P v - h < B P v := by
    have := Int.lt_floor_add_one ((sr P v : ℚ) / (h : ℚ))
    have h2 : (sr P v : ℚ) - h < (h : ℚ) * ⌊(sr P v : ℚ) / (h : ℚ)⌋ := by
      have e1 : (h : ℚ) * (((⌊(sr P v : ℚ) / (h : ℚ)⌋ : ℤ) : ℚ) + 1) =
          (h : ℚ) * ⌊(sr P v : ℚ) / (h : ℚ)⌋ + h := by ring
      have e2 : (h : ℚ) * ((sr P v : ℚ) / (h : ℚ)) = sr P v := by field_simp
      nlinarith
    unfold B; exact_mod_cast h2
  have hone : h = 1 → A P v = sl P v ∧ B P v = sr P v := by
    intro h1'
    constructor
    · unfold A; rw [← hh, h1']; simp
    · unfold B; rw [← hh, h1']; simp
  refine ⟨⟨hA1, hA2, hB2, hB1, hone⟩, ?_, ?_⟩
  · have hsL : scale P v ≤ rankLen P v := scale_le P v
    have hLs : rankLen P v < 2 * scale P v := lt_two_scale P v
    have hs1 : 1 ≤ scale P v := Nat.one_le_two_pow
    have hsLz : (scale P v : ℤ) ≤ rankLen P v := by exact_mod_cast hsL
    have hLsz : (rankLen P v : ℤ) < 2 * scale P v := by exact_mod_cast hLs
    have hs1z : (1 : ℤ) ≤ scale P v := by exact_mod_cast hs1
    have hmain : (scale P v : ℤ) ≤ 2 * (B P v - A P v) := by
      rcases eq_or_lt_of_le h1 with h1' | h1'
      · obtain ⟨ha, hb'⟩ := hone h1'.symm
        rw [ha, hb', hsr]; linarith
      · have hhd : h = scale P v / 2 ^ P.b := by
          have h1'' : 1 < max 1 (scale P v / 2 ^ P.b) := h1'
          rw [hh]; unfold roundUnit
          exact max_eq_right (by omega)
        have h16 : 16 * h ≤ scale P v := by
          have := Nat.div_mul_le_self (scale P v) (2 ^ P.b)
          have h2b : 16 ≤ 2 ^ P.b := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ P.b := Nat.pow_le_pow_right (by norm_num) hb
          rw [← hhd] at this
          nlinarith
        have h16z : 16 * (h : ℤ) ≤ scale P v := by exact_mod_cast h16
        rw [hsr] at hB2
        linarith
    refine ⟨hmain, ?_, by linarith⟩
    rw [hsr] at hB1; linarith
  · obtain ⟨e, hDe, he⟩ := homeLen_pow P v
    obtain ⟨hlo, hlen⟩ := home_spec P v hθ e hDe he
    have hres := retained_res P hθ v hv
    rw [hDe] at hres
    have hsl : sl P v + 2 * bigM n = (P.ρ.l v : ℤ) - P.θ + 2 * bigM n := by unfold sl; ring
    rw [hsl] at hlo
    set x := (P.ρ.l v : ℤ) - P.θ + 2 * bigM n with hx
    have hmd := Int.emod_add_ediv_mul x ((2 ^ e : ℕ) : ℤ)
    have hr0 : 0 ≤ x % ((2 ^ e : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
    have hslx : sl P v = x - 2 * bigM n := by rw [hx]; unfold sl; ring
    have hpos : 0 < x % ((2 ^ e : ℕ) : ℤ) := lt_of_le_of_ne hr0 (Ne.symm hres.1)
    constructor
    · rw [hlo]; linarith
    · unfold cellHi; rw [hlo, hlen]
      have : sr P v < -2 * (bigM n : ℤ) + x / ((2 ^ e : ℕ) : ℤ) * ((2 ^ e : ℕ) : ℤ) +
          ((2 ^ e : ℕ) : ℤ) := by
        rw [hsr, hslx]; linarith [hres.2]
      push_cast at this ⊢
      linarith

end IntervalMaxCutEPTAS.MA

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

theorem G_adj_iff (P : Setup n) (u v : Fin n) :
    P.G.Adj u v ↔ u ≠ v ∧ max (P.ρ.l u) (P.ρ.l v) ≤ min (P.ρ.r u) (P.ρ.r v) := Iff.rfl

theorem H_adj_iff (P : Setup n) (u v : Fin n) :
    (H P).Adj u v ↔ u ≠ v ∧ ¬ Rejected P u ∧ ¬ Rejected P v ∧
      max (A P u) (A P v) ≤ min (B P u) (B P v) := Iff.rfl

theorem H_le (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) : H P ≤ P.G := by
  intro u v huv
  obtain ⟨hne, hu, hv, hmax⟩ := (H_adj_iff P u v).1 huv
  have au := lemma_4_3_core P hb hθ u hu
  have av := lemma_4_3_core P hb hθ v hv
  rw [G_adj_iff]
  refine ⟨hne, ?_⟩
  simp only [max_le_iff, le_min_iff] at hmax ⊢
  have h1 := au.1.1; have h2 := au.1.2.2.2.1; have h3 := av.1.1; have h4 := av.1.2.2.2.1
  simp only [sl, sr] at h1 h2 h3 h4
  omega

theorem ends_ne (P : Setup n) (u v : Fin n) : P.ρ.l u ≠ P.ρ.r v := by
  intro h
  have := P.ρ.inj (a₁ := Sum.inl u) (a₂ := Sum.inr v) (by simpa [endsOf] using h)
  exact Sum.inl_ne_inr this

theorem window_count (P : Setup n) (W : Finset ℤ) :
    (Finset.univ.filter (fun u => sl P u ∈ W)).card +
      (Finset.univ.filter (fun u => sr P u ∈ W)).card ≤ W.card := by
  have e1 : (Finset.univ.filter (fun u => sl P u ∈ W)) =
      Finset.univ.filter (fun u => (P.ρ.ends (Sum.inl u) : ℤ) - P.θ ∈ W) := rfl
  have e2 : (Finset.univ.filter (fun u => sr P u ∈ W)) =
      Finset.univ.filter (fun u => (P.ρ.ends (Sum.inr u) : ℤ) - P.θ ∈ W) := rfl
  rw [e1, e2, ← card_filter_sum' (fun a => (P.ρ.ends a : ℤ) - P.θ ∈ W)]
  · refine Finset.card_le_card_of_injOn (fun a => (P.ρ.ends a : ℤ) - P.θ) ?_ ?_
    · intro a ha
      exact (Finset.mem_filter.1 ha).2
    · intro a _ b _ h
      simp only at h
      exact P.ρ.inj (by exact_mod_cast (show (P.ρ.ends a : ℤ) = P.ρ.ends b by linarith))

def ckey (P : Setup n) (w : Fin n) : ℕ ×ₗ ℕ := toLex (roundUnit P w, w.val)

open Classical in

noncomputable def charged (P : Setup n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => P.G.Adj u v ∧ ¬ (H P).Adj u v ∧ ¬ Rejected P u ∧
    ¬ Rejected P v ∧ ckey P u < ckey P v)

theorem ckey_le (P : Setup n) (u v : Fin n) (h : ckey P u < ckey P v) :
    roundUnit P u ≤ roundUnit P v := by
  unfold ckey at h
  rcases (Prod.Lex.toLex_lt_toLex).1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem charged_bound (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n) (v : Fin n) :
    2 ^ P.b * (charged P v).card ≤ 4 * (if 2 ≤ rankLen P v then rankLen P v else 0) := by
  classical
  by_cases hv : Rejected P v
  · have : charged P v = ∅ := by
      unfold charged; rw [Finset.filter_eq_empty_iff]; intro u _ hu; exact hu.2.2.2.1 hv
    rw [this]; simp
  have av := lemma_4_3_core P hb hθ v hv
  set h := roundUnit P v with hh
  have h1 : 1 ≤ h := le_max_left _ _
  rcases eq_or_lt_of_le h1 with h1' | h1'
  · have : charged P v = ∅ := by
      unfold charged; rw [Finset.filter_eq_empty_iff]
      rintro u _ ⟨hG, hH, hu, _, hk⟩
      have hle := ckey_le P u v hk
      have hu1 : roundUnit P u = 1 := le_antisymm (by omega) (le_max_left _ _)
      have au := lemma_4_3_core P hb hθ u hu
      obtain ⟨hAu, hBu⟩ := au.1.2.2.2.2 hu1
      obtain ⟨hAv, hBv⟩ := av.1.2.2.2.2 h1'.symm
      apply hH
      rw [H_adj_iff]
      rw [G_adj_iff] at hG
      refine ⟨hG.1, hu, hv, ?_⟩
      rw [hAu, hBu, hAv, hBv]
      have := hG.2
      simp only [max_le_iff, le_min_iff] at this ⊢
      unfold sl sr; omega
    rw [this]; simp
  ·
    have hhd : h = scale P v / 2 ^ P.b := by
      have h1'' : 1 < max 1 (scale P v / 2 ^ P.b) := h1'
      rw [hh]; unfold roundUnit
      exact max_eq_right (by omega)
    have hhs : h * 2 ^ P.b ≤ scale P v := hhd ▸ Nat.div_mul_le_self _ _
    have hsL := scale_le P v
    set W : Finset ℤ := Finset.Ioo (B P v - h) (B P v + h) ∪ Finset.Ioo (A P v - h) (A P v + h)
    have hW : W.card ≤ 4 * h := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Int.card_Ioo, Int.card_Ioo]; omega
    have hsub : charged P v ⊆ Finset.univ.filter (fun u => sl P u ∈ W) ∪
        Finset.univ.filter (fun u => sr P u ∈ W) := by
      intro u hu
      unfold charged at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨hG, hH, hur, _, hk⟩ := hu
      have hle := ckey_le P u v hk
      have au := lemma_4_3_core P hb hθ u hur
      rw [G_adj_iff] at hG
      have hne1 := ends_ne P u v
      have hne2 := ends_ne P v u
      have hnot : ¬ (max (A P u) (A P v) ≤ min (B P u) (B P v)) := fun hc =>
        hH ((H_adj_iff P u v).2 ⟨hG.1, hur, hv, hc⟩)
      simp only [max_le_iff, le_min_iff, not_and_or, not_le] at hnot
      have hG2 := hG.2
      simp only [max_le_iff, le_min_iff] at hG2
      have a1 := au.1.1; have a2 := au.1.2.1; have a3 := au.1.2.2.1; have a4 := au.1.2.2.2.1
      have a5 := au.2.1.2.2
      have b1 := av.1.1; have b2 := av.1.2.1; have b3 := av.1.2.2.1; have b4 := av.1.2.2.2.1
      have b5 := av.2.1.2.2
      have hlez : (roundUnit P u : ℤ) ≤ h := by exact_mod_cast hle
      simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ioo]
      simp only [sl, sr] at a1 a2 a3 a4 b1 b2 b3 b4 ⊢
      omega
    have hc : (charged P v).card ≤ 4 * h :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((window_count P W).trans hW))
    have hL2 : 2 ≤ rankLen P v := by
      have : 2 ≤ h * 2 ^ P.b := by
        have : 1 ≤ 2 ^ P.b := Nat.one_le_two_pow
        nlinarith
      omega
    rw [if_pos hL2]
    calc 2 ^ P.b * (charged P v).card ≤ 2 ^ P.b * (4 * h) := Nat.mul_le_mul_left _ hc
      _ = 4 * (h * 2 ^ P.b) := by ring
      _ ≤ 4 * rankLen P v := by omega

theorem lemma_4_4_core (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (hgood : GoodShift P) :
    H P ≤ P.G ∧
      2 ^ P.b * (P.G.edgeFinset \ (H P).edgeFinset).card ≤ 28 * P.G.edgeFinset.card := by
  classical
  refine ⟨H_le P hb hθ, ?_⟩
  set S1 := (Z P).biUnion (fun z => (P.G.neighborFinset z).image (fun u => s(z, u)))
  set S2 := Finset.univ.biUnion (fun v => (charged P v).image (fun u => s(v, u)))
  have hsub : P.G.edgeFinset \ (H P).edgeFinset ⊆ S1 ∪ S2 := by
    intro e he
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | h x y =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet] at he
    obtain ⟨hG, hH⟩ := he
    have hZ : ∀ z, z ∈ Z P ↔ Rejected P z := fun z => by unfold Z; simp
    by_cases hx : Rejected P x
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, (hZ x).2 hx, ?_⟩)
      exact Finset.mem_image.2 ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).2 hG, rfl⟩
    by_cases hy : Rejected P y
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨y, (hZ y).2 hy, ?_⟩)
      exact Finset.mem_image.2 ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).2 hG.symm,
        Sym2.eq_swap⟩
    have hne : x ≠ y := hG.ne
    rcases lt_or_gt_of_ne (show ckey P x ≠ ckey P y from fun h => by
      unfold ckey at h; simp only [toLex_inj, Prod.mk.injEq] at h
      exact hne (Fin.ext h.2)) with hk | hk
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, ?_⟩)
      refine Finset.mem_image.2 ⟨x, ?_, Sym2.eq_swap⟩
      unfold charged
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hG, hH, hx, hy, hk⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, ?_⟩)
      refine Finset.mem_image.2 ⟨y, ?_, rfl⟩
      unfold charged
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hG.symm, fun h => hH h.symm, hy, hx, hk⟩
  have hS1 : S1.card ≤ ∑ z ∈ Z P, P.G.degree z := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_image_le
  have hS2 : S2.card ≤ ∑ v, (charged P v).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => Finset.card_image_le)
  have h41 := (lemma_4_1_core P.ρ).2.2
  have hS2' : 2 ^ P.b * ∑ v, (charged P v).card ≤ 24 * P.G.edgeFinset.card := by
    rw [Finset.mul_sum]
    calc ∑ v, 2 ^ P.b * (charged P v).card
        ≤ ∑ v, 4 * (if 2 ≤ rankLen P v then rankLen P v else 0) :=
          Finset.sum_le_sum fun v _ => charged_bound P hb hθ v
      _ = 4 * ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ P.ρ.r v - P.ρ.l v), (P.ρ.r v - P.ρ.l v) := by
          rw [← Finset.mul_sum, Finset.sum_filter]; rfl
      _ ≤ 4 * (6 * P.ρ.graph.edgeFinset.card) := Nat.mul_le_mul_left _ h41
      _ = 24 * P.G.edgeFinset.card := by ring
  have hgood' : 2 ^ P.b * ∑ v ∈ Z P, P.G.degree v ≤ 4 * P.G.edgeFinset.card := hgood
  calc 2 ^ P.b * (P.G.edgeFinset \ (H P).edgeFinset).card
      ≤ 2 ^ P.b * (S1.card + S2.card) :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    _ ≤ 2 ^ P.b * (∑ z ∈ Z P, P.G.degree z + ∑ v, (charged P v).card) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hS1 hS2)
    _ ≤ 28 * P.G.edgeFinset.card := by rw [mul_add]; omega

end IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

theorem solution {n : ℕ} (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (hgood : GoodShift P) :
    H P ≤ P.G ∧
      2 ^ P.b * (P.G.edgeFinset \ (H P).edgeFinset).card ≤ 28 * P.G.edgeFinset.card :=
  IntervalMaxCutEPTAS.MA.lemma_4_4_core P hb hθ hgood

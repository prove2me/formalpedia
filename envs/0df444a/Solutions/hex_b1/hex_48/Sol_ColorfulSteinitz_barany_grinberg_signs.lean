-- Prove2me | solution 1 for ColorfulSteinitz.barany_grinberg_signs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:49:51.469465+00:00
-- url     : https://prove2.me/submissions/4c91f465-cb41-4654-a05a-5ed5ca6b01f5

import Mathlib

open Finset

namespace BGS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Good (v : ℕ → E) (d K : ℕ) (α : ℕ → ℝ) : Prop :=
  (∀ i, |α i| ≤ 1) ∧ (∀ i, K ≤ i → α i = 0) ∧ (∑ i ∈ range K, α i • v i = 0) ∧
  ((range K).filter (fun i => |α i| < 1)).card ≤ d

def Inv (v : ℕ → E) (d K : ℕ) (α : ℕ → ℝ) (s : Option ℕ) : Prop :=
  Good v d K α ∧ (∀ j, s = some j → j ∈ (range K).filter (fun i => |α i| < 1)) ∧
  (s = none → ((range K).filter (fun i => |α i| < 1)).card + 1 ≤ d)

def R (β : ℕ → ℝ) (j : ℕ) (α : ℕ → ℝ) : Prop :=
  (0 < β j → β j ≤ α j) ∧ (β j < 0 → α j ≤ β j)

theorem R_refl (β : ℕ → ℝ) (j : ℕ) : R β j β := ⟨fun _ => le_rfl, fun _ => le_rfl⟩

theorem R_trans {β α γ : ℕ → ℝ} {j : ℕ} (h1 : R β j α) (h2 : R α j γ) : R β j γ := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  constructor
  · intro h; have := a1 h; linarith [b1 (by linarith)]
  · intro h; have := a2 h; linarith [b2 (by linarith)]

theorem pick_special (F : Finset ℕ) (d : ℕ) (hd1 : 1 ≤ d) (hF : F.card ≤ d) :
    ∃ s : Option ℕ, (∀ j, s = some j → j ∈ F) ∧ (s = none → F.card + 1 ≤ d) := by
  by_cases h : F.card + 1 ≤ d
  · exact ⟨none, fun j hj => by simp at hj, fun _ => h⟩
  · have hne : F.Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨j, hj⟩ := hne
    refine ⟨some j, fun i hi => ?_, fun h => by simp at h⟩
    have : j = i := by simpa using hi
    rw [← this]; exact hj

theorem move (α μ : ℕ → ℝ) (F : Finset ℕ) (hb : ∀ i, |α i| ≤ 1) (hFlt : ∀ i ∈ F, |α i| < 1)
    (hμout : ∀ i, i ∉ F → μ i = 0) (i0 : ℕ) (hi0 : μ i0 ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, |α i + t * μ i| ≤ 1) ∧ ∃ i1 ∈ F, |α i1 + t * μ i1| = 1 := by
  classical
  have hμnz : ∀ i, μ i ≠ 0 → i ∈ F := fun i h => by
    by_contra hc; exact h (hμout i hc)
  set G := F.filter (fun i => μ i ≠ 0) with hG
  have hi0G : i0 ∈ G := mem_filter.mpr ⟨hμnz i0 hi0, hi0⟩
  set τ : ℕ → ℝ := fun i => if 0 < μ i then (1 - α i) / μ i else (-1 - α i) / μ i with hτ
  obtain ⟨i1, hi1G, hmin⟩ := G.exists_min_image τ ⟨_, hi0G⟩
  have hτpos : ∀ i ∈ G, 0 < τ i := by
    intro i hi
    obtain ⟨hiF, hne⟩ := mem_filter.mp hi
    have ha := abs_lt.mp (hFlt i hiF)
    simp only [hτ]
    split_ifs with h
    · exact div_pos (by linarith) h
    · have : μ i < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      exact div_pos_of_neg_of_neg (by linarith) this
  set t := τ i1 with ht
  have ht0 : 0 < t := hτpos i1 hi1G
  have hbnd : ∀ i, |α i + t * μ i| ≤ 1 := by
    intro i
    by_cases hz0 : μ i = 0
    · simp [hz0, hb i]
    · have hiG : i ∈ G := mem_filter.mpr ⟨hμnz i hz0, hz0⟩
      have hti : t ≤ τ i := hmin i hiG
      have ha := abs_le.mp (hb i)
      rw [abs_le]
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · have hti' : t ≤ (-1 - α i) / μ i := by
          simpa [hτ, not_lt.mpr hneg.le] using hti
        have := (le_div_iff_of_neg hneg).mp hti'
        constructor
        · linarith
        · nlinarith
      · have hti' : t ≤ (1 - α i) / μ i := by simpa [hτ, hpos] using hti
        have := (le_div_iff₀ hpos).mp hti'
        constructor
        · nlinarith
        · linarith
  have hi1 : |α i1 + t * μ i1| = 1 := by
    have hne : μ i1 ≠ 0 := (mem_filter.mp hi1G).2
    simp only [ht, hτ]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [if_neg (not_lt.mpr hneg.le)]
      field_simp
      ring_nf; simp
    · rw [if_pos hpos]
      field_simp
      ring_nf; simp
  exact ⟨t, ht0, hbnd, i1, (mem_filter.mp hi1G).1, hi1⟩

theorem step [FiniteDimensional ℝ E] (v : ℕ → E) (d K : ℕ) (hd : Module.finrank ℝ E = d)
    (hd1 : 1 ≤ d) (α : ℕ → ℝ) (s : Option ℕ) (hα : Inv v d K α s) :
    ∃ α' : ℕ → ℝ, ∃ s' : Option ℕ, Inv v d (K+1) α' s' ∧
      (∀ i < K, |α i| = 1 → α' i = α i) ∧
      ∀ j, s = some j → R α j α' ∧ (s' = some j ∨ |α' j| = 1) := by
  classical
  obtain ⟨⟨hb, hz, hs, hc⟩, hsp, hnone⟩ := hα
  set F := (range (K+1)).filter (fun i => |α i| < 1) with hF
  have hsF : ∑ i ∈ range (K+1), α i • v i = 0 := by
    rw [sum_range_succ, hs, hz K le_rfl, zero_smul, add_zero]
  have hFsub : F ⊆ insert K ((range K).filter (fun i => |α i| < 1)) := by
    intro i hi
    simp only [hF, mem_filter, mem_range] at hi
    simp only [mem_insert, mem_filter, mem_range]
    by_cases h : i = K
    · left; exact h
    · right; exact ⟨by omega, hi.2⟩
  have hFcard : F.card ≤ ((range K).filter (fun i => |α i| < 1)).card + 1 :=
    (card_le_card hFsub).trans (card_insert_le _ _)
  by_cases hFd : F.card ≤ d
  · have hG : Good v d (K+1) α := ⟨hb, fun i hi => hz i (by omega), hsF, hFd⟩
    cases s with
    | none =>
      obtain ⟨s', h1, h2⟩ := pick_special F d hd1 hFd
      exact ⟨α, s', ⟨hG, h1, h2⟩, fun i _ _ => rfl, fun j hj => by simp at hj⟩
    | some j0 =>
      refine ⟨α, some j0, ⟨hG, ?_, fun h => by simp at h⟩, fun i _ _ => rfl, ?_⟩
      · intro j hj
        have hjj : j0 = j := by simpa using hj
        subst hjj
        have := hsp j0 rfl
        simp only [mem_filter, mem_range] at this ⊢
        exact ⟨by omega, this.2⟩
      · intro j hj; exact ⟨R_refl _ _, Or.inl hj⟩
  obtain ⟨j0, rfl⟩ : ∃ j0, s = some j0 := by
    cases s with
    | none => exfalso; have := hnone rfl; omega
    | some j0 => exact ⟨j0, rfl⟩
  have hj0 := hsp j0 rfl
  simp only [mem_filter, mem_range] at hj0
  have hnli : ¬ LinearIndependent ℝ (fun i : F => v i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hd] at this
    exact hFd this
  rw [Fintype.not_linearIndependent_iff] at hnli
  obtain ⟨g, hg0, i0, hi0⟩ := hnli
  set μ : ℕ → ℝ := fun i => if h : i ∈ F then g ⟨i, h⟩ else 0 with hμ
  have hμout : ∀ i, i ∉ F → μ i = 0 := fun i hi => by simp [hμ, hi]
  have hμF : ∑ i ∈ F, μ i • v i = 0 := by
    rw [← Finset.sum_coe_sort F, ← hg0]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hμ, i.2]
  have hμR : ∑ i ∈ range (K+1), μ i • v i = 0 := by
    rw [← hμF]
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro i _ hi; rw [hμout i hi, zero_smul]
  have hFlt : ∀ i ∈ F, |α i| < 1 := fun i hi => (mem_filter.mp hi).2
  have hμi0 : μ i0 ≠ 0 := by simp [hμ, i0.2, hi0]
  set c : ℝ := if 0 ≤ μ j0 * α j0 then 1 else -1 with hcdef
  have hc0 : c ≠ 0 := by simp only [hcdef]; split_ifs <;> norm_num
  set μ' : ℕ → ℝ := fun i => c * μ i with hμ'
  have hμ'out : ∀ i, i ∉ F → μ' i = 0 := fun i hi => by simp [hμ', hμout i hi]
  have hμ'i0 : μ' i0 ≠ 0 := mul_ne_zero hc0 hμi0
  have hμ'R : ∑ i ∈ range (K+1), μ' i • v i = 0 := by
    simp only [hμ', mul_smul, ← smul_sum, hμR, smul_zero]
  have hμ'j : 0 ≤ μ' j0 * α j0 := by
    simp only [hμ', hcdef]
    split_ifs with h
    · linarith
    · push Not at h; nlinarith
  obtain ⟨t, ht0, hbnd, i1, hi1F, hi1⟩ := move α μ' F hb hFlt hμ'out i0 hμ'i0
  set α' : ℕ → ℝ := fun i => α i + t * μ' i with hα'
  have hcard' : ((range (K+1)).filter (fun i => |α' i| < 1)).card ≤ d := by
    have hsub : (range (K+1)).filter (fun i => |α' i| < 1) ⊆ F.erase i1 := by
      intro i hi
      obtain ⟨hir, hlt⟩ := mem_filter.mp hi
      rw [mem_erase]
      constructor
      · intro h; rw [h] at hlt; simp only [hα'] at hlt; rw [hi1] at hlt
        exact lt_irrefl _ hlt
      · by_cases hz0 : μ' i = 0
        · refine mem_filter.mpr ⟨hir, ?_⟩
          simpa [hα', hz0] using hlt
        · by_contra hc; exact hz0 (hμ'out i hc)
    have := card_le_card hsub
    rw [card_erase_of_mem hi1F] at this
    omega
  have hG' : Good v d (K+1) α' := by
    refine ⟨hbnd, ?_, ?_, hcard'⟩
    · intro i hi
      have hiF : i ∉ F := by
        intro h; have := (mem_filter.mp h).1; rw [mem_range] at this; omega
      simp [hα', hz i (by omega), hμ'out i hiF]
    · simp only [hα', add_smul, sum_add_distrib, mul_smul, ← smul_sum, hsF, hμ'R, smul_zero,
        add_zero]
  have hfix : ∀ i < K, |α i| = 1 → α' i = α i := by
    intro i _ h1
    have hiF : i ∉ F := by
      intro h; have := hFlt i h; rw [h1] at this; exact lt_irrefl _ this
    simp [hα', hμ'out i hiF]
  have hRj : R α j0 α' := by
    constructor
    · intro hpos
      have : 0 ≤ μ' j0 := by
        by_contra h; push Not at h; nlinarith
      simp only [hα']; nlinarith
    · intro hneg
      have : μ' j0 ≤ 0 := by
        by_contra h; push Not at h; nlinarith
      simp only [hα']; nlinarith
  by_cases hj0' : |α' j0| < 1
  · refine ⟨α', some j0, ⟨hG', ?_, fun h => by simp at h⟩, hfix, ?_⟩
    · intro j hj
      have hjj : j0 = j := by simpa using hj
      subst hjj
      simp only [mem_filter, mem_range]
      exact ⟨by omega, hj0'⟩
    · intro j hj
      have hjj : j0 = j := by simpa using hj
      subst hjj
      exact ⟨hRj, Or.inl rfl⟩
  · obtain ⟨s', h1, h2⟩ := pick_special _ d hd1 hcard'
    refine ⟨α', s', ⟨hG', h1, h2⟩, hfix, ?_⟩
    intro j hj
    have hjj : j0 = j := by simpa using hj
    subst hjj
    exact ⟨hRj, Or.inr (le_antisymm (hbnd j0) (not_lt.mp hj0'))⟩

theorem chain [FiniteDimensional ℝ E] (v : ℕ → E) (d : ℕ) (hd : Module.finrank ℝ E = d)
    (hd1 : 1 ≤ d) :
    ∀ K, ∃ α : ℕ → ℝ, ∃ s : Option ℕ, Inv v d K α s ∧
      ∀ m ≤ K, ∃ β : ℕ → ℝ, ∃ sm : Option ℕ, Inv v d m β sm ∧
        (∀ i < m, |β i| = 1 → α i = β i) ∧
        ∀ j, sm = some j → R β j α ∧ (s = some j ∨ |α j| = 1) := by
  intro K
  induction K with
  | zero =>
    have h0 : Inv v d 0 0 none := ⟨⟨by simp, by simp, by simp, by simp⟩,
      fun j hj => by simp at hj,
      fun _ => by simp only [range_zero, filter_empty, card_empty]; omega⟩
    refine ⟨0, none, h0, ?_⟩
    intro m hm
    obtain rfl : m = 0 := by omega
    exact ⟨0, none, h0, fun i hi => by omega, fun j hj => by simp at hj⟩
  | succ K ih =>
    obtain ⟨α, s, hα, hhist⟩ := ih
    obtain ⟨α', s', hα', hfr, hsp⟩ := step v d K hd hd1 α s hα
    refine ⟨α', s', hα', ?_⟩
    intro m hm
    rcases Nat.lt_or_ge m (K+1) with h | h
    · obtain ⟨β, sm, hβ, hβα, hR⟩ := hhist m (by omega)
      refine ⟨β, sm, hβ, fun i hi h1 => ?_, fun j hj => ?_⟩
      · have := hβα i hi h1
        rw [hfr i (by omega) (by rw [this]; exact h1), this]
      · obtain ⟨hRj, hor⟩ := hR j hj
        rcases hor with hs | hfix
        · obtain ⟨h1, h2⟩ := hsp j hs
          exact ⟨R_trans hRj h1, h2⟩
        · have hjm : j < m := by
            have := hβ.2.1 j hj
            simp only [mem_filter, mem_range] at this
            exact this.1
          have he : α' j = α j := hfr j (by omega) hfix
          refine ⟨?_, Or.inr (by rw [he]; exact hfix)⟩
          unfold R at hRj ⊢
          rw [he]
          exact hRj
    · have : m = K + 1 := by omega
      subst this
      exact ⟨α', s', hα', fun _ _ _ => rfl, fun j hj => ⟨R_refl _ _, Or.inl hj⟩⟩

theorem signs [FiniteDimensional ℝ E] (d : ℕ) (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d)
    (v : ℕ → E) (L : ℝ) (hL0 : 0 ≤ L) (hv : ∀ i, ‖v i‖ ≤ L) (N : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ m ≤ N, ‖∑ i ∈ range m, ε i • v i‖ ≤ (2 * (d : ℝ) - 1) * L := by
  classical
  obtain ⟨α, s, -, hhist⟩ := chain v d hd hd1 N
  refine ⟨fun i => if 0 ≤ α i then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, ?_⟩
  intro m hm
  obtain ⟨β, sm, ⟨⟨hβb, _, hβs, hβc⟩, hsp, hnone⟩, hβα, hR⟩ := hhist m hm
  set ε : ℕ → ℝ := fun i => if 0 ≤ α i then 1 else -1 with hε
  have heq : ∑ i ∈ range m, ε i • v i = ∑ i ∈ range m, (ε i - β i) • v i := by
    simp [sub_smul, sum_sub_distrib, hβs]
  rw [heq]
  have hεabs : ∀ i, |ε i| ≤ 1 := fun i => by simp only [hε]; split_ifs <;> simp
  have hterm : ∀ i ∈ range m,
      ‖(ε i - β i) • v i‖ ≤ (if |β i| < 1 then 2 * L else 0) := by
    intro i hi
    rw [norm_smul, Real.norm_eq_abs]
    split_ifs with h
    · have h2 : |ε i - β i| ≤ 2 := by
        calc |ε i - β i| ≤ |ε i| + |β i| := abs_sub _ _
          _ ≤ 2 := by linarith [hβb i, hεabs i]
      exact mul_le_mul h2 (hv i) (norm_nonneg _) (by norm_num)
    · have h1 : |β i| = 1 := le_antisymm (hβb i) (not_lt.mp h)
      have h2 := hβα i (mem_range.mp hi) h1
      have h3 : ε i = β i := by
        rcases abs_eq (zero_le_one) |>.mp h1 with h4 | h4
        · simp [hε, h2, h4]
        · simp [hε, h2, h4]
      simp [h3]
  have hsum : ∑ i ∈ range m, (if |β i| < 1 then 2 * L else 0) =
      (((range m).filter (fun i => |β i| < 1)).card : ℝ) * (2 * L) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hCd : (((range m).filter (fun i => |β i| < 1)).card : ℝ) ≤ d := by exact_mod_cast hβc
  cases sm with
  | none =>
    have hc1 : (((range m).filter (fun i => |β i| < 1)).card : ℝ) + 1 ≤ d := by
      exact_mod_cast hnone rfl
    calc ‖∑ i ∈ range m, (ε i - β i) • v i‖
        ≤ ∑ i ∈ range m, ‖(ε i - β i) • v i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range m, (if |β i| < 1 then 2 * L else 0) := sum_le_sum hterm
      _ ≤ (2 * (d : ℝ) - 1) * L := by rw [hsum]; nlinarith
  | some j =>
    have hjF := hsp j rfl
    have hjm : j ∈ range m := (mem_filter.mp hjF).1
    have hjlt : |β j| < 1 := (mem_filter.mp hjF).2
    have hspecial : ‖(ε j - β j) • v j‖ ≤ L := by
      rw [norm_smul, Real.norm_eq_abs]
      obtain ⟨r1, r2⟩ := (hR j rfl).1
      have hb2 := abs_lt.mp hjlt
      have hab : |ε j - β j| ≤ 1 := by
        rcases lt_trichotomy (β j) 0 with hneg | hzero | hpos
        · have he : ε j = -1 := by
            simp only [hε]; rw [if_neg (by linarith [r2 hneg])]
          rw [he, abs_le]; constructor <;> linarith
        · rw [hzero, sub_zero]; exact hεabs j
        · have he : ε j = 1 := by
            simp only [hε]; rw [if_pos (by linarith [r1 hpos])]
          rw [he, abs_le]; constructor <;> linarith
      have := mul_le_mul hab (hv j) (norm_nonneg _) zero_le_one
      linarith
    have hterm' : ∀ i ∈ range m, ‖(ε i - β i) • v i‖ ≤
        (if |β i| < 1 then 2 * L else 0) - (if i = j then L else 0) := by
      intro i hi
      by_cases hij : i = j
      · subst hij
        rw [if_pos hjlt, if_pos rfl]
        linarith
      · rw [if_neg hij, sub_zero]
        exact hterm i hi
    calc ‖∑ i ∈ range m, (ε i - β i) • v i‖
        ≤ ∑ i ∈ range m, ‖(ε i - β i) • v i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range m, ((if |β i| < 1 then 2 * L else 0) - (if i = j then L else 0)) :=
          sum_le_sum hterm'
      _ ≤ (2 * (d : ℝ) - 1) * L := by
          rw [sum_sub_distrib, hsum, sum_ite_eq' (range m) j (fun _ => L), if_pos hjm]
          nlinarith

omit [NormedSpace ℝ E] in
theorem sum_fin_filter (n m : ℕ) (hm : m ≤ n) (F : Fin n → E) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), F i =
      ∑ q ∈ range m, (if h : q < n then F ⟨q, h⟩ else 0) := by
  classical
  rw [sum_filter]
  have hr : range m = (range n).filter (fun q => q < m) := by
    ext q; simp only [mem_range, mem_filter]; omega
  rw [hr, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun q => if q < m then (if h : q < n then F ⟨q, h⟩ else 0) else 0) n]
  refine sum_congr rfl (fun i _ => ?_)
  simp [i.2]

end BGS

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d)
    (L : ℝ) (hL : 0 ≤ L) (N : ℕ) (w : Fin N → E) (hw : ∀ i, ‖w i‖ ≤ L) :
    ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m : ℕ, m ≤ N →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < m), ε i • w i‖ ≤
        (2 * d - 1 : ℝ) * L := by
  classical
  set v : ℕ → E := fun q => if h : q < N then w ⟨q, h⟩ else 0 with hv
  have hvL : ∀ i, ‖v i‖ ≤ L := by
    intro i
    simp only [hv]
    split_ifs
    · exact hw _
    · simpa using hL
  obtain ⟨ε, hε, hb⟩ := BGS.signs d hd hd1 v L hL hvL N
  refine ⟨fun i => ε i, fun i => hε i, ?_⟩
  intro m hm
  have key : ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < m), ε i • w i =
      ∑ q ∈ range m, ε q • v q := by
    rw [BGS.sum_fin_filter N m hm (fun i : Fin N => ε i • w i)]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqN : q < N := lt_of_lt_of_le (mem_range.mp hq) hm
    simp [hv, hqN]
  rw [key]
  exact hb m hm

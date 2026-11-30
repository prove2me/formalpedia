-- Prove2me | solution 1 for IDPDilation.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:09.993241+00:00
-- url     : https://prove2.me/submissions/29fa493a-e1f0-4a79-8a74-c5dfb4831bfb

import Mathlib
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
section
open Matrix
namespace FourBlockIP.FPT.L5
def Conf {τ : Type*} (y x : τ → ℤ) : Prop := ∀ j, 0 ≤ y j * x j ∧ |y j| ≤ |x j|
def GraverDecomp {ρ τ : Type*} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ) : Prop :=
  ∀ x : τ → ℤ, A *ᵥ x = 0 → ∃ gs : List (τ → ℤ),
    (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conf g x ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = x
def IDPInt {σ τ : Type*} [Fintype τ] (D : Matrix σ τ ℤ) (N : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (b : σ → ℤ) (x : τ → ℤ), 0 ≤ x → D *ᵥ x = ((k * N : ℕ) : ℤ) • b →
    ∃ xs : Fin k → τ → ℤ, (∀ i, 0 ≤ xs i ∧ D *ᵥ xs i = (N : ℤ) • b) ∧ ∑ i, xs i = x
def lcmUpTo (K : ℕ) : ℕ := (Finset.Icc 1 K).lcm id
def kbar (r U : ℕ) : ℕ := (2 * (4 * r + 1) * U + 1) ^ r
def Mprime (K : ℕ) : ℕ := K * lcmUpTo K
end FourBlockIP.FPT.L5
end
section
open Finset
namespace FourBlockIP.FPT.L5.K2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Good (v : ℕ → E) (d K : ℕ) (α : ℕ → ℝ) : Prop :=
  (∀ i, |α i| ≤ 1) ∧ (∀ i, K ≤ i → α i = 0) ∧ (∑ i ∈ range K, α i • v i = 0) ∧
  ((range K).filter (fun i => |α i| < 1)).card ≤ d
theorem good_step [FiniteDimensional ℝ E] (v : ℕ → E) (d K : ℕ)
    (hd : Module.finrank ℝ E = d) (α : ℕ → ℝ) (hα : Good v d K α) :
    ∃ α' : ℕ → ℝ, Good v d (K+1) α' ∧ ∀ i < K, |α i| = 1 → α' i = α i := by
  classical
  obtain ⟨hb, hz, hs, hc⟩ := hα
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
  have hFcard : F.card ≤ d + 1 :=
    (card_le_card hFsub).trans ((card_insert_le _ _).trans (by omega))
  by_cases hFd : F.card ≤ d
  · exact ⟨α, ⟨hb, fun i hi => hz i (by omega), hsF, hFd⟩, fun i _ _ => rfl⟩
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
  have hμnz : ∀ i, μ i ≠ 0 → i ∈ F := fun i h => by
    by_contra hc; exact h (hμout i hc)
  set G := F.filter (fun i => μ i ≠ 0) with hG
  have hi0G : (i0 : ℕ) ∈ G := by
    simp only [hG, mem_filter]
    refine ⟨i0.2, ?_⟩
    simp [hμ, i0.2, hi0]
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
  set α' : ℕ → ℝ := fun i => α i + t * μ i with hα'
  have hbnd : ∀ i, |α' i| ≤ 1 := by
    intro i
    by_cases hz0 : μ i = 0
    · simp [hα', hz0, hb i]
    · have hiG : i ∈ G := mem_filter.mpr ⟨hμnz i hz0, hz0⟩
      have hti : t ≤ τ i := hmin i hiG
      have ha := abs_le.mp (hb i)
      rw [abs_le]
      simp only [hα']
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
  have hi1 : |α' i1| = 1 := by
    have hne : μ i1 ≠ 0 := (mem_filter.mp hi1G).2
    simp only [hα', ht, hτ]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [if_neg (not_lt.mpr hneg.le)]
      field_simp
      ring_nf; simp
    · rw [if_pos hpos]
      field_simp
      ring_nf; simp
  refine ⟨α', ⟨hbnd, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have hiF : i ∉ F := by
      intro h; have := (mem_filter.mp h).1; rw [mem_range] at this; omega
    simp [hα', hz i (by omega), hμout i hiF]
  · simp only [hα', add_smul, sum_add_distrib, mul_smul, ← smul_sum, hsF, hμR, smul_zero,
      add_zero]
  · have hsub : (range (K+1)).filter (fun i => |α' i| < 1) ⊆ F.erase i1 := by
      intro i hi
      obtain ⟨hir, hlt⟩ := mem_filter.mp hi
      rw [mem_erase]
      constructor
      · intro h; rw [h, hi1] at hlt; exact lt_irrefl _ hlt
      · by_cases hz0 : μ i = 0
        · refine mem_filter.mpr ⟨hir, ?_⟩
          simpa [hα', hz0] using hlt
        · exact hμnz i hz0
    have h1 : i1 ∈ F := (mem_filter.mp hi1G).1
    have := card_le_card hsub
    rw [card_erase_of_mem h1] at this
    omega
  · intro i hi h1
    have hiF : i ∉ F := by
      intro h; have := hFlt i h; rw [h1] at this; exact lt_irrefl _ this
    simp [hα', hμout i hiF]
theorem chain [FiniteDimensional ℝ E] (v : ℕ → E) (d : ℕ) (hd : Module.finrank ℝ E = d) :
    ∀ K, ∃ α : ℕ → ℝ, Good v d K α ∧
      ∀ m ≤ K, ∃ β : ℕ → ℝ, Good v d m β ∧ ∀ i < m, |β i| = 1 → α i = β i := by
  intro K
  induction K with
  | zero =>
    refine ⟨0, ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    intro m hm
    obtain rfl : m = 0 := by omega
    refine ⟨0, ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    intro i hi; omega
  | succ K ih =>
    obtain ⟨α, hα, hhist⟩ := ih
    obtain ⟨α', hα', hfr⟩ := good_step v d K hd α hα
    refine ⟨α', hα', ?_⟩
    intro m hm
    rcases Nat.lt_or_ge m (K+1) with h | h
    · obtain ⟨β, hβ, hβα⟩ := hhist m (by omega)
      refine ⟨β, hβ, fun i hi h1 => ?_⟩
      have := hβα i hi h1
      rw [hfr i (by omega) (by rw [this]; exact h1), this]
    · have : m = K + 1 := by omega
      subst this
      exact ⟨α', hα', fun _ _ _ => rfl⟩
theorem signs [FiniteDimensional ℝ E] (d : ℕ) (hd : Module.finrank ℝ E = d) (v : ℕ → E)
    (L : ℝ) (hv : ∀ i, ‖v i‖ ≤ L) (N : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ m ≤ N, ‖∑ i ∈ range m, ε i • v i‖ ≤ 2 * d * L := by
  classical
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hv 0)
  obtain ⟨α, hα, hhist⟩ := chain v d hd N
  refine ⟨fun i => if 0 ≤ α i then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, ?_⟩
  intro m hm
  obtain ⟨β, ⟨hβb, _, hβs, hβc⟩, hβα⟩ := hhist m hm
  set ε : ℕ → ℝ := fun i => if 0 ≤ α i then 1 else -1 with hε
  have heq : ∑ i ∈ range m, ε i • v i = ∑ i ∈ range m, (ε i - β i) • v i := by
    simp [sub_smul, sum_sub_distrib, hβs]
  rw [heq]
  calc ‖∑ i ∈ range m, (ε i - β i) • v i‖
      ≤ ∑ i ∈ range m, ‖(ε i - β i) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range m, (if |β i| < 1 then 2 * L else 0) := by
        apply sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs]
        split_ifs with h
        · have h1 : |ε i| ≤ 1 := by simp only [hε]; split_ifs <;> simp
          have h2 : |ε i - β i| ≤ 2 := by
            calc |ε i - β i| ≤ |ε i| + |β i| := abs_sub _ _
              _ ≤ 2 := by linarith [hβb i]
          exact mul_le_mul h2 (hv i) (norm_nonneg _) (by norm_num)
        · have h1 : |β i| = 1 := le_antisymm (hβb i) (not_lt.mp h)
          have h2 := hβα i (mem_range.mp hi) h1
          have h3 : ε i = β i := by
            rcases abs_eq (zero_le_one) |>.mp h1 with h4 | h4
            · simp [hε, h2, h4]
            · simp [hε, h2, h4]
          simp [h3]
    _ = (((range m).filter (fun i => |β i| < 1)).card : ℝ) * (2 * L) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (2 * L) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hβc
    _ = 2 * d * L := by ring
theorem sum_pairs (g : ℕ → E) (m : ℕ) :
    ∑ i ∈ range m, (g (2*i) + g (2*i+1)) = ∑ i ∈ range (2*m), g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ]
    abel
theorem sum_blocks (g : ℕ → E) (m k : ℕ) :
    ∑ t ∈ range (m*k), g t = ∑ i ∈ range m, ∑ j ∈ range k, g (i*k + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show (m+1)*k = m*k + k by ring, sum_range_add, ih, sum_range_succ]
theorem sum_perm_range (n : ℕ) (f : ℕ → ℕ) (hmap : ∀ q < n, f q < n)
    (hinj : ∀ q1 q2, q1 < n → q2 < n → f q1 = f q2 → q1 = q2) (g : ℕ → E) :
    ∑ q ∈ range n, g (f q) = ∑ i ∈ range n, g i := by
  classical
  have hinj' : Set.InjOn f (range n : Set ℕ) := by
    intro a ha b hb h
    exact hinj a b (mem_range.mp ha) (mem_range.mp hb) h
  have himg : (range n).image f = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hmap q (mem_range.mp hq))
    · rw [card_image_of_injOn hinj']
  rw [← sum_image (f := g) hinj', himg]
theorem transfer_step (k n : ℕ) (A : Fin k → ℕ → E) (L U V : ℝ) (hL0 : 0 ≤ L)
    (hAL : ∀ j i, ‖A j i‖ ≤ L)
    (hsum : ∑ j, ∑ i ∈ range n, A j i = 0)
    (hU : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ U)
    (hV : ∀ w : ℕ → E, (∀ i, ‖w i‖ ≤ L) → ∀ N, ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ m ≤ N, ‖∑ i ∈ range m, ε i • w i‖ ≤ V) :
    ∃ f : Fin k → ℕ → ℕ, (∀ j q, q < n → f j q < n) ∧
      (∀ j q1 q2, q1 < n → q2 < n → f j q1 = f j q2 → q1 = q2) ∧
      ∀ m ≤ n, ‖∑ j, ∑ q ∈ range m, A j (f j q)‖ ≤ U / 2 + V := by
  classical
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hV0 : 0 ≤ V := by
    obtain ⟨ε, -, hε⟩ := hV (fun _ => 0) (fun _ => by simpa using hL0) 0
    simpa using hε 0 le_rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ q => q, fun _ q h => h, fun _ _ _ _ _ h => h, fun m _ => ?_⟩
    simp only [Finset.univ_eq_empty, sum_empty, norm_zero]
    linarith
  set p := n / 2 with hp
  set B : Fin k → ℕ → E := fun j i => (1/2 : ℝ) • (A j (2*i) - A j (2*i+1)) with hB
  have hBL : ∀ j i, ‖B j i‖ ≤ L := by
    intro j i
    simp only [hB, norm_smul]
    have := norm_sub_le (A j (2*i)) (A j (2*i+1))
    have h1 := hAL j (2*i); have h2 := hAL j (2*i+1)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  set w : ℕ → E := fun t => B ⟨t % k, Nat.mod_lt t hk⟩ (t / k) with hw
  obtain ⟨ε, hε, hεV⟩ := hV w (fun t => hBL _ _) (p * k)
  set e : Fin k → ℕ → ℝ := fun j i => ε (i * k + j) with he
  have he1 : ∀ j i, e j i = 1 ∨ e j i = -1 := fun j i => hε _
  have hsign : ∀ m ≤ p, ‖∑ j, ∑ i ∈ range m, e j i • B j i‖ ≤ V := by
    intro m hm
    have hrw : ∑ j, ∑ i ∈ range m, e j i • B j i = ∑ t ∈ range (m*k), ε t • w t := by
      rw [sum_blocks, Finset.sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun j => ε (i * k + j) • w (i * k + j)) k]
      refine sum_congr rfl (fun j _ => ?_)
      have h1 : (i * k + (j : ℕ)) % k = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      have h2 : (i * k + (j : ℕ)) / k = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, zero_add]
      simp only [hw, he]
      congr 2
      · exact Fin.ext h1.symm
      · exact h2.symm
    rw [hrw]
    exact hεV _ (Nat.mul_le_mul_right _ hm)
  set c : Fin k → ℕ → ℕ := fun j i => if 0 < e j i then 0 else 1 with hc
  have hc1 : ∀ j i, c j i ≤ 1 := fun j i => by simp only [hc]; split_ifs <;> omega
  set f : Fin k → ℕ → ℕ := fun j q => if q < p then 2*q + c j q
    else if n - p ≤ q then 2*(n-1-q) + 1 - c j (n-1-q) else n - 1 with hf
  have hmap : ∀ j q, q < n → f j q < n := by
    intro j q hq
    have := hc1 j q; have := hc1 j (n-1-q)
    simp only [hf]
    split_ifs <;> omega
  have hinj : ∀ j q1 q2, q1 < n → q2 < n → f j q1 = f j q2 → q1 = q2 := by
    intro j q1 q2 h1 h2 heq
    have a1 := hc1 j q1; have a2 := hc1 j q2
    have a3 := hc1 j (n-1-q1); have a4 := hc1 j (n-1-q2)
    simp only [hf] at heq
    split_ifs at heq with g1 g2 g3 g4 g5 g6 g7 g8 <;> try omega
    · have hq : q1 = n - 1 - q2 := by omega
      have : c j q1 = c j (n-1-q2) := by rw [hq]
      omega
    · have hq : q2 = n - 1 - q1 := by omega
      have : c j q2 = c j (n-1-q1) := by rw [hq]
      omega
  have hfront : ∀ j q, q < p →
      A j (f j q) = (1/2 : ℝ) • (A j (2*q) + A j (2*q+1)) + e j q • B j q := by
    intro j q hq
    have hfq : f j q = 2*q + c j q := by simp only [hf, if_pos hq]
    rw [hfq]
    rcases he1 j q with h | h
    · have : c j q = 0 := by simp [hc, h]
      rw [this, h, add_zero]; simp only [hB]; module
    · have : c j q = 1 := by simp [hc, h]
      rw [this, h]; simp only [hB]; module
  have hback : ∀ j i, i < p → p < n - 1 - i + 1 →
      A j (f j (n-1-i)) = (1/2 : ℝ) • (A j (2*i) + A j (2*i+1)) - e j i • B j i := by
    intro j i hi hgt
    have hn : n - 1 - i < n := by omega
    have hfq : f j (n-1-i) = 2*i + 1 - c j i := by
      have h1 : ¬ (n - 1 - i < p) := by omega
      have h2 : n - p ≤ n - 1 - i := by omega
      have h3 : n - 1 - (n - 1 - i) = i := by omega
      simp only [hf, if_neg h1, if_pos h2, h3]
    rw [hfq]
    rcases he1 j i with h | h
    · have : c j i = 0 := by simp [hc, h]
      rw [this, h, Nat.sub_zero]; simp only [hB]; module
    · have : c j i = 1 := by simp [hc, h]
      rw [this, h, Nat.add_sub_cancel]; simp only [hB]; module
  refine ⟨f, hmap, hinj, ?_⟩
  intro m hm
  by_cases hmp : m ≤ p
  · have hrow : ∀ j, ∑ q ∈ range m, A j (f j q) =
        (1/2 : ℝ) • ∑ i ∈ range (2*m), A j i + ∑ i ∈ range m, e j i • B j i := by
      intro j
      rw [← sum_pairs, smul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun q hq => hfront j q (by have := mem_range.mp hq; omega))
    simp only [hrow, sum_add_distrib, ← smul_sum]
    calc ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*m), A j i + ∑ j, ∑ i ∈ range m, e j i • B j i‖
        ≤ ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*m), A j i‖ + ‖∑ j, ∑ i ∈ range m, e j i • B j i‖ :=
          norm_add_le _ _
      _ ≤ (1/2) * U + V := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
          gcongr
          · exact hU _ (by omega)
          · exact hsign m hmp
      _ = U / 2 + V := by ring
  · push Not at hmp
    have hrow : ∀ j, ∑ q ∈ range m, A j (f j q) = ∑ i ∈ range n, A j i -
        ((1/2 : ℝ) • ∑ i ∈ range (2*(n-m)), A j i - ∑ i ∈ range (n-m), e j i • B j i) := by
      intro j
      have hsplit := sum_range_add_sum_Ico (fun q => A j (f j q)) hm
      rw [sum_perm_range n (f j) (hmap j) (hinj j)] at hsplit
      have hT : ∑ q ∈ Ico m n, A j (f j q) = (1/2 : ℝ) • ∑ i ∈ range (2*(n-m)), A j i -
          ∑ i ∈ range (n-m), e j i • B j i := by
        rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
        rw [← sum_pairs, smul_sum, ← sum_sub_distrib]
        refine sum_congr rfl (fun i hi => ?_)
        have hi' := mem_range.mp hi
        have h1 : m + (n - m - 1 - i) = n - 1 - i := by omega
        rw [h1]
        exact hback j i (by omega) (by omega)
      rw [← hsplit, hT]
      abel
    simp only [hrow, sum_sub_distrib, hsum, ← smul_sum, zero_sub, norm_neg]
    calc ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*(n-m)), A j i - ∑ j, ∑ i ∈ range (n-m), e j i • B j i‖
        ≤ ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*(n-m)), A j i‖ +
          ‖∑ j, ∑ i ∈ range (n-m), e j i • B j i‖ := norm_sub_le _ _
      _ ≤ (1/2) * U + V := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
          gcongr
          · exact hU _ (by omega)
          · exact hsign _ (by omega)
      _ = U / 2 + V := by ring
def Rearr (n k : ℕ) (A A' : Fin k → ℕ → E) : Prop :=
  ∀ j, ∃ g : ℕ → ℕ, (∀ q < n, g q < n) ∧ (∀ q1 q2, q1 < n → q2 < n → g q1 = g q2 → q1 = q2) ∧
    ∀ q < n, A' j q = A j (g q)
theorem iterate (k n : ℕ) (A : Fin k → ℕ → E) (L U0 V : ℝ) (hL0 : 0 ≤ L)
    (hAL : ∀ j i, ‖A j i‖ ≤ L) (hsum : ∑ j, ∑ i ∈ range n, A j i = 0)
    (hU0 : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ U0)
    (hV : ∀ w : ℕ → E, (∀ i, ‖w i‖ ≤ L) → ∀ N, ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ m ≤ N, ‖∑ i ∈ range m, ε i • w i‖ ≤ V) (hV0 : 0 ≤ V) :
    ∀ t : ℕ, ∃ A' : Fin k → ℕ → E, Rearr n k A A' ∧ (∀ j i, ‖A' j i‖ ≤ L) ∧
      (∑ j, ∑ i ∈ range n, A' j i = 0) ∧
      ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A' j i‖ ≤ U0 / 2 ^ t + 2 * V := by
  intro t
  induction t with
  | zero =>
    refine ⟨A, fun j => ⟨id, fun q h => h, fun _ _ _ _ h => h, fun _ _ => rfl⟩, hAL, hsum, ?_⟩
    intro m hm
    have := hU0 m hm
    simp only [pow_zero, div_one]
    linarith
  | succ t ih =>
    obtain ⟨A', hR, hL', hs', hb'⟩ := ih
    obtain ⟨f, hmap, hinj, hbnd⟩ :=
      transfer_step k n A' L (U0 / 2 ^ t + 2 * V) V hL0 hL' hs' hb' hV
    refine ⟨fun j q => A' j (f j q), ?_, fun j i => hL' _ _, ?_, ?_⟩
    · intro j
      obtain ⟨g, hg1, hg2, hg3⟩ := hR j
      refine ⟨fun q => g (f j q), fun q hq => hg1 _ (hmap j q hq),
        fun q1 q2 h1 h2 h => hinj j q1 q2 h1 h2 (hg2 _ _ (hmap j _ h1) (hmap j _ h2) h),
        fun q hq => hg3 _ (hmap j q hq)⟩
    · simp only
      rw [← hs']
      exact sum_congr rfl (fun j _ => sum_perm_range n (f j) (hmap j) (hinj j) (A' j))
    · intro m hm
      have := hbnd m hm
      have h2 : U0 / 2 ^ (t+1) = (U0 / 2 ^ t) / 2 := by rw [pow_succ, div_div]
      rw [h2]
      linarith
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
end FourBlockIP.FPT.L5.K2
namespace FourBlockIP.FPT.L5
open FourBlockIP.FPT.L5.K2 in
theorem colorful_steinitz (d k n : ℕ) (a : Fin k → Fin n → (Fin d → ℝ)) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ j i, ‖a j i‖ ≤ L) (hsum : ∑ j, ∑ i, a j i = 0) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤
        (4 * d + 1 : ℝ) * L := by
  classical
  set A : Fin k → ℕ → (Fin d → ℝ) := fun j i => if h : i < n then a j ⟨i, h⟩ else 0 with hA
  have hAL : ∀ j i, ‖A j i‖ ≤ L := by
    intro j i; simp only [hA]; split_ifs
    · exact hL _ _
    · simpa using hL0
  have hAsum : ∑ j, ∑ i ∈ range n, A j i = 0 := by
    rw [← hsum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun i => A j i) n]
    refine sum_congr rfl (fun i _ => ?_)
    simp [hA, i.2]
  have hU0 : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ (k * n : ℝ) * L := by
    intro m hm
    calc ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ ∑ j : Fin k, ∑ i ∈ range m, ‖A j i‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_sum_le _ _))
      _ ≤ ∑ j : Fin k, ∑ i ∈ range m, L := sum_le_sum (fun j _ => sum_le_sum (fun i _ => hAL j i))
      _ = (k * m : ℝ) * L := by simp; ring
      _ ≤ (k * n : ℝ) * L := by
          apply mul_le_mul_of_nonneg_right _ hL0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hm
  have hdim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hV : ∀ w : ℕ → (Fin d → ℝ), (∀ i, ‖w i‖ ≤ L) → ∀ N, ∃ ε : ℕ → ℝ,
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m ≤ N, ‖∑ i ∈ range m, ε i • w i‖ ≤ 2 * d * L :=
    fun w hw N => signs d hdim w L hw N
  obtain ⟨A', hR, -, -, hb⟩ := iterate k n A L ((k * n : ℝ) * L) (2 * d * L) hL0 hAL hAsum hU0
    hV (by positivity) (k * n)
  choose g hg1 hg2 hg3 using hR
  let σ : Fin k → Fin n → Fin n := fun j q => ⟨g j q, hg1 j q q.2⟩
  have hσinj : ∀ j, Function.Injective (σ j) := by
    intro j q1 q2 h
    exact Fin.ext (hg2 j q1 q2 q1.2 q2.2 (congrArg Fin.val h))
  refine ⟨fun j => Equiv.ofBijective (σ j) (Finite.injective_iff_bijective.mp (hσinj j)), ?_⟩
  intro m hm
  have hrow : ∀ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m),
      a j (Equiv.ofBijective (σ j) (Finite.injective_iff_bijective.mp (hσinj j)) i) =
      ∑ q ∈ range m, A' j q := by
    intro j
    rw [sum_fin_filter n m hm]
    refine sum_congr rfl (fun q hq => ?_)
    have hqn : q < n := lt_of_lt_of_le (mem_range.mp hq) hm
    rw [dif_pos hqn, hg3 j q hqn]
    simp [hA, σ, hg1 j q hqn]
  simp only [hrow]
  refine (hb m hm).trans ?_
  have hkn : (k * n : ℝ) * L / 2 ^ (k * n) ≤ L := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((k * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k * n) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k * n)).le
    push_cast at h1
    nlinarith
  linarith
end FourBlockIP.FPT.L5
end
section
open Matrix
namespace FourBlockIP.FPT.L5.K3
theorem conf_iff (a b : ℤ) :
    (0 ≤ a * b ∧ |a| ≤ |b|) ↔ ((0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h2; exact Or.inl ⟨ha, h2⟩
    · rcases eq_or_lt_of_le ha with h | h
      · right; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rcases eq_or_lt_of_le ha with h | h
      · left; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h2; exact Or.inr ⟨by linarith, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨mul_nonneg h1 (by linarith), by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : (0:ℤ) ≤ b)]; exact h2⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos h2 (by linarith), by
        rw [abs_of_nonpos h2, abs_of_nonpos (by linarith : b ≤ 0)]; linarith⟩
theorem conf_iff' {τ : Type*} (y x : τ → ℤ) :
    Conf y x ↔ ∀ j, (0 ≤ y j ∧ y j ≤ x j) ∨ (x j ≤ y j ∧ y j ≤ 0) := by
  simp only [Conf, conf_iff]
theorem conf_trans {τ : Type*} {g y x : τ → ℤ} (h1 : Conf g y) (h2 : Conf y x) : Conf g x := by
  rw [conf_iff'] at *
  intro j; have := h1 j; have := h2 j; omega
theorem conf_sub {τ : Type*} {y x : τ → ℤ} (h : Conf y x) : Conf (x - y) x := by
  rw [conf_iff'] at *
  intro j; have := h j; simp only [Pi.sub_apply]; omega
theorem conf_refl {τ : Type*} (x : τ → ℤ) : Conf x x := by
  rw [conf_iff']; intro j; omega
section
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
theorem minimal_bound (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (x : τ → ℤ) (hx : A *ᵥ x = 0)
    (hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x) :
    ∑ j, (x j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ := by
  classical
  by_contra hlt
  push Not at hlt
  set T := ∑ j, (x j).natAbs with hT
  set S := Σ j : τ, Fin (x j).natAbs
  have hS : Fintype.card S = T := by simp [S, Fintype.card_sigma, hT]
  set e : Fin T ≃ S := (Fintype.equivFinOfCardEq hS).symm
  set sg : τ → ℤ := fun j => Int.sign (x j)
  set vZ : Fin T → ρ → ℤ := fun k r => A r (e k).1 * sg (e k).1
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvZsum : ∀ r, ∑ k, vZ k r = 0 := by
    intro r
    have h1 : ∑ k, vZ k r = ∑ s : S, A r s.1 * sg s.1 := by
      exact Equiv.sum_comp e (fun s : S => A r s.1 * sg s.1)
    rw [h1]
    have h2 : ∑ s : S, A r s.1 * sg s.1 = ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j :=
      Fintype.sum_sigma (fun s : S => A r s.1 * sg s.1)
    rw [h2]
    have h3 : ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j = (A *ᵥ x) r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have := Int.sign_mul_natAbs (x j)
      simp only [sg]; linear_combination (A r j) * this
    rw [h3, hx]; rfl
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hvZsum r]; simp
  have hvZb : ∀ k r, |vZ k r| ≤ (Δ : ℤ) := by
    intro k r
    simp only [vZ, sg, abs_mul]
    have : |Int.sign (x (e k).1)| ≤ 1 := by
      rcases Int.sign_trichotomy (x (e k).1) with h | h | h <;> rw [h] <;> simp
    have h0 := hA r (e k).1
    calc |A r (e k).1| * |Int.sign (x (e k).1)| ≤ Δ * 1 := by
          apply mul_le_mul h0 this (abs_nonneg _) (by positivity)
      _ = Δ := by ring
  have hvnorm : ∀ k, ‖v k‖ ≤ (Δ : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hvZb k r
  set m := Fintype.card ρ
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * Δ := by
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (Δ : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * Δ : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * Δ := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * Δ := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * Δ : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * Δ + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑Δ + 1 - -(↑m * ↑Δ) : ℤ) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * Δ + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  set φ : Fin T → τ := fun i => (e (σ i)).1
  set cnt : τ → ℕ := fun j => (W.filter (fun i => φ i = j)).card
  have hfull : ∀ j, (Finset.univ.filter (fun i : Fin T => φ i = j)).card = (x j).natAbs := by
    intro j
    rw [← Fintype.card_subtype]
    have e1 : {i : Fin T // φ i = j} ≃ {s : S // s.1 = j} :=
      Equiv.subtypeEquiv ((σ.trans e)) (fun i => by simp [φ])
    rw [Fintype.card_congr (e1.trans (Equiv.sigmaSubtype j)), Fintype.card_fin]
  have hcnt_le : ∀ j, cnt j ≤ (x j).natAbs := by
    intro j; rw [← hfull j]
    apply Finset.card_le_card; intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  set y : τ → ℤ := fun j => sg j * (cnt j : ℤ)
  have hyker : A *ᵥ y = 0 := by
    funext r
    simp only [mulVec, dotProduct, y, Pi.zero_apply]
    rw [← hWsum r, ← Finset.sum_fiberwise W φ (fun i => vZ (σ i) r)]
    apply Finset.sum_congr rfl; intro j _
    have : ∀ i ∈ W.filter (fun i => φ i = j), vZ (σ i) r = A r j * sg j := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp only [vZ]; rw [← hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; simp only [cnt]; ring
  have hyconf : Conf y x := by
    rw [conf_iff']; intro j
    have hc := hcnt_le j
    simp only [y, sg]
    rcases Int.sign_trichotomy (x j) with h | h | h <;> rw [h]
    · have : 0 < x j := Int.sign_eq_one_iff_pos.mp h
      left; constructor <;> omega
    · have : x j = 0 := Int.sign_eq_zero_iff_zero.mp h
      simp [this]
    · have : x j < 0 := Int.sign_eq_neg_one_iff_neg.mp h
      right; constructor <;> omega
  have hy0 : y ≠ 0 := by
    intro h0
    have hbW : b ∈ W := by simp [W, hab]
    have hpos : 1 ≤ cnt (φ b) := by
      apply Finset.card_pos.mpr; exact ⟨b, by simp [hbW]⟩
    have hx0 : x (φ b) ≠ 0 := by have := hcnt_le (φ b); omega
    have := congrFun h0 (φ b)
    simp only [y, sg, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hx0 (Int.sign_eq_zero_iff_zero.mp h)
    · omega
  have hyx : y ≠ x := by
    intro hyx
    set z : Fin T := ⟨0, hT0⟩
    have hzW : z ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, z]; omega
    have hlt2 : cnt (φ z) < (x (φ z)).natAbs := by
      rw [← hfull (φ z)]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨z, by simp, by simp [hzW]⟩
      · intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have := congrFun hyx (φ z)
    simp only [y, sg] at this
    have h2 := Int.sign_mul_natAbs (x (φ z))
    rcases Int.sign_trichotomy (x (φ z)) with h | h | h <;> rw [h] at this h2 <;> omega
  exact hyx (hmin y hyker hyconf hy0)
end
end FourBlockIP.FPT.L5.K3
namespace FourBlockIP.FPT.L5
open FourBlockIP.FPT.L5.K3 in
theorem graver_decomp {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) :
    GraverDecomp A ((2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ) := by
  classical
  intro x
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro hx
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conf y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hpos : ∀ z : τ → ℤ, z ≠ 0 → 0 < ∑ j, (z j).natAbs := by
      intro z hz
      obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
      exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := hpos _ hxy0; omega) y rfl hy
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := hpos _ hy0; omega) (x - y) rfl
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero])
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3⟩
      · obtain ⟨a1, a2, a3⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    have hmin : ∀ y, A *ᵥ y = 0 → Conf y x → y ≠ 0 → y = x := hsplit
    have hb := minimal_bound A Δ hA x hx hmin
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    refine ⟨hx, conf_refl _, fun j => ?_⟩
    have h1 : (g j).natAbs ≤ ∑ j, (g j).natAbs :=
      Finset.single_le_sum (f := fun j => (g j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ((g j).natAbs : ℤ) ≤ ((2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ : ℕ) := by
      exact_mod_cast h1.trans hb
    rw [Int.abs_eq_natAbs]; exact h2
open FourBlockIP.FPT.L5.K3 in
theorem graver_decomp_col {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (B : Matrix ρ (Fin 1) ℤ) (Δ : ℕ) (hB : ∀ i j, |B i j| ≤ (Δ : ℤ)) :
    GraverDecomp (Matrix.fromBlocks B (1 : Matrix ρ ρ ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ)
      (0 : Matrix (Fin 0) ρ ℤ)) (max Δ 1) := by
  intro x hx
  set t := x (Sum.inl 0)
  have hw : ∀ i, x (Sum.inr i) = - (t * B i 0) := by
    intro i
    have := congrFun hx (Sum.inl i)
    rw [Matrix.fromBlocks_mulVec] at this
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Function.comp_apply,
      Pi.zero_apply] at this
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply] at this
    have ht : t = x (Sum.inl 0) := rfl
    rw [← ht] at this; linarith
  set g : Fin 1 ⊕ ρ → ℤ := Sum.elim (fun _ => Int.sign t) (fun i => - (Int.sign t * B i 0))
  have hgx : x = (t.natAbs : ℤ) • g := by
    funext j
    rcases j with j | i
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      simp only [g, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
      have := Int.sign_mul_natAbs t; rw [mul_comm] at this; exact this.symm
    · simp only [g, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
      rw [hw i]
      have := Int.sign_mul_natAbs t
      calc -(t * B i 0) = -((Int.sign t * (t.natAbs : ℤ)) * B i 0) := by rw [this]
        _ = (t.natAbs : ℤ) * -(Int.sign t * B i 0) := by ring
  have hgk : Matrix.fromBlocks B (1 : Matrix ρ ρ ℤ) (0 : Matrix (Fin 0) (Fin 1) ℤ)
      (0 : Matrix (Fin 0) ρ ℤ) *ᵥ g = 0 := by
    funext j
    rcases j with i | i
    · rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Function.comp_apply, g,
        Sum.elim_inr, Pi.zero_apply]
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply, Sum.elim_inl]
      ring
    · exact Fin.elim0 i
  refine ⟨List.replicate t.natAbs g, ?_, ?_⟩
  · intro g' hg'
    rw [List.eq_of_mem_replicate hg']
    refine ⟨hgk, ?_, ?_⟩
    · rw [conf_iff']
      intro j
      rcases j with j | i
      · have : j = 0 := Subsingleton.elim _ _
        subst this
        simp only [g, Sum.elim_inl]
        show (0 ≤ t.sign ∧ t.sign ≤ t) ∨ (t ≤ t.sign ∧ t.sign ≤ 0)
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h]
        · have := Int.sign_eq_one_iff_pos.mp h; omega
        · have := Int.sign_eq_zero_iff_zero.mp h; omega
        · have := Int.sign_eq_neg_one_iff_neg.mp h; omega
      · simp only [g, Sum.elim_inr]
        rw [hw i]
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h]
        · have := Int.sign_eq_one_iff_pos.mp h
          rcases le_total 0 (B i 0) with hb | hb
          · right; constructor <;> nlinarith
          · left; constructor <;> nlinarith
        · have := Int.sign_eq_zero_iff_zero.mp h; rw [this]; simp
        · have := Int.sign_eq_neg_one_iff_neg.mp h
          rcases le_total 0 (B i 0) with hb | hb
          · left; constructor <;> nlinarith
          · right; constructor <;> nlinarith
    · intro j
      have hs : |Int.sign t| ≤ 1 := by
        rcases Int.sign_trichotomy t with h | h | h <;> rw [h] <;> simp
      rcases j with j | i
      · simp only [g, Sum.elim_inl]
        calc |Int.sign t| ≤ 1 := hs
          _ ≤ ((max Δ 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right Δ 1
      · simp only [g, Sum.elim_inr, abs_neg, abs_mul]
        calc |Int.sign t| * |B i 0| ≤ 1 * Δ := mul_le_mul hs (hB i 0) (abs_nonneg _) (by norm_num)
          _ ≤ ((max Δ 1 : ℕ) : ℤ) := by rw [one_mul]; exact_mod_cast le_max_left Δ 1
  · rw [List.sum_replicate, hgx, natCast_zsmul]
end FourBlockIP.FPT.L5
end
section
open Matrix
namespace FourBlockIP.FPT.L5
namespace K4
theorem abs_pair_le (e1 e2 δ : ℤ) (h : (0 ≤ δ ∧ δ ≤ e2 - e1) ∨ (e2 - e1 ≤ δ ∧ δ ≤ 0)) :
    |e1 + δ| + |e2 - δ| ≤ |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem abs_pair_lt (e1 e2 δ : ℤ) (he1 : e1 < 0) (he2 : 0 < e2) (hδ : 0 < δ)
    (hδ2 : δ < e2 - e1) :
    |e1 + δ| + |e2 - δ| < |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem conf_between (g x : ℤ) (h1 : 0 ≤ g * x) (h2 : |g| ≤ |x|) :
    (0 ≤ g ∧ g ≤ x) ∨ (x ≤ g ∧ g ≤ 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · right
    have : g ≤ 0 := by
      by_contra hg; push Not at hg
      have := mul_neg_of_pos_of_neg hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
  · subst hx; simp at h2; omega
  · left
    have : 0 ≤ g := by
      by_contra hg; push Not at hg
      have := mul_neg_of_neg_of_pos hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
theorem list_sum_apply {τ : Type} (gs : List (τ → ℤ)) (t : τ) :
    gs.sum t = (gs.map (fun g => g t)).sum := by
  induction gs with
  | nil => simp
  | cons a l ih => simp [ih]
theorem exists_pos_of_sum_pos {τ : Type} (gs : List (τ → ℤ)) (t : τ) (h : 0 < gs.sum t) :
    ∃ g ∈ gs, 0 < g t := by
  by_contra hc
  push Not at hc
  have : gs.sum t ≤ 0 := by
    clear h
    induction gs with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, Pi.add_apply]
      have h1 := hc a (List.mem_cons_self)
      have h2 := ih (fun g hg => hc g (List.mem_cons_of_mem _ hg))
      linarith
  omega
theorem balance_aux {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ)
    (hA : GraverDecomp A U) (k : ℕ) (c : ρ → ℤ) (S : τ → ℤ) :
    ∀ (n : ℕ) (zs : Fin k → τ → ℤ), (∑ j, ∑ t, |(k : ℤ) * zs j t - S t|).toNat = n →
      (∀ j, A *ᵥ zs j = c) → ∑ j, zs j = S →
      ∃ zs' : Fin k → τ → ℤ, (∀ j, A *ᵥ zs' j = c) ∧ ∑ j, zs' j = S ∧
        (∀ j t, |(k : ℤ) * zs' j t - S t| ≤ (k : ℤ) * U) ∧
        (∀ t (lo : ℤ), (∀ i, lo ≤ zs i t) → ∀ j, lo ≤ zs' j t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro zs hn hc hS
  by_cases hgood : ∀ j t, |(k : ℤ) * zs j t - S t| ≤ (k : ℤ) * U
  · exact ⟨zs, hc, hS, hgood, fun t lo h j => h j⟩
  push Not at hgood
  obtain ⟨j0, t0, hbad⟩ := hgood
  have hkpos : 0 < k := Fin.pos j0
  set e : Fin k → τ → ℤ := fun j t => (k : ℤ) * zs j t - S t with he
  have hSt : ∀ t, ∑ j, zs j t = S t := by
    intro t; rw [← hS, Finset.sum_apply]
  have hesum : ∑ j, e j t0 = 0 := by
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hSt, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hU0 : (0 : ℤ) ≤ (k : ℤ) * U := by positivity
  obtain ⟨j1, j2, h1, h2, hgap⟩ : ∃ j1 j2, e j1 t0 < 0 ∧ 0 < e j2 t0 ∧
      (k : ℤ) * U < e j2 t0 - e j1 t0 := by
    rcases abs_cases (e j0 t0) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · 
      have hpos : (k : ℤ) * U < e j0 t0 := by
        have : |(k : ℤ) * zs j0 t0 - S t0| = e j0 t0 := ha
        linarith
      obtain ⟨j1, hj1⟩ : ∃ j1, e j1 t0 < 0 := by
        by_contra hc'
        push Not at hc'
        have : (0 : ℤ) < ∑ j, e j t0 :=
          Finset.sum_pos' (fun j _ => hc' j) ⟨j0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨j1, j0, hj1, by linarith, by linarith⟩
    · have hneg : e j0 t0 < -((k : ℤ) * U) := by
        have : |(k : ℤ) * zs j0 t0 - S t0| = -e j0 t0 := ha
        linarith
      obtain ⟨j2, hj2⟩ : ∃ j2, 0 < e j2 t0 := by
        by_contra hc'
        push Not at hc'
        have : ∑ j, e j t0 < 0 :=
          Finset.sum_neg' (fun j _ => hc' j) ⟨j0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨j0, j2, by linarith, hj2, by linarith⟩
  have hj12 : j1 ≠ j2 := by intro h; subst h; linarith
  set x : τ → ℤ := zs j2 - zs j1 with hx
  have hAx : A *ᵥ x = 0 := by
    rw [hx, Matrix.mulVec_sub, hc, hc, sub_self]
  obtain ⟨gs, hgs, hgsum⟩ := hA x hAx
  have hxt0 : 0 < x t0 := by
    have : e j2 t0 - e j1 t0 = (k : ℤ) * x t0 := by
      simp only [he, hx, Pi.sub_apply]; ring
    have hk : (0 : ℤ) < k := by exact_mod_cast hkpos
    nlinarith
  obtain ⟨g, hg, hgt0⟩ := exists_pos_of_sum_pos gs t0 (by rw [hgsum]; exact hxt0)
  obtain ⟨hAg, hconf, hgU⟩ := hgs g hg
  set zs' : Fin k → τ → ℤ := fun j => zs j + (if j = j1 then g else 0) - (if j = j2 then g else 0)
    with hzs'
  have hz1 : ∀ t, zs' j1 t = zs j1 t + g t := by
    intro t; simp [hzs', hj12]
  have hz2 : ∀ t, zs' j2 t = zs j2 t - g t := by
    intro t; simp [hzs', hj12.symm]
  have hzo : ∀ j, j ≠ j1 → j ≠ j2 → zs' j = zs j := by
    intro j h1 h2; simp [hzs', h1, h2]
  have hc' : ∀ j, A *ᵥ zs' j = c := by
    intro j
    simp only [hzs']
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, hc]
    split_ifs <;> simp [hAg]
  have hS' : ∑ j, zs' j = S := by
    simp only [hzs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hS]
    abel
  have hbet : ∀ t, (0 ≤ g t ∧ g t ≤ x t) ∨ (x t ≤ g t ∧ g t ≤ 0) :=
    fun t => conf_between (g t) (x t) (hconf t).1 (hconf t).2
  have hk0 : (0 : ℤ) ≤ k := by positivity
  set φ : (Fin k → τ → ℤ) → Fin k → ℤ := fun w j => ∑ t, |(k : ℤ) * w j t - S t| with hφ
  have hpair : φ zs' j1 + φ zs' j2 < φ zs j1 + φ zs j2 := by
    simp only [hφ, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro t _
      rw [hz1, hz2]
      have := abs_pair_le (e j1 t) (e j2 t) ((k : ℤ) * g t) (by
        have hd : e j2 t - e j1 t = (k : ℤ) * x t := by
          simp only [he, hx, Pi.sub_apply]; ring
        rw [hd]
        rcases hbet t with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨mul_nonneg hk0 a, mul_le_mul_of_nonneg_left b hk0⟩
        · right; exact ⟨mul_le_mul_of_nonneg_left a hk0, mul_nonpos_of_nonneg_of_nonpos hk0 b⟩)
      simp only [he] at this
      have e1 : (k : ℤ) * (zs j1 t + g t) - S t = (k : ℤ) * zs j1 t - S t + (k : ℤ) * g t := by ring
      have e2 : (k : ℤ) * (zs j2 t - g t) - S t = (k : ℤ) * zs j2 t - S t - (k : ℤ) * g t := by ring
      rw [e1, e2]; exact this
    · refine ⟨t0, Finset.mem_univ _, ?_⟩
      rw [hz1, hz2]
      have hk : (0 : ℤ) < k := by exact_mod_cast hkpos
      have hgle : g t0 ≤ U := le_trans (le_abs_self _) (hgU t0)
      have := abs_pair_lt (e j1 t0) (e j2 t0) ((k : ℤ) * g t0) h1 h2 (mul_pos hk hgt0)
        (by
          have : (k : ℤ) * g t0 ≤ (k : ℤ) * U := mul_le_mul_of_nonneg_left hgle hk0
          linarith)
      simp only [he] at this
      have e1 : (k : ℤ) * (zs j1 t0 + g t0) - S t0 = (k : ℤ) * zs j1 t0 - S t0 + (k : ℤ) * g t0 := by ring
      have e2 : (k : ℤ) * (zs j2 t0 - g t0) - S t0 = (k : ℤ) * zs j2 t0 - S t0 - (k : ℤ) * g t0 := by ring
      rw [e1, e2]; exact this
  have hdiff : ∑ j, (φ zs' j - φ zs j) = (φ zs' j1 - φ zs j1) + (φ zs' j2 - φ zs j2) := by
    apply Fintype.sum_eq_add j1 j2 hj12
    intro j ⟨h1, h2⟩
    show (∑ t, |(k:ℤ) * zs' j t - S t|) - ∑ t, |(k:ℤ) * zs j t - S t| = 0
    rw [hzo j h1 h2]; ring
  have hlt : ∑ j, φ zs' j < ∑ j, φ zs j := by
    have : ∑ j, φ zs' j - ∑ j, φ zs j < 0 := by
      rw [← Finset.sum_sub_distrib, hdiff]; linarith
    linarith
  have hnn : 0 ≤ ∑ j, φ zs' j := by
    apply Finset.sum_nonneg; intro j _; apply Finset.sum_nonneg; intro t _; exact abs_nonneg _
  have hlt' : (∑ j, ∑ t, |(k : ℤ) * zs' j t - S t|).toNat < n := by
    rw [← hn]
    have hh : ∑ j, φ zs' j = ∑ j, ∑ t, |(k : ℤ) * zs' j t - S t| := rfl
    have hh2 : ∑ j, φ zs j = ∑ j, ∑ t, |(k : ℤ) * zs j t - S t| := rfl
    rw [← hh, ← hh2]
    omega
  obtain ⟨zs'', h1'', h2'', h3'', h4''⟩ := ih _ hlt' zs' rfl hc' hS'
  refine ⟨zs'', h1'', h2'', h3'', ?_⟩
  intro t lo hlo
  apply h4'' t lo
  intro j
  by_cases hja : j = j1
  · subst hja
    rw [hz1]
    rcases hbet t with ⟨a, b⟩ | ⟨a, b⟩
    · have := hlo j; linarith
    · have := hlo j2; simp only [hx, Pi.sub_apply] at a; linarith
  · by_cases hjb : j = j2
    · subst hjb
      rw [hz2]
      rcases hbet t with ⟨a, b⟩ | ⟨a, b⟩
      · have := hlo j1; simp only [hx, Pi.sub_apply] at b; linarith
      · have := hlo j; linarith
    · rw [hzo j hja hjb]; exact hlo j
end K4
theorem balance {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ) (hA : GraverDecomp A U)
    (k : ℕ) (ys : Fin k → τ → ℤ) (c : ρ → ℤ) (hc : ∀ j, A *ᵥ ys j = c) :
    ∃ ys' : Fin k → τ → ℤ, (∀ j, A *ᵥ ys' j = c) ∧ ∑ j, ys' j = ∑ j, ys j ∧
      (∀ j t, |(k : ℤ) * ys' j t - ∑ i, ys i t| ≤ (k : ℤ) * U) ∧
      (∀ t (lo : ℤ), (∀ i, lo ≤ ys i t) → ∀ j, lo ≤ ys' j t) := by
  obtain ⟨ys', h1, h2, h3, h4⟩ :=
    K4.balance_aux A U hA k c (∑ i, ys i) _ ys rfl hc rfl
  refine ⟨ys', h1, h2, ?_, h4⟩
  intro j t
  have := h3 j t
  rwa [Finset.sum_apply] at this
end FourBlockIP.FPT.L5
end
section
open Matrix Finset
namespace FourBlockIP.FPT.L5.K5
theorem sqrt_pow_le (K : ℕ) : K ^ Nat.sqrt K ≤ 4 ^ K := by
  set s := Nat.sqrt K
  have h1 : K < (s + 1) * (s + 1) := Nat.lt_succ_sqrt K
  have h2 : s * s ≤ K := Nat.sqrt_le K
  have h3 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
  calc K ^ s ≤ ((s + 1) * (s + 1)) ^ s := Nat.pow_le_pow_left h1.le _
    _ ≤ (2 ^ s * 2 ^ s) ^ s := Nat.pow_le_pow_left (Nat.mul_le_mul h3 h3) _
    _ = 4 ^ (s * s) := by
        rw [← pow_add, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    _ ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) h2
theorem lcm_le (K : ℕ) : Nat.lcmUpto K ≤ 16 ^ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [Nat.lcmUpto]
  rw [Nat.lcmUpto_eq_prod_pow_log]
  have hfac : ∀ p ∈ Nat.primesLE K, p ^ p.log K ≤ (if p * p ≤ K then K else p) := by
    intro p hp
    have hpp := (Nat.mem_primesLE.1 hp).2
    split_ifs with h
    · exact Nat.pow_log_le_self p (by omega)
    · have : p.log K < 2 := Nat.log_lt_of_lt_pow (by omega) (by rw [pow_two]; omega)
      calc p ^ p.log K ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos (by omega)
        _ = p := pow_one p
  calc ∏ p ∈ Nat.primesLE K, p ^ p.log K
      ≤ ∏ p ∈ Nat.primesLE K, (if p * p ≤ K then K else p) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hfac
    _ = (∏ p ∈ (Nat.primesLE K).filter (fun p => p * p ≤ K), K) *
          ∏ p ∈ (Nat.primesLE K).filter (fun p => ¬ p * p ≤ K), p := Finset.prod_ite _ _
    _ ≤ 4 ^ K * 4 ^ K := by
        apply Nat.mul_le_mul
        · rw [Finset.prod_const]
          have hc : ((Nat.primesLE K).filter (fun p => p * p ≤ K)).card ≤ Nat.sqrt K := by
            calc _ ≤ (Finset.Icc 1 (Nat.sqrt K)).card := by
                  apply Finset.card_le_card
                  intro p hp
                  simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
                  simp only [Finset.mem_Icc]
                  exact ⟨hp.1.2.one_le, Nat.le_sqrt.2 hp.2⟩
              _ = Nat.sqrt K := by simp
          calc K ^ _ ≤ K ^ Nat.sqrt K := Nat.pow_le_pow_right hK hc
            _ ≤ 4 ^ K := sqrt_pow_le K
        · calc _ ≤ ∏ p ∈ Nat.primesLE K, p :=
                Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
                  (fun p hp _ => (Nat.mem_primesLE.1 hp).2.one_le)
            _ = primorial K := by rw [Nat.primesLE_eq_filter_range]; rfl
            _ ≤ 4 ^ K := primorial_le_four_pow K
    _ = 16 ^ K := by rw [← mul_pow]; norm_num
theorem exists_sub_sum (s : Finset ℕ) (q : ℕ → ℕ) (m : ℕ) (hm : m ≤ ∑ v ∈ s, q v) :
    ∃ b : ℕ → ℕ, (∀ v ∈ s, b v ≤ q v) ∧ ∑ v ∈ s, b v = m := by
  induction s using Finset.induction_on generalizing m with
  | empty => exact ⟨fun _ => 0, by simp, by simp at hm; simp [hm]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hm
    by_cases h : m ≤ ∑ v ∈ s, q v
    · obtain ⟨b, hb1, hb2⟩ := ih m h
      refine ⟨fun v => if v = a then 0 else b v, ?_, ?_⟩
      · intro v hv
        dsimp only
        split_ifs with hva
        · exact Nat.zero_le _
        · rcases Finset.mem_insert.1 hv with h' | h'
          · exact absurd h' hva
          · exact hb1 v h'
      · rw [Finset.sum_insert ha]
        rw [if_pos rfl, zero_add, ← hb2]
        apply Finset.sum_congr rfl
        intro v hv
        rw [if_neg (fun h' : v = a => ha (h' ▸ hv))]
    · refine ⟨fun v => if v = a then m - ∑ v ∈ s, q v else q v, ?_, ?_⟩
      · intro v hv
        dsimp only
        split_ifs with hva
        · subst hva; omega
        · exact le_refl _
      · rw [Finset.sum_insert ha]
        rw [if_pos rfl]
        have : ∑ x ∈ s, (if x = a then m - ∑ v ∈ s, q v else q x) = ∑ x ∈ s, q x := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [if_neg (fun h' : v = a => ha (h' ▸ hv))]
        rw [this]; omega
theorem key (K : ℕ) (hK : 1 ≤ K) {ℓ : ℕ} (w : Fin ℓ → ℕ) (hw : ∀ j, 1 ≤ w j ∧ w j ≤ K)
    (S : Finset (Fin ℓ)) (k : ℕ) (hk : 1 ≤ k) (hS : ∑ j ∈ S, w j = k * Mprime K) :
    ∃ T ⊆ S, ∑ j ∈ T, w j = Mprime K := by
  classical
  set L := lcmUpTo K with hLdef
  have hdvd : ∀ v ∈ Finset.Icc 1 K, v ∣ L := fun v hv => Finset.dvd_lcm (f := id) hv
  have hL : 0 < L := Nat.lcmUpto_pos K
  set c : ℕ → ℕ := fun v => (S.filter (fun j => w j = v)).card with hcdef
  have htot : ∑ j ∈ S, w j = ∑ v ∈ Finset.Icc 1 K, v * c v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := w) (t := Finset.Icc 1 K)
      (fun j _ => Finset.mem_Icc.2 (hw j))]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.1 hj).2), Finset.sum_const,
      smul_eq_mul, mul_comm]
  set d : ℕ → ℕ := fun v => L / v with hddef
  set q : ℕ → ℕ := fun v => c v / d v with hqdef
  set r : ℕ → ℕ := fun v => c v % d v with hrdef
  have hvd : ∀ v ∈ Finset.Icc 1 K, v * d v = L := fun v hv => Nat.mul_div_cancel' (hdvd v hv)
  have hdpos : ∀ v ∈ Finset.Icc 1 K, 0 < d v := by
    intro v hv
    have hv1 := (Finset.mem_Icc.1 hv).1
    exact Nat.div_pos (Nat.le_of_dvd hL (hdvd v hv)) (by omega)
  have hc : ∀ v, c v = d v * q v + r v := fun v => (Nat.div_add_mod (c v) (d v)).symm
  have hvr : ∀ v ∈ Finset.Icc 1 K, v * r v ≤ L - 1 := by
    intro v hv
    have h1 : r v < d v := Nat.mod_lt _ (hdpos v hv)
    have hv1 := (Finset.mem_Icc.1 hv).1
    have : v * r v < v * d v := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    rw [hvd v hv] at this; omega
  set Q := ∑ v ∈ Finset.Icc 1 K, q v with hQ
  set R := ∑ v ∈ Finset.Icc 1 K, v * r v with hR
  have htot2 : ∑ v ∈ Finset.Icc 1 K, v * c v = L * Q + R := by
    rw [hQ, hR, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hc v, mul_add, ← mul_assoc, hvd v hv]
  have hRle : R ≤ K * (L - 1) := by
    calc R ≤ ∑ v ∈ Finset.Icc 1 K, (L - 1) := Finset.sum_le_sum hvr
      _ = K * (L - 1) := by simp
  have hRlt : R < L * K := by
    have : K * (L - 1) + K = L * K := by
      rcases L with _ | L
      · omega
      · simp [Nat.mul_succ, mul_comm]
    omega
  have hMp : Mprime K = L * K := by simp [Mprime, hLdef, mul_comm]
  have heq : L * Q + R = L * (k * K) := by
    rw [← htot2, ← htot, hS, hMp]; ring
  have hQle : Q ≤ k * K := by
    have : L * Q ≤ L * (k * K) := by omega
    exact Nat.le_of_mul_le_mul_left this hL
  set j := k * K - Q with hj
  have hRj : R = L * j := by rw [hj, Nat.mul_sub]; omega
  have hjK : j < K := by
    rw [hRj] at hRlt; exact Nat.lt_of_mul_lt_mul_left hRlt
  have hKk : K ≤ k * K := Nat.le_mul_of_pos_left K (by omega)
  have hm : K - j ≤ Q := by omega
  obtain ⟨b, hb1, hb2⟩ := exists_sub_sum (Finset.Icc 1 K) q (K - j) hm
  set a : ℕ → ℕ := fun v => r v + b v * d v with hadef
  have hac : ∀ v ∈ Finset.Icc 1 K, a v ≤ c v := by
    intro v hv
    have := hb1 v hv
    have : b v * d v ≤ q v * d v := Nat.mul_le_mul_right _ this
    rw [hc v]; simp only [hadef]; nlinarith
  have hTex : ∀ v, ∃ T : Finset (Fin ℓ), T ⊆ S.filter (fun j => w j = v) ∧
      (v ∈ Finset.Icc 1 K → T.card = a v) := by
    intro v
    by_cases hv : v ∈ Finset.Icc 1 K
    · obtain ⟨T, hT1, hT2⟩ := Finset.exists_subset_card_eq (hac v hv)
      exact ⟨T, hT1, fun _ => hT2⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hv⟩
  choose Tf hTf1 hTf2 using hTex
  refine ⟨(Finset.Icc 1 K).biUnion Tf, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_filter.1 (hTf1 v hxv)).1
  · rw [Finset.sum_biUnion]
    · have hin : ∀ v ∈ Finset.Icc 1 K, ∑ x ∈ Tf v, w x = v * a v := by
        intro v hv
        rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.1 (hTf1 v hx)).2),
          Finset.sum_const, smul_eq_mul, hTf2 v hv, mul_comm]
      rw [Finset.sum_congr rfl hin]
      have : ∀ v ∈ Finset.Icc 1 K, v * a v = v * r v + L * b v := by
        intro v hv
        simp only [hadef]
        rw [mul_add, ← hvd v hv]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, hb2, ← hR, hRj,
        hMp, ← mul_add]
      congr 1; omega
    · intro v _ v' _ hvv'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h1 := (Finset.mem_filter.1 (hTf1 v hx)).2
      have h2 := (Finset.mem_filter.1 (hTf1 v' hx')).2
      exact hvv' (h1.symm.trans h2)
theorem part_aux (K : ℕ) (hK : 1 ≤ K) {ℓ : ℕ} (w : Fin ℓ → ℕ) (hw : ∀ j, 1 ≤ w j ∧ w j ≤ K) :
    ∀ (k : ℕ) (S : Finset (Fin ℓ)), ∑ j ∈ S, w j = k * Mprime K →
      ∃ g : Fin ℓ → ℕ, (∀ j ∈ S, g j < k) ∧
        ∀ l < k, ∑ j ∈ S.filter (fun j => g j = l), w j = Mprime K := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    have : S = ∅ := by
      rw [zero_mul, Finset.sum_eq_zero_iff] at hS
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have := hS x hx; have := (hw x).1; omega
    subst this
    exact ⟨fun _ => 0, by simp, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro S hS
    obtain ⟨T, hTS, hT⟩ := key K hK w hw S (k + 1) (by omega) hS
    have hST : ∑ j ∈ S \ T, w j = k * Mprime K := by
      have := Finset.sum_sdiff hTS (f := w)
      rw [hS, hT] at this
      have h2 : (k + 1) * Mprime K = k * Mprime K + Mprime K := by ring
      omega
    obtain ⟨g', hg'1, hg'2⟩ := ih (S \ T) hST
    refine ⟨fun j => if j ∈ T then k else g' j, ?_, ?_⟩
    · intro j hj
      by_cases hjT : j ∈ T
      · simp [hjT]
      · simp only [hjT, if_false]
        have := hg'1 j (Finset.mem_sdiff.2 ⟨hj, hjT⟩); omega
    · intro l hl
      by_cases hlk : l = k
      · subst hlk
        rw [← hT]
        congr 1
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, hgj⟩
          by_contra hjT
          simp only [hjT, if_false] at hgj
          have := hg'1 j (Finset.mem_sdiff.2 ⟨hj, hjT⟩); omega
        · intro hjT
          exact ⟨hTS hjT, by simp [hjT]⟩
      · have hl' : l < k := by omega
        rw [← hg'2 l hl']
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hj, hgj⟩
          by_cases hjT : j ∈ T
          · simp only [hjT, if_true] at hgj; omega
          · simp only [hjT, if_false] at hgj; exact ⟨⟨hj, hjT⟩, hgj⟩
        · rintro ⟨⟨hj, hjT⟩, hgj⟩
          exact ⟨hj, by simp only [hjT, if_false]; exact hgj⟩
end FourBlockIP.FPT.L5.K5
namespace FourBlockIP.FPT.L5
theorem lcmUpTo_le (K : ℕ) : lcmUpTo K ≤ 16 ^ K := K5.lcm_le K
theorem partition (K : ℕ) (hK : 1 ≤ K) (ℓ : ℕ) (w : Fin ℓ → ℕ) (hw : ∀ j, 1 ≤ w j ∧ w j ≤ K)
    (k : ℕ) (hsum : ∑ j, w j = k * Mprime K) :
    ∃ g : Fin ℓ → Fin k, ∀ l, ∑ j ∈ Finset.univ.filter (fun j => g j = l), w j = Mprime K := by
  classical
  obtain ⟨g, hg1, hg2⟩ := K5.part_aux K hK w hw k Finset.univ hsum
  refine ⟨fun j => ⟨g j, hg1 j (Finset.mem_univ _)⟩, ?_⟩
  intro l
  rw [← hg2 l.val l.isLt]
  congr 1
  ext j
  simp [Fin.ext_iff]
end FourBlockIP.FPT.L5
end
section
open Matrix
open scoped BigOperators
namespace FourBlockIP.FPT.L5.K6
open FourBlockIP.FPT.L5
theorem card_filter_lt (q m : ℕ) (hm : m ≤ q) :
    (Finset.univ.filter (fun j : Fin q => (j : ℕ) < m)).card = m := by
  have : (Finset.univ.filter (fun j : Fin q => (j : ℕ) < m)).map Fin.valEmbedding =
      Finset.range m := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]
theorem sum_split {M : Type*} [AddCommMonoid M] {q : ℕ} (f : Fin q → M) {m1 m2 : ℕ}
    (h : m1 ≤ m2) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < m2), f j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < m1), f j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin q => m1 ≤ (j : ℕ) ∧ (j : ℕ) < m2), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : Fin q => (j : ℕ) < m2)) (fun j : Fin q => (j : ℕ) < m1)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem card_filter_Ico (q m1 m2 : ℕ) (h : m1 ≤ m2) (hq : m2 ≤ q) :
    (Finset.univ.filter (fun j : Fin q => m1 ≤ (j : ℕ) ∧ (j : ℕ) < m2)).card = m2 - m1 := by
  have := sum_split (fun _ : Fin q => (1 : ℕ)) h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [card_filter_lt q m2 hq, card_filter_lt q m1 (le_trans h hq)] at this
  omega
theorem balanced_pieces {r ti : ℕ} {σ : Type} [Fintype σ] (N U : ℕ)
    (Bi : Matrix (Fin r) (Fin ti) ℤ) (Di : Matrix σ (Fin ti) ℤ) (hD : IDPInt Di N)
    (hG : GraverDecomp (Matrix.fromBlocks Bi (1 : Matrix (Fin r) (Fin r) ℤ) Di
      (0 : Matrix σ (Fin r) ℤ)) U)
    (q : ℕ) (hq : 0 < q) (bi : σ → ℤ) (xi : Fin ti → ℤ) (hx : 0 ≤ xi)
    (h1 : Di *ᵥ xi = ((q * N : ℕ) : ℤ) • bi) :
    ∃ y : Fin q → Fin ti → ℤ, (∀ j, 0 ≤ y j ∧ Di *ᵥ y j = (N : ℤ) • bi) ∧ ∑ j, y j = xi ∧
      ∀ j ρ, |(q : ℤ) * (Bi *ᵥ y j) ρ - (Bi *ᵥ xi) ρ| ≤ (q : ℤ) * U := by
  obtain ⟨y, hy, hsum⟩ := hD q hq bi xi hx h1
  set Y : Fin q → Fin ti ⊕ Fin r → ℤ := fun j => Sum.elim (y j) (-(Bi *ᵥ y j)) with hYdef
  have hY : ∀ j, Matrix.fromBlocks Bi (1 : Matrix (Fin r) (Fin r) ℤ) Di
      (0 : Matrix σ (Fin r) ℤ) *ᵥ Y j = Sum.elim (0 : Fin r → ℤ) ((N : ℤ) • bi) := by
    intro j
    rw [fromBlocks_mulVec]
    ext (ρ | s)
    · simp [Y, Sum.elim_comp_inl, Sum.elim_comp_inr]
    · simp [Y, Sum.elim_comp_inl, (hy j).2]
  obtain ⟨Y', hY'1, hY'2, hY'3, hY'4⟩ := balance _ U hG q Y _ hY
  have hrow : ∀ j, (∀ ρ, Y' j (Sum.inr ρ) = -(Bi *ᵥ (fun c => Y' j (Sum.inl c))) ρ) ∧
      Di *ᵥ (fun c => Y' j (Sum.inl c)) = (N : ℤ) • bi := by
    intro j
    have h := hY'1 j
    rw [fromBlocks_mulVec] at h
    constructor
    · intro ρ
      have h2 := congrFun h (Sum.inl ρ)
      simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply, one_mulVec] at h2
      have : (Bi *ᵥ (Y' j ∘ Sum.inl)) = Bi *ᵥ (fun c => Y' j (Sum.inl c)) := rfl
      rw [this] at h2
      simp only [Function.comp_apply] at h2
      linarith
    · ext s
      have h2 := congrFun h (Sum.inr s)
      simp only [Sum.elim_inr, zero_mulVec, add_zero] at h2
      exact h2
  have hBsum : ∀ ρ, ∑ i, (Bi *ᵥ y i) ρ = (Bi *ᵥ xi) ρ := by
    intro ρ
    rw [← Finset.sum_apply, ← mulVec_sum, hsum]
  refine ⟨fun j c => Y' j (Sum.inl c), ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun c => ?_, (hrow j).2⟩
    exact hY'4 (Sum.inl c) 0 (fun i' => (hy i').1 c) j
  · ext c
    have h := congrFun hY'2 (Sum.inl c)
    simp only [Finset.sum_apply] at h
    rw [Finset.sum_apply, h]
    simp only [Y, Sum.elim_inl]
    rw [← Finset.sum_apply, hsum]
  · intro j ρ
    have h := hY'3 j (Sum.inr ρ)
    rw [(hrow j).1 ρ] at h
    simp only [Y, Sum.elim_inr, Pi.neg_apply, Finset.sum_neg_distrib, hBsum] at h
    rw [show (q : ℤ) * (Bi *ᵥ fun c => Y' j (Sum.inl c)) ρ - (Bi *ᵥ xi) ρ =
      -((q : ℤ) * -(Bi *ᵥ fun c => Y' j (Sum.inl c)) ρ - -(Bi *ᵥ xi) ρ) by ring, abs_neg]
    exact h
section
variable {r : ℕ} {σ : Type} [Fintype σ] {n : ℕ} {t : Fin n → ℕ}
  (B : (i : Fin n) → Matrix (Fin r) (Fin (t i)) ℤ) (D : (i : Fin n) → Matrix σ (Fin (t i)) ℤ)
  (N : ℕ) (b0 : Fin r → ℤ) (b : Fin n → σ → ℤ)
def Eqs (q : ℕ) (z : (i : Fin n) → Fin (t i) → ℤ) : Prop :=
  ∑ i, B i *ᵥ z i = ((q * N : ℕ) : ℤ) • b0 ∧ ∀ i, D i *ᵥ z i = ((q * N : ℕ) : ℤ) • b i
omit [Fintype σ] in
theorem Eqs_sub {q q' : ℕ} {z zh : (i : Fin n) → Fin (t i) → ℤ} (hq : q' ≤ q)
    (h : Eqs B D N b0 b q z) (h' : Eqs B D N b0 b q' zh) :
    Eqs B D N b0 b (q - q') (z - zh) := by
  have hc : (((q - q') * N : ℕ) : ℤ) = ((q * N : ℕ) : ℤ) - ((q' * N : ℕ) : ℤ) := by
    rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right N hq)]
  constructor
  · simp only [Pi.sub_apply, mulVec_sub, Finset.sum_sub_distrib, h.1, h'.1, hc, sub_smul]
  · intro i
    simp only [Pi.sub_apply, mulVec_sub, h.2 i, h'.2 i, hc, sub_smul]
theorem claim91 (U : ℕ) (hD : ∀ i, IDPInt (D i) N)
    (hG : ∀ i, GraverDecomp (Matrix.fromBlocks (B i) (1 : Matrix (Fin r) (Fin r) ℤ) (D i)
      (0 : Matrix σ (Fin r) ℤ)) U)
    (q : ℕ) (hq : kbar r U < q) (x : (i : Fin n) → Fin (t i) → ℤ) (hx : ∀ i, 0 ≤ x i)
    (hE : Eqs B D N b0 b q x) :
    ∃ q', 0 < q' ∧ q' < q ∧ ∃ xh : (i : Fin n) → Fin (t i) → ℤ,
      (∀ i, 0 ≤ xh i ∧ xh i ≤ x i) ∧ Eqs B D N b0 b q' xh := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  choose y hy using fun i => balanced_pieces N U (B i) (D i) (hD i) (hG i) q hq0 (b i) (x i)
    (hx i) (hE.2 i)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hBy : ∀ i ρ, ∑ j, (B i *ᵥ y i j) ρ = (B i *ᵥ x i) ρ := by
    intro i ρ
    rw [← Finset.sum_apply, ← mulVec_sum, (hy i).2.1]
  have hBx : ∀ ρ, ∑ i, (B i *ᵥ x i) ρ = ((q * N : ℕ) : ℤ) * b0 ρ := by
    intro ρ
    rw [← Finset.sum_apply, hE.1]; rfl
  set a : Fin n → Fin q → (Fin r → ℝ) := fun i j ρ =>
    ((B i *ᵥ y i j) ρ : ℝ) - ((B i *ᵥ x i) ρ : ℝ) / q with ha
  have hL : ∀ i j, ‖a i j‖ ≤ (U : ℝ) := by
    intro i j
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro ρ
    rw [Real.norm_eq_abs]
    have h := (hy i).2.2 j ρ
    have h' : |(q : ℝ) * ((B i *ᵥ y i j) ρ : ℝ) - ((B i *ᵥ x i) ρ : ℝ)| ≤ (q : ℝ) * U := by
      exact_mod_cast h
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
    have : a i j ρ = ((q : ℝ) * ((B i *ᵥ y i j) ρ : ℝ) - ((B i *ᵥ x i) ρ : ℝ)) / q := by
      simp only [ha]; field_simp
    rw [this, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
    linarith
  have hsum : ∑ i, ∑ j, a i j = 0 := by
    ext ρ
    simp only [Finset.sum_apply, ha, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have := hBy i ρ
    have h2 : ∑ j, ((B i *ᵥ y i j) ρ : ℝ) = ((B i *ᵥ x i) ρ : ℝ) := by exact_mod_cast this
    rw [h2]; field_simp; ring
  obtain ⟨π, hπ⟩ := colorful_steinitz r n q a U (Nat.cast_nonneg _) hL hsum
  set P : ℕ → Fin r → ℤ := fun m => ∑ i, ∑ j ∈ Finset.univ.filter
    (fun j : Fin q => (j : ℕ) < m), B i *ᵥ y i (π i j) with hP
  set Z : ℕ → Fin r → ℤ := fun m => P m - ((m * N : ℕ) : ℤ) • b0 with hZ
  set R : ℕ := (4 * r + 1) * U with hR
  have hZb : ∀ m, m ≤ q → ∀ ρ, |Z m ρ| ≤ (R : ℤ) := by
    intro m hm ρ
    have h1 := le_trans (norm_le_pi_norm (∑ i, ∑ j ∈ Finset.univ.filter
      (fun j : Fin q => (j : ℕ) < m), a i (π i j)) ρ) (hπ m hm)
    have hval : (∑ i, ∑ j ∈ Finset.univ.filter
        (fun j : Fin q => (j : ℕ) < m), a i (π i j)) ρ = ((Z m ρ : ℤ) : ℝ) := by
      simp only [Finset.sum_apply, ha, hZ, hP, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hi : ∀ i, ∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < m),
          (((B i *ᵥ y i (π i j)) ρ : ℝ) - ((B i *ᵥ x i) ρ : ℝ) / q) =
          ((∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < m),
            (B i *ᵥ y i (π i j)) ρ : ℤ) : ℝ) - (m : ℝ) * ((B i *ᵥ x i) ρ : ℝ) / q := by
        intro i
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_lt q m hm, nsmul_eq_mul]
        push_cast; ring
      rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_sub_distrib]
      have hx2 : ∑ i, (m : ℝ) * ((B i *ᵥ x i) ρ : ℝ) / q = (m : ℝ) * N * b0 ρ := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have : ∑ i, ((B i *ᵥ x i) ρ : ℝ) = (q : ℝ) * N * b0 ρ := by
          have := hBx ρ; push_cast at this; exact_mod_cast this
        rw [this]; field_simp
      rw [hx2]
      push_cast; ring
    rw [hval, Real.norm_eq_abs] at h1
    have : ((|Z m ρ| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by
      rw [Int.cast_abs]; simp only [hR]; push_cast; exact h1
    exact_mod_cast this
  set T : Finset (Fin r → ℤ) := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(R : ℤ)) R)
    with hT
  have hTcard : T.card = kbar r U := by
    rw [hT, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc, kbar]
    congr 1
    have : (R : ℤ) + 1 - -(R : ℤ) = ((2 * (4 * r + 1) * U + 1 : ℕ) : ℤ) := by
      simp only [hR]; push_cast; ring
    rw [this, Int.toNat_natCast]
  have hmaps : Set.MapsTo Z (Finset.Icc 1 q : Set ℕ) (T : Set (Fin r → ℤ)) := by
    intro m hm
    simp only [Finset.coe_Icc, Set.mem_Icc] at hm
    simp only [hT, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.mem_coe, Finset.mem_Icc, forall_const]
    intro ρ
    exact abs_le.mp (hZb m hm.2 ρ)
  have hcard : T.card < (Finset.Icc 1 q).card := by
    rw [hTcard, Nat.card_Icc]; omega
  obtain ⟨m1, hm1, m2, hm2, hne, hZeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_Icc] at hm1 hm2
  have main : ∀ a c, 1 ≤ a → a < c → c ≤ q → Z a = Z c →
      ∃ q', 0 < q' ∧ q' < q ∧ ∃ xh : (i : Fin n) → Fin (t i) → ℤ,
        (∀ i, 0 ≤ xh i ∧ xh i ≤ x i) ∧ Eqs B D N b0 b q' xh := by
    intro a c ha1 hac hcq hZac
    refine ⟨c - a, by omega, by omega, fun i => ∑ j ∈ Finset.univ.filter
      (fun j : Fin q => a ≤ (j : ℕ) ∧ (j : ℕ) < c), y i (π i j), ?_, ?_⟩
    · intro i
      constructor
      · exact Finset.sum_nonneg (fun j _ => ((hy i).1 (π i j)).1)
      · have hxi : x i = ∑ j, y i (π i j) := by
          rw [Equiv.sum_comp (π i) (y i)]; exact ((hy i).2.1).symm
        rw [hxi]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => ((hy i).1 (π i j)).1)
    · have hcardF := card_filter_Ico q a c hac.le hcq
      constructor
      · simp only [mulVec_sum]
        have hPc := sum_split (M := Fin r → ℤ) (q := q) (m1 := a) (m2 := c)
        have hsplit : P c = P a + ∑ i, ∑ j ∈ Finset.univ.filter
            (fun j : Fin q => a ≤ (j : ℕ) ∧ (j : ℕ) < c), B i *ᵥ y i (π i j) := by
          simp only [hP]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => hPc (fun j => B i *ᵥ y i (π i j)) hac.le)
        have h1 : ∑ i, ∑ j ∈ Finset.univ.filter
            (fun j : Fin q => a ≤ (j : ℕ) ∧ (j : ℕ) < c), B i *ᵥ y i (π i j) = P c - P a := by
          rw [hsplit]; abel
        rw [h1]
        have h2 : P c = Z c + ((c * N : ℕ) : ℤ) • b0 := by simp only [hZ]; abel
        have h3 : P a = Z a + ((a * N : ℕ) : ℤ) • b0 := by simp only [hZ]; abel
        rw [h2, h3, hZac]
        have : (((c - a) * N : ℕ) : ℤ) = ((c * N : ℕ) : ℤ) - ((a * N : ℕ) : ℤ) := by
          rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right N hac.le)]
        rw [this, sub_smul]; abel
      · intro i
        rw [mulVec_sum]
        rw [Finset.sum_congr rfl (fun j _ => ((hy i).1 (π i j)).2), Finset.sum_const, hcardF]
        ext s
        simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
        push_cast; ring
  rcases lt_or_gt_of_ne hne with h | h
  · exact main m1 m2 hm1.1 h hm2.2 hZeq
  · exact main m2 m1 hm2.1 h hm1.2 hZeq.symm
theorem decomp (U : ℕ) (hD : ∀ i, IDPInt (D i) N)
    (hG : ∀ i, GraverDecomp (Matrix.fromBlocks (B i) (1 : Matrix (Fin r) (Fin r) ℤ) (D i)
      (0 : Matrix σ (Fin r) ℤ)) U) :
    ∀ q, 0 < q → ∀ x : (i : Fin n) → Fin (t i) → ℤ, (∀ i, 0 ≤ x i) → Eqs B D N b0 b q x →
      ∃ (ℓ : ℕ) (w : Fin ℓ → ℕ) (p : Fin ℓ → (i : Fin n) → Fin (t i) → ℤ),
        (∀ j, 1 ≤ w j ∧ w j ≤ kbar r U ∧ (∀ i, 0 ≤ p j i) ∧ Eqs B D N b0 b (w j) (p j)) ∧
        ∑ j, w j = q ∧ ∑ j, p j = x := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq x hx hE
    by_cases hqK : q ≤ kbar r U
    · refine ⟨1, fun _ => q, fun _ => x, fun _ => ⟨hq, hqK, hx, hE⟩, ?_, ?_⟩ <;>
        simp
    · obtain ⟨q', hq'0, hq'q, xh, hxh, hEh⟩ :=
        claim91 B D N b0 b U hD hG q (by omega) x hx hE
      have hx2 : ∀ i, 0 ≤ (x - xh) i := fun i => by
        rw [Pi.sub_apply]; exact sub_nonneg.mpr (hxh i).2
      have hE2 := Eqs_sub B D N b0 b hq'q.le hE hEh
      obtain ⟨ℓ1, w1, p1, h1, hw1, hp1⟩ := ih q' hq'q hq'0 xh (fun i => (hxh i).1) hEh
      obtain ⟨ℓ2, w2, p2, h2, hw2, hp2⟩ := ih (q - q') (by omega) (by omega) (x - xh) hx2 hE2
      refine ⟨ℓ1 + ℓ2, Fin.append w1 w2, Fin.append p1 p2, ?_, ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [Fin.append_left]; exact h1 j
        · simp only [Fin.append_right]; exact h2 j
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [hw1, hw2]; omega
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [hp1, hp2]; abel
end
theorem lemma9 (r : ℕ) (σ : Type) [Fintype σ] (N U : ℕ) (hN : 0 < N)
    (n : ℕ) (t : Fin n → ℕ) (B : (i : Fin n) → Matrix (Fin r) (Fin (t i)) ℤ)
    (D : (i : Fin n) → Matrix σ (Fin (t i)) ℤ)
    (hD : ∀ i, IDPInt (D i) N)
    (hG : ∀ i, GraverDecomp (Matrix.fromBlocks (B i) (1 : Matrix (Fin r) (Fin r) ℤ) (D i)
      (0 : Matrix σ (Fin r) ℤ)) U)
    (k : ℕ) (hk : 0 < k) (b0 : Fin r → ℤ) (b : Fin n → σ → ℤ) (x : (i : Fin n) → Fin (t i) → ℤ)
    (hx : ∀ i, 0 ≤ x i)
    (h0 : ∑ i, B i *ᵥ x i = ((k * (Mprime (kbar r U) * N) : ℕ) : ℤ) • b0)
    (h1 : ∀ i, D i *ᵥ x i = ((k * (Mprime (kbar r U) * N) : ℕ) : ℤ) • b i) :
    ∃ xs : Fin k → (i : Fin n) → Fin (t i) → ℤ,
      (∀ l i, 0 ≤ xs l i) ∧
      (∀ l, ∑ i, B i *ᵥ xs l i = ((Mprime (kbar r U) * N : ℕ) : ℤ) • b0) ∧
      (∀ l i, D i *ᵥ xs l i = ((Mprime (kbar r U) * N : ℕ) : ℤ) • b i) ∧
      ∀ i, ∑ l, xs l i = x i := by
  set K := kbar r U with hKdef
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlcm : lcmUpTo K ≠ 0 := by
    unfold lcmUpTo
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨a, ha, h0⟩
    simp only [Finset.mem_Icc] at ha
    simp only [id] at h0
    omega
  have hMp : 0 < Mprime K := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hlcm)
  have hq : 0 < k * Mprime K := Nat.mul_pos hk hMp
  have hE : Eqs B D N b0 b (k * Mprime K) x := by
    constructor
    · rw [h0, mul_assoc]
    · intro i; rw [h1 i, mul_assoc]
  obtain ⟨ℓ, w, p, hp, hw, hpx⟩ := decomp B D N b0 b U hD hG (k * Mprime K) hq x hx hE
  obtain ⟨g, hg⟩ := partition K hK ℓ w (fun j => ⟨(hp j).1, (hp j).2.1⟩) k hw
  refine ⟨fun l => ∑ j ∈ Finset.univ.filter (fun j => g j = l), p j, ?_, ?_, ?_, ?_⟩
  · intro l i
    dsimp only
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg (fun j _ => (hp j).2.2.1 i)
  · intro l
    simp only [Finset.sum_apply, mulVec_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j _ => ((hp j).2.2.2).1), ← Finset.sum_smul]
    congr 1
    rw [← hg l]; push_cast; rw [Finset.sum_mul]
  · intro l i
    simp only [Finset.sum_apply, mulVec_sum]
    rw [Finset.sum_congr rfl (fun j _ => ((hp j).2.2.2).2 i), ← Finset.sum_smul]
    congr 1
    rw [← hg l]; push_cast; rw [Finset.sum_mul]
  · intro i
    dsimp only
    rw [← Finset.sum_apply, Finset.sum_fiberwise Finset.univ g p, hpx]
end FourBlockIP.FPT.L5.K6
end
namespace FourBlockIP.FPT.L5
export K6 (lemma9)
end FourBlockIP.FPT.L5
section
open Matrix
open scoped Pointwise
namespace FourBlockIP.FPT.L5.K7
open FourBlockIP.FPT FourBlockIP.FPT.L5
theorem lcmUpTo_pos (K : ℕ) : 0 < lcmUpTo K := by
  unfold lcmUpTo
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp
theorem kbar_pos (r U : ℕ) : 0 < kbar r U := by
  unfold kbar; positivity
theorem Mprime_pos (K : ℕ) (hK : 0 < K) : 0 < Mprime K := by
  unfold Mprime; exact Nat.mul_pos hK (lcmUpTo_pos K)
theorem Mprime_le (K : ℕ) : Mprime K ≤ 2 ^ (5 * K) := by
  unfold Mprime
  have h1 : K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
  have h2 := lcmUpTo_le K
  calc K * lcmUpTo K ≤ 2 ^ K * 16 ^ K := Nat.mul_le_mul h1 h2
    _ = 2 ^ (5 * K) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]; ring_nf
def Uglob (r s Δ : ℕ) : ℕ := (2 * (r + s) * Δ + 1) ^ (r + s)
def Mglob (r s Δ : ℕ) : ℕ := Mprime (kbar r (Uglob r s Δ)) * (Mprime (kbar s Δ) * 1)
theorem Mglob_pos (r s Δ : ℕ) : 0 < Mglob r s Δ := by
  unfold Mglob
  exact Nat.mul_pos (Mprime_pos _ (kbar_pos _ _)) (Nat.mul_pos (Mprime_pos _ (kbar_pos _ _)) one_pos)
theorem local_idp (s Δ : ℕ) (hΔ : 1 ≤ Δ) (t : ℕ) (D : Matrix (Fin s) (Fin t) ℤ)
    (hD : ∀ i j, |D i j| ≤ (Δ : ℤ)) : IDPInt D (Mprime (kbar s Δ) * 1) := by
  intro k hk b x hx hDx
  let B' : (j : Fin t) → Matrix (Fin s) (Fin 1) ℤ := fun j q _ => D q j
  let D' : (j : Fin t) → Matrix (Fin 0) (Fin 1) ℤ := fun _ => 0
  have hD' : ∀ j, IDPInt (D' j) 1 := by
    intro j k' hk' b' x' hx' _
    refine ⟨fun i => if (i : ℕ) = 0 then x' else 0, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · show 0 ≤ (if (i : ℕ) = 0 then x' else 0)
        split_ifs
        · exact hx'
        · exact le_refl _
      · funext q; exact q.elim0
    · rw [Finset.sum_eq_single ⟨0, hk'⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro h; apply hi; ext; simpa using h
      · simp
  have hG' : ∀ j, GraverDecomp (Matrix.fromBlocks (B' j) (1 : Matrix (Fin s) (Fin s) ℤ) (D' j)
      (0 : Matrix (Fin 0) (Fin s) ℤ)) Δ := by
    intro j
    have := graver_decomp_col (B' j) Δ (fun i _ => hD i j)
    rwa [max_eq_left hΔ] at this
  have h0 : ∑ j, B' j *ᵥ (fun _ => x j) = ((k * (Mprime (kbar s Δ) * 1) : ℕ) : ℤ) • b := by
    rw [← hDx]; funext q
    simp [B', mulVec, dotProduct, Finset.sum_apply]
  obtain ⟨xs, h1, h2, -, h4⟩ := lemma9 s (Fin 0) 1 Δ one_pos t (fun _ => 1) B' D' hD' hG' k hk b
    (fun _ => 0) (fun j _ => x j) (fun j _ => hx j) h0 (fun j => by funext q; exact q.elim0)
  · refine ⟨fun l j => xs l j 0, fun l => ⟨fun j => h1 l j 0, ?_⟩, ?_⟩
    · rw [← h2 l]; funext q
      simp [B', mulVec, dotProduct, Finset.sum_apply]
    · funext j
      have := congrFun (h4 j) 0
      simpa [Finset.sum_apply] using this
theorem fromBlocks_bound {r s t : ℕ} (Δ : ℕ) (hΔ : 1 ≤ Δ) (B : Matrix (Fin r) (Fin t) ℤ)
    (D : Matrix (Fin s) (Fin t) ℤ) (hB : ∀ q j, |B q j| ≤ (Δ : ℤ)) (hD : ∀ q j, |D q j| ≤ (Δ : ℤ)) :
    ∀ i j, |Matrix.fromBlocks B (1 : Matrix (Fin r) (Fin r) ℤ) D (0 : Matrix (Fin s) (Fin r) ℤ) i j|
      ≤ (Δ : ℤ) := by
  have h1 : (1 : ℤ) ≤ Δ := by exact_mod_cast hΔ
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hB i j
  · simp only [fromBlocks_apply₁₂, one_apply]
    split_ifs <;> simp; omega
  · simpa using hD i j
  · simp only [fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero]; omega
theorem global_idp (r s Δ : ℕ) (hΔ : 1 ≤ Δ) (n : ℕ) (t : Fin n → ℕ)
    (B : (i : Fin n) → Matrix (Fin r) (Fin (t i)) ℤ) (D : (i : Fin n) → Matrix (Fin s) (Fin (t i)) ℤ)
    (hB : ∀ i q j, |B i q j| ≤ (Δ : ℤ)) (hD : ∀ i q j, |D i q j| ≤ (Δ : ℤ))
    (k : ℕ) (hk : 0 < k) (b0 : Fin r → ℤ) (b : Fin n → Fin s → ℤ) (x : (i : Fin n) → Fin (t i) → ℤ)
    (hx : ∀ i, 0 ≤ x i)
    (h0 : ∑ i, B i *ᵥ x i = ((k * Mglob r s Δ : ℕ) : ℤ) • b0)
    (h1 : ∀ i, D i *ᵥ x i = ((k * Mglob r s Δ : ℕ) : ℤ) • b i) :
    ∃ xs : Fin k → (i : Fin n) → Fin (t i) → ℤ,
      (∀ l i, 0 ≤ xs l i) ∧
      (∀ l, ∑ i, B i *ᵥ xs l i = ((Mglob r s Δ : ℕ) : ℤ) • b0) ∧
      (∀ l i, D i *ᵥ xs l i = ((Mglob r s Δ : ℕ) : ℤ) • b i) ∧
      ∀ i, ∑ l, xs l i = x i := by
  have hG : ∀ i, GraverDecomp (Matrix.fromBlocks (B i) (1 : Matrix (Fin r) (Fin r) ℤ) (D i)
      (0 : Matrix (Fin s) (Fin r) ℤ)) (Uglob r s Δ) := by
    intro i
    have := graver_decomp _ Δ (fromBlocks_bound Δ hΔ (B i) (D i) (hB i) (hD i))
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  exact lemma9 r (Fin s) (Mprime (kbar s Δ) * 1) (Uglob r s Δ)
    (Nat.mul_pos (Mprime_pos _ (kbar_pos _ _)) one_pos) n t B D
    (fun i => local_idp s Δ hΔ (t i) (D i) (hD i)) hG k hk b0 b x hx h0 h1
theorem hasIDP_of_IDPInt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ) (hM : 0 < M)
    (h : IDPInt A M) (b : Fin m → ℤ) :
    HasIDP ((M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}) := by
  intro k x hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨y, -, hy⟩ := Set.mem_smul_set.1 hx
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    funext j
    have := congrFun hy j
    simp [castVec] at this
    exact_mod_cast this.symm
  · obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.1 hx
    obtain ⟨z, ⟨hz0, hzA⟩, hzy⟩ := Set.mem_smul_set.1 hy
    have hxz : ∀ j, (x j : ℝ) = (k : ℝ) * ((M : ℝ) * z j) := by
      intro j
      have := congrFun hyx j
      rw [← hzy] at this
      simp [castVec] at this
      linarith
    have hx0 : 0 ≤ x := by
      intro j
      have h1 := hxz j
      have : (0 : ℝ) ≤ (x j : ℝ) := by rw [h1]; have := hz0 j; positivity
      exact_mod_cast this
    have hAx : A *ᵥ x = ((k * M : ℕ) : ℤ) • b := by
      funext i
      have hb := congrFun hzA i
      simp only [castVec] at hb
      have : (((A *ᵥ x) i : ℤ) : ℝ) = ((((k * M : ℕ) : ℤ) • b) i : ℝ) := by
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        push_cast
        simp_rw [hxz]
        rw [← hb, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      exact_mod_cast this
    obtain ⟨xs, hxs, hsum⟩ := h k hk b x hx0 hAx
    refine ⟨xs, fun l => ?_, hsum.symm⟩
    obtain ⟨hl0, hlA⟩ := hxs l
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    refine Set.mem_smul_set.2 ⟨(M : ℝ)⁻¹ • castVec (xs l), ⟨fun j => ?_, ?_⟩, ?_⟩
    · simp only [castVec, Pi.smul_apply, smul_eq_mul]
      have : (0 : ℝ) ≤ (xs l j : ℝ) := by exact_mod_cast hl0 j
      positivity
    · funext i
      have := congrFun hlA i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      have hr : (∑ j, (A i j : ℝ) * (xs l j : ℝ)) = (M : ℝ) * (b i : ℝ) := by
        exact_mod_cast this
      simp only [castVec, Pi.smul_apply, smul_eq_mul]
      calc ∑ j, (A i j : ℝ) * ((M : ℝ)⁻¹ * (xs l j : ℝ))
          = (M : ℝ)⁻¹ * ∑ j, (A i j : ℝ) * (xs l j : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = (b i : ℝ) := by rw [hr]; field_simp
    · rw [smul_smul, mul_inv_cancel₀ hMr, one_smul]
theorem nfold_rows {m n r s k : ℕ} {width : Fin k → ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : (i : Fin k) → Matrix (Fin r) (Fin (width i)) ℤ)
    (D : (i : Fin k) → Matrix (Fin s) (Fin (width i)) ℤ)
    (er : (Fin r ⊕ (Fin k × Fin s)) ≃ Fin m) (ec : (Σ i : Fin k, Fin (width i)) ≃ Fin n)
    (hval : ∀ row col, A (er row) (ec col) =
        match row with
        | .inl q => B col.1 q col.2
        | .inr (i,q) => if h : col.1 = i then D i q (h ▸ col.2) else 0)
    (y : Fin n → ℤ) :
    (∀ q, (A *ᵥ y) (er (.inl q)) = ∑ i, (B i *ᵥ fun j => y (ec ⟨i, j⟩)) q) ∧
    (∀ i q, (A *ᵥ y) (er (.inr (i, q))) = (D i *ᵥ fun j => y (ec ⟨i, j⟩)) q) := by
  constructor
  · intro q
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp ec]
    simp_rw [hval]
    rw [Fintype.sum_sigma]
  · intro i q
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp ec]
    simp_rw [hval]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro j _
      rw [dif_neg hi', zero_mul]
    · simp
theorem nfold_IDPInt (r s Δ : ℕ) (hΔ : 1 ≤ Δ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ nfold r s Δ) : IDPInt A (Mglob r s Δ) := by
  obtain ⟨k', width, B, D, hB, hD, er, ec, -, -, -, hval⟩ := hA
  have hrows := nfold_rows A B D er ec hval
  intro k hk b x hx hAx
  let xb : (i : Fin k') → Fin (width i) → ℤ := fun i j => x (ec ⟨i, j⟩)
  obtain ⟨xs, h1, h2, h3, h4⟩ := global_idp r s Δ hΔ k' width B D hB hD k hk
    (fun q => b (er (.inl q))) (fun i q => b (er (.inr (i, q)))) xb (fun i j => hx _)
    (by
      funext q
      rw [Finset.sum_apply, ← (hrows x).1 q, hAx]
      rfl)
    (by
      intro i; funext q
      rw [← (hrows x).2 i q, hAx]
      rfl)
  let y : Fin k → Fin n → ℤ := fun l col => xs l (ec.symm col).1 (ec.symm col).2
  have hy : ∀ l i j, y l (ec ⟨i, j⟩) = xs l i j := by
    intro l i j
    show xs l (ec.symm (ec ⟨i, j⟩)).1 (ec.symm (ec ⟨i, j⟩)).2 = _
    rw [Equiv.symm_apply_apply]
  refine ⟨y, fun l => ⟨fun col => h1 l _ _, ?_⟩, ?_⟩
  · funext ρ
    rw [← er.apply_symm_apply ρ]
    rcases er.symm ρ with q | ⟨i, q⟩
    · rw [(hrows (y l)).1 q]
      simp_rw [hy]
      rw [← Finset.sum_apply, h2 l]; rfl
    · rw [(hrows (y l)).2 i q]
      simp_rw [hy]
      rw [h3 l i]; rfl
  · funext col
    rw [Finset.sum_apply]
    have := congrFun (h4 (ec.symm col).1) (ec.symm col).2
    rw [Finset.sum_apply] at this
    simp only [y]
    rw [this]
    simp [xb]
theorem zero_IDPInt (r s : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ nfold r s 0) : IDPInt A 1 := by
  obtain ⟨k', width, B, D, hB, hD, er, ec, -, -, -, hval⟩ := hA
  have hA0 : A = 0 := by
    funext ρ col
    have h := hval (er.symm ρ) (ec.symm col)
    simp only [Equiv.apply_symm_apply] at h
    change A ρ col = _ at h
    rw [h]
    generalize er.symm ρ = row
    rcases row with q | ⟨i, q⟩
    · have := hB (ec.symm col).1 q (ec.symm col).2
      simp only [Matrix.zero_apply]
      simpa using this
    · simp only [Matrix.zero_apply]
      split_ifs with h
      · have := hD i q (h ▸ (ec.symm col).2)
        simpa using this
      · rfl
  subst hA0
  intro k hk b x hx hAx
  have hb : b = 0 := by
    rw [zero_mulVec] at hAx
    have hk' : ((k * 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : k * 1 ≠ 0)
    exact (smul_eq_zero.1 hAx.symm).resolve_left hk'
  subst hb
  refine ⟨fun i => if (i : ℕ) = 0 then x else 0, fun i => ⟨?_, by simp⟩, ?_⟩
  · show 0 ≤ (if (i : ℕ) = 0 then x else 0)
    split_ifs
    · exact hx
    · exact le_refl _
  · rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro h; apply hi; ext; simpa using h
    · simp
theorem Mglob_le (r s Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Mglob r s Δ ≤ 2 ^ ((1000 * (max r 1 + s) * Δ) ^ (max r 1 * (max r 1 + s))) := by
  set r' := max r 1 with hr'
  have hr1 : 1 ≤ r' := le_max_right _ _
  have hrr : r ≤ r' := le_max_left _ _
  set X := (r' + s) * Δ with hX
  set e := r' * (r' + s) with he
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hsX : s * Δ + Δ ≤ X := by
    rw [hX]; nlinarith
  have hrsX : (r + s) * Δ ≤ X := Nat.mul_le_mul_right _ (by omega)
  set U := Uglob r s Δ with hU
  have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.2 (by rw [hU]; unfold Uglob; positivity)
  have hUle : U ≤ (3 * X) ^ (r' + s) := by
    rw [hU]; unfold Uglob
    calc (2 * (r + s) * Δ + 1) ^ (r + s) ≤ (3 * X) ^ (r + s) := by
          apply Nat.pow_le_pow_left; nlinarith
      _ ≤ (3 * X) ^ (r' + s) := Nat.pow_le_pow_right (by omega) (by omega)
  have hK1 : kbar r U ≤ (66 * X) ^ e := by
    unfold kbar
    have hb1 : 2 * (4 * r + 1) * U + 1 ≤ 11 * r' * U := by nlinarith
    have h11 : 11 * r' ≤ 22 ^ r' := by
      have h2 : r' < 2 ^ r' := Nat.lt_two_pow_self
      have h11' : 11 ≤ 11 ^ r' := Nat.le_self_pow (by omega) 11
      calc 11 * r' ≤ 11 ^ r' * 2 ^ r' := Nat.mul_le_mul h11' h2.le
        _ = 22 ^ r' := by rw [← mul_pow]; norm_num
    calc (2 * (4 * r + 1) * U + 1) ^ r ≤ (11 * r' * U) ^ r := Nat.pow_le_pow_left hb1 _
      _ ≤ (11 * r' * U) ^ r' := Nat.pow_le_pow_right (by positivity) hrr
      _ = (11 * r') ^ r' * U ^ r' := by rw [mul_pow]
      _ ≤ (22 ^ r') ^ r' * ((3 * X) ^ (r' + s)) ^ r' :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h11 _) (Nat.pow_le_pow_left hUle _)
      _ = 22 ^ (r' * r') * (3 * X) ^ e := by rw [← pow_mul, ← pow_mul, he, mul_comm (r' + s) r']
      _ ≤ 22 ^ e * (3 * X) ^ e :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by rw [he]; nlinarith)) le_rfl
      _ = (66 * X) ^ e := by rw [← mul_pow]; ring_nf
  have hK2 : kbar s Δ ≤ (66 * X) ^ e := by
    unfold kbar
    calc (2 * (4 * s + 1) * Δ + 1) ^ s ≤ (66 * X) ^ s := by
          apply Nat.pow_le_pow_left; nlinarith
      _ ≤ (66 * X) ^ e := Nat.pow_le_pow_right (by omega) (by rw [he]; nlinarith)
  have hM : Mglob r s Δ ≤ 2 ^ (5 * kbar r U + 5 * kbar s Δ) := by
    unfold Mglob
    rw [pow_add, mul_one]
    exact Nat.mul_le_mul (Mprime_le _) (Mprime_le _)
  have h10 : 10 ≤ 10 ^ e := Nat.le_self_pow (by omega) 10
  calc Mglob r s Δ ≤ 2 ^ (5 * kbar r U + 5 * kbar s Δ) := hM
    _ ≤ 2 ^ ((1000 * (r' + s) * Δ) ^ e) := by
      apply Nat.pow_le_pow_right (by norm_num)
      calc 5 * kbar r U + 5 * kbar s Δ ≤ 10 * (66 * X) ^ e := by omega
        _ ≤ 10 ^ e * (66 * X) ^ e := Nat.mul_le_mul h10 le_rfl
        _ = (660 * X) ^ e := by rw [← mul_pow]; ring_nf
        _ ≤ (1000 * (r' + s) * Δ) ^ e := by
          apply Nat.pow_le_pow_left; rw [hX]; nlinarith
end FourBlockIP.FPT.L5.K7
namespace FourBlockIP.FPT.L5
open FourBlockIP.FPT FourBlockIP.FPT.L5.K7
theorem lemma5_main : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ,
    0 < M ∧ M ≤ 2 ^ ((c * (max r 1 + s) * delta) ^ (max r 1 * (max r 1 + s))) ∧
      IDPAfterDilation (nfold r s delta) M := by
  refine ⟨1000, fun r s Δ => ?_⟩
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · refine ⟨1, one_pos, Nat.one_le_two_pow, ?_⟩
    intro m n A hA b
    exact hasIDP_of_IDPInt A 1 one_pos (zero_IDPInt r s A hA) b
  · refine ⟨Mglob r s Δ, Mglob_pos r s Δ, Mglob_le r s Δ hΔ, ?_⟩
    intro m n A hA b
    exact hasIDP_of_IDPInt A _ (Mglob_pos r s Δ) (nfold_IDPInt r s Δ hΔ A hA) b
end FourBlockIP.FPT.L5
end
section
namespace IDPDilation.L8Aux
open FourBlockIP.FPT FourBlockIP.FPT.L5 FourBlockIP.FPT.L5.K7
theorem lemma_8 (m Δ : ℕ) :
    0 < (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id ∧
    (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id ≤
      2 ^ (5 * (2 * (4 * m + 1) * max Δ 1 + 1) ^ m) ∧
    IDPAfterDilation {S : SizedMatrix | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)}
      ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id) := by
  have hM : (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id = Mprime (kbar m (max Δ 1)) * 1 := by
    simp [Mprime, kbar, lcmUpTo]
  rw [hM]
  refine ⟨by rw [mul_one]; exact Mprime_pos _ (kbar_pos _ _), by rw [mul_one]; exact Mprime_le _, ?_⟩
  intro m' n A hA b
  obtain ⟨hm, hAb⟩ := hA
  simp only at hm hAb
  subst hm
  apply hasIDP_of_IDPInt A _ (by rw [mul_one]; exact Mprime_pos _ (kbar_pos _ _))
  exact local_idp m' (max Δ 1) (le_max_right _ _) n A
    (fun i j => le_trans (hAb i j) (by exact_mod_cast le_max_left Δ 1))
end IDPDilation.L8Aux
end
open FourBlockIP.FPT in
theorem solution (m Δ : ℕ) :
    0 < (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id ∧
    (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id ≤
      2 ^ (5 * (2 * (4 * m + 1) * max Δ 1 + 1) ^ m) ∧
    IDPAfterDilation {S : SizedMatrix | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)}
      ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id) :=
  IDPDilation.L8Aux.lemma_8 m Δ

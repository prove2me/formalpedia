-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.KKTRound.rounding_interior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:00.662303+00:00
-- url     : https://prove2.me/submissions/d47f6269-4d73-4883-940c-bd3d7f09761b

import Mathlib
import Definitions.hex_1f.hex_52.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound

theorem ent_elim (R : Mat) (k W ip j t c : ℕ) (ht : t < k) (hc : c < W) :
    ent (elim R k W ip j) t c =
      if t = ip then ent R ip c / ent R ip j else ent R t c - ent R t j * (ent R ip c / ent R ip j) := by
  unfold elim ent
  simp [List.getD_eq_getElem?_getD, ht, hc]

theorem findP_lt (R : Mat) (pv : List ℕ) (k j : ℕ) (h : findP R pv k j < k) :
    findP R pv k j ∉ pv ∧ ent R (findP R pv k j) j ≠ 0 := by
  unfold findP at *
  have hl : (List.range k).findIdx (fun i => decide (i ∉ pv ∧ ent R i j ≠ 0)) < (List.range k).length := by
    rw [List.length_range]; exact h
  have := List.findIdx_getElem (w := hl)
  simp only [List.getElem_range, decide_eq_true_eq] at this
  exact this

theorem findP_ge (R : Mat) (pv : List ℕ) (k j : ℕ) (h : ¬ findP R pv k j < k) :
    ∀ i < k, i ∉ pv → ent R i j = 0 := by
  intro i hi hp
  by_contra hne
  unfold findP at h
  have hlt : i < (List.range k).findIdx (fun i => decide (i ∉ pv ∧ ent R i j ≠ 0)) := by omega
  have := List.not_of_lt_findIdx hlt
  simp [hp, hne] at this

def Inv (k W : ℕ) (M : ℕ → ℕ → ℚ) (j0 : ℕ) (s : St) : Prop :=
  s.2.1.Nodup ∧ s.2.1.length = s.2.2.length ∧ (∀ i ∈ s.2.1, i < k) ∧ (∀ c ∈ s.2.2, c < j0) ∧
  (∃ G : ℕ → ℕ → ℚ,
    (∀ i < k, ∀ c < W, ent s.1 i c = ∑ t ∈ Finset.range k, G i t * M t c) ∧
    (∀ i < k, i ∉ s.2.1 → G i i = 1 ∧ ∀ t < k, t ≠ i → t ∉ s.2.1 → G i t = 0) ∧
    (∀ i ∈ s.2.1, ∀ t < k, t ∉ s.2.1 → G i t = 0)) ∧
  (∀ a < s.2.1.length, ∀ i < k, ent s.1 i (s.2.2.getD a 0) = if i = s.2.1.getD a 0 then 1 else 0) ∧
  (∀ c < j0, c ∉ s.2.2 → ∀ i < k, i ∉ s.2.1 → ent s.1 i c = 0) ∧ s.2.2.Nodup

theorem inv_init (k W : ℕ) (R0 : Mat) : Inv k W (ent R0) 0 (R0, [], []) := by
  refine ⟨List.nodup_nil, rfl, by simp, by simp, ⟨fun i t => if i = t then 1 else 0, ?_, ?_, by simp⟩, by simp, by simp, List.nodup_nil⟩
  · intro i hi c _
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · intro i _ _
    refine ⟨by simp, fun t _ ht _ => by simp [Ne.symm ht]⟩

theorem getD_mem_of_lt (l : List ℕ) (a : ℕ) (h : a < l.length) : l.getD a 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem inv_step (k W : ℕ) (M : ℕ → ℕ → ℚ) (j : ℕ) (s : St) (hj : j < W) (h : Inv k W M j s) :
    Inv k W M (j+1) (gstep k W s j) := by
  obtain ⟨hnd, hlen, hpk, hpc, ⟨G, hG, hGn, hGp⟩, hU, hZ, hpcn⟩ := h
  unfold gstep
  split_ifs with hf
  · obtain ⟨hipv, hane⟩ := findP_lt s.1 s.2.1 k j hf
    set ip := findP s.1 s.2.1 k j with hip
    set aa := ent s.1 ip j with haa
    have hipU : ∀ a < s.2.1.length, ent s.1 ip (s.2.2.getD a 0) = 0 := by
      intro a ha
      rw [hU a ha ip hf, if_neg]
      intro he; exact hipv (he ▸ getD_mem_of_lt _ _ ha)
    have hpcj : ∀ a < s.2.1.length, s.2.2.getD a 0 < j := by
      intro a ha; apply hpc; exact getD_mem_of_lt _ _ (hlen ▸ ha)
    refine ⟨?_, ?_, ?_, ?_, ⟨fun i t => if i = ip then G ip t / aa else G i t - ent s.1 i j * (G ip t / aa), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, by simp; intro x hx hxe; exact hipv (hxe ▸ hx)⟩
    · simp [hlen]
    · intro i hi; rcases List.mem_append.mp hi with h1 | h1
      · exact hpk i h1
      · simp at h1; rw [h1]; exact hf
    · intro c hc; rcases List.mem_append.mp hc with h1 | h1
      · exact Nat.lt_succ_of_lt (hpc c h1)
      · simp at h1; omega
    · intro i hi c hc
      rw [ent_elim _ _ _ _ _ _ _ hi hc]
      by_cases hii : i = ip
      · rw [if_pos hii, hG ip hf c hc, Finset.sum_div]
        apply Finset.sum_congr rfl; intro t _; simp only [hii, ↓reduceIte]; ring
      · rw [if_neg hii, hG i hi c hc, hG ip hf c hc, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _; simp only [hii, ↓reduceIte]; ring
    · intro i hi hin
      have hi1 : i ∉ s.2.1 := fun hh => hin (List.mem_append_left _ hh)
      have hi2 : i ≠ ip := fun hh => hin (List.mem_append_right _ (by simp [hh]))
      obtain ⟨g1, g2⟩ := hGn i hi hi1
      obtain ⟨-, g4⟩ := hGn ip hf hipv
      refine ⟨?_, ?_⟩
      · beta_reduce; rw [if_neg hi2, g1, g4 i hi hi2 hi1]; simp
      · intro t ht hti htn
        have ht1 : t ∉ s.2.1 := fun hh => htn (List.mem_append_left _ hh)
        have ht2 : t ≠ ip := fun hh => htn (List.mem_append_right _ (by simp [hh]))
        beta_reduce; rw [if_neg hi2, g2 t ht hti ht1, g4 t ht ht2 ht1]; simp
    · intro i hi t ht htn
      have ht1 : t ∉ s.2.1 := fun hh => htn (List.mem_append_left _ hh)
      have ht2 : t ≠ ip := fun hh => htn (List.mem_append_right _ (by simp [hh]))
      obtain ⟨-, g4⟩ := hGn ip hf hipv
      by_cases hii : i = ip
      · beta_reduce; rw [if_pos hii, g4 t ht ht2 ht1]; simp
      · have hi1 : i ∈ s.2.1 := by
          rcases List.mem_append.mp hi with h1 | h1
          · exact h1
          · simp at h1; exact absurd h1 hii
        beta_reduce; rw [if_neg hii, hGp i hi1 t ht ht1, g4 t ht ht2 ht1]; simp
    · intro a ha i hi
      simp only [List.length_append, List.length_singleton] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
      · have e1 : (s.2.2 ++ [j]).getD a 0 = s.2.2.getD a 0 := by
          rw [List.getD_append _ _ _ _ (hlen ▸ ha)]
        have e2 : (s.2.1 ++ [ip]).getD a 0 = s.2.1.getD a 0 := by
          rw [List.getD_append _ _ _ _ ha]
        rw [e1, e2, ent_elim _ _ _ _ _ _ _ hi (lt_trans (hpcj a ha) hj), hipU a ha, zero_div, mul_zero, sub_zero]
        by_cases hii : i = ip
        · rw [if_pos hii, if_neg]; intro he; exact hipv (hii ▸ he ▸ getD_mem_of_lt _ _ ha)
        · rw [if_neg hii, hU a ha i hi]
      · subst ha
        have e1 : (s.2.2 ++ [j]).getD s.2.1.length 0 = j := by
          rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hlen]
        have e2 : (s.2.1 ++ [ip]).getD s.2.1.length 0 = ip := by
          rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
        rw [e1, e2, ent_elim _ _ _ _ _ _ _ hi hj]
        by_cases hii : i = ip
        · rw [if_pos hii, if_pos hii, div_self hane]
        · rw [if_neg hii, if_neg hii, div_self hane]; ring
    · intro c hc hcn i hi hin
      have hc1 : c ∉ s.2.2 := fun hh => hcn (List.mem_append_left _ hh)
      have hc2 : c ≠ j := fun hh => hcn (List.mem_append_right _ (by simp [hh]))
      have hi1 : i ∉ s.2.1 := fun hh => hin (List.mem_append_left _ hh)
      have hi2 : i ≠ ip := fun hh => hin (List.mem_append_right _ (by simp [hh]))
      have hcj : c < j := by omega
      rw [ent_elim _ _ _ _ _ _ _ hi (by omega), if_neg hi2, hZ c hcj hc1 i hi hi1, hZ c hcj hc1 ip hf hipv]
      simp
    · exact List.nodup_append.mpr ⟨hpcn, List.nodup_singleton _, by simp; intro x hx hxe; have := hpc x hx; omega⟩
  · refine ⟨hnd, hlen, hpk, fun c hc => Nat.lt_succ_of_lt (hpc c hc), ⟨G, hG, hGn, hGp⟩, hU, ?_, hpcn⟩
    intro c hc hcn i hi hin
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
    · exact hZ c hc hcn i hi hin
    · subst hc; exact findP_ge s.1 s.2.1 k c hf i hi hin

theorem inv_gauss (k W : ℕ) (R0 : Mat) (n : ℕ) (hn : n ≤ W) (i : ℕ) (hi : i ≤ n) :
    Inv k W (ent R0) i (((List.range n).take i).foldl (gstep k W) (R0, [], [])) := by
  induction i with
  | zero => simp; exact inv_init k W R0
  | succ i ih =>
    have e : (List.range n).take (i+1) = (List.range n).take i ++ [i] := by
      rw [List.take_succ, List.getElem?_range (by omega)]; rfl
    rw [e, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step k W _ i _ (by omega) (ih (by omega))

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

theorem sum_range_pv (k : ℕ) (pv : List ℕ) (hnd : pv.Nodup) (hpk : ∀ i ∈ pv, i < k) (f : ℕ → ℚ)
    (hf : ∀ t < k, t ∉ pv → f t = 0) :
    ∑ t ∈ range k, f t = ∑ a : Fin pv.length, f (pv.getD a 0) := by
  have h1 : ∑ t ∈ range k, f t = ∑ t ∈ pv.toFinset, f t := by
    symm; apply Finset.sum_subset
    · intro t ht; exact Finset.mem_range.mpr (hpk t (List.mem_toFinset.mp ht))
    · intro t ht hn; exact hf t (Finset.mem_range.mp ht) (fun h => hn (List.mem_toFinset.mpr h))
  rw [h1, List.sum_toFinset _ hnd]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro a h1 h2
  simp

section
variable {k W : ℕ} {M : ℕ → ℕ → ℚ} {j0 : ℕ} {s : St}

def Pf (s : St) (a : Fin s.2.1.length) : ℕ := s.2.1.getD a 0
def Qf (s : St) (a : Fin s.2.1.length) : ℕ := s.2.2.getD a 0

def MPQ (M : ℕ → ℕ → ℚ) (s : St) : Matrix (Fin s.2.1.length) (Fin s.2.1.length) ℚ :=
  fun a b => M (Pf s a) (Qf s b)

theorem Pf_inj (h : s.2.1.Nodup) (a b : Fin s.2.1.length) (he : Pf s a = Pf s b) : a = b := by
  unfold Pf at he
  rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] at he
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp he)

theorem Pf_mem (a : Fin s.2.1.length) : Pf s a ∈ s.2.1 := getD_mem_of_lt _ _ a.2
theorem Qf_mem (h : s.2.1.length = s.2.2.length) (a : Fin s.2.1.length) : Qf s a ∈ s.2.2 :=
  getD_mem_of_lt _ _ (h ▸ a.2)

theorem inv_closed (hW : j0 ≤ W) (h : Inv k W M j0 s) :
    ∃ G : ℕ → ℕ → ℚ,
      (Matrix.of fun a b => G (Pf s a) (Pf s b)) * MPQ M s = 1 ∧
      (∀ a, ∀ c < W, ent s.1 (Pf s a) c = ∑ b, G (Pf s a) (Pf s b) * M (Pf s b) c) ∧
      (∀ i < k, i ∉ s.2.1 → ∀ c < W, ent s.1 i c = M i c + ∑ b, G i (Pf s b) * M (Pf s b) c) ∧
      (∀ i < k, i ∉ s.2.1 → ∀ b', M i (Qf s b') + ∑ b, G i (Pf s b) * M (Pf s b) (Qf s b') = 0) ∧
      (∀ i < k, ∀ c < W, ent s.1 i c = ∑ t ∈ range k, G i t * M t c) ∧
      (∀ i < k, i ∉ s.2.1 → G i i = 1 ∧ ∀ t < k, t ≠ i → t ∉ s.2.1 → G i t = 0) ∧
      (∀ i ∈ s.2.1, ∀ t < k, t ∉ s.2.1 → G i t = 0) := by
  obtain ⟨hnd, hlen, hpk, hpc, ⟨G, hG, hGn, hGp⟩, hU, hZ, -⟩ := h
  have hQW : ∀ b, Qf s b < W := fun b => lt_of_lt_of_le (hpc _ (Qf_mem hlen b)) hW
  have hrowP : ∀ a, ∀ c < W, ent s.1 (Pf s a) c = ∑ b, G (Pf s a) (Pf s b) * M (Pf s b) c := by
    intro a c hc
    rw [hG _ (hpk _ (Pf_mem a)) c hc]
    exact sum_range_pv k s.2.1 hnd hpk _ (fun t ht htn => by rw [hGp _ (Pf_mem a) t ht htn, zero_mul])
  have hrowN : ∀ i < k, i ∉ s.2.1 → ∀ c < W, ent s.1 i c = M i c + ∑ b, G i (Pf s b) * M (Pf s b) c := by
    intro i hi hin c hc
    rw [hG i hi c hc]
    have e : ∀ t ∈ range k, G i t * M t c = (if t = i then M i c else 0) + (if t ∈ s.2.1 then G i t * M t c else 0) := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      by_cases h1 : t = i
      · subst h1; rw [if_pos rfl, if_neg hin, (hGn t hi hin).1]; ring
      · by_cases h2 : t ∈ s.2.1
        · rw [if_neg h1, if_pos h2]; ring
        · rw [if_neg h1, if_neg h2, (hGn i hi hin).2 t ht' h1 h2]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' (range k) i, if_pos (Finset.mem_range.mpr hi)]
    congr 1
    rw [sum_range_pv k s.2.1 hnd hpk _ (fun t _ htn => by rw [if_neg htn])]
    apply Finset.sum_congr rfl; intro b _; exact if_pos (Pf_mem b)
  refine ⟨G, ?_, hrowP, hrowN, ?_, hG, hGn, hGp⟩
  · ext a b
    rw [Matrix.mul_apply]
    have hu := hU a a.2 (Pf s a) (hpk _ (Pf_mem a))
    have e2 : ent s.1 (Pf s a) (Qf s b) = ∑ b', G (Pf s a) (Pf s b') * M (Pf s b') (Qf s b) := hrowP a _ (hQW b)
    have hu2 := hU b b.2 (Pf s a) (hpk _ (Pf_mem a))
    unfold MPQ
    simp only [Matrix.of_apply]
    rw [← e2]
    unfold Qf at *
    rw [hu2]
    by_cases hab : a = b
    · subst hab; simp [Pf]
    · rw [if_neg, Matrix.one_apply_ne hab]
      intro he; exact hab (Pf_inj hnd a b he)
  · intro i hi hin b'
    have := hU b' b'.2 i hi
    rw [if_neg (fun (he : i = s.2.1.getD b' 0) => hin (he ▸ Pf_mem b'))] at this
    rw [← hrowN i hi hin _ (hQW b')]
    exact this
end

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

theorem det_bound {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℤ) (B : ℕ) (hB : ∀ a b, |Z a b| ≤ B) :
    |Z.det| ≤ (r.factorial * B ^ r : ℕ) := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := Z) (x := (B : ℤ)) hB
  simpa [Fintype.card_fin] using this

theorem adj_bound {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℤ) (B : ℕ) (hB1 : 1 ≤ B) (hB : ∀ a b, |Z a b| ≤ B)
    (a b : Fin r) : |Z.adjugate a b| ≤ (r.factorial * B ^ r : ℕ) := by
  rw [Matrix.adjugate_apply]
  apply det_bound
  intro x y
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp; exact_mod_cast hB1
  · exact hB x y

theorem rat_bound (q : ℚ) (N D : ℤ) (H : ℕ) (hD : D ≠ 0) (hq : q * D = N) (hN : |N| ≤ H) (hDH : |D| ≤ H) :
    q.num.natAbs ≤ H ∧ q.den ≤ H := by
  have hq' : q = (N : ℚ) / D := by rw [← hq]; field_simp
  have h1 : q.num * D = N * q.den := by
    have := Rat.mul_den_eq_num q
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have e : (q.num : ℚ) * D = (N : ℚ) * q.den := by
      rw [← this, ← hq]; ring
    exact_mod_cast e
  have hdvd : (q.den : ℤ) ∣ D := by
    have : (q.den : ℤ) ∣ q.num * D := ⟨N, by rw [h1]; ring⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact_mod_cast q.reduced)).dvd_of_dvd_mul_left this
  have hden : q.den ≤ D.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simp at this
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hD) this
  have hNn : N.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN
  have hDn : D.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at hDH; exact_mod_cast hDH
  refine ⟨?_, ?_⟩
  · have e2 : q.num.natAbs * D.natAbs = N.natAbs * q.den := by
      have := congrArg Int.natAbs h1; rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
    have : q.num.natAbs * D.natAbs ≤ H * D.natAbs := by
      rw [e2]; exact Nat.mul_le_mul hNn hden
    exact Nat.le_of_mul_le_mul_right this (Int.natAbs_pos.mpr hD)
  · omega

def HB (r B : ℕ) : ℕ := (r * r + r + 1) * (r.factorial * B ^ r) * B ^ 2

theorem sum_abs_le {r : ℕ} (f : Fin r → ℤ) (C : ℕ) (h : ∀ b, |f b| ≤ C) : |∑ b, f b| ≤ (r * C : ℕ) := by
  calc |∑ b, f b| ≤ ∑ b, |f b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin r, (C : ℤ) := Finset.sum_le_sum (fun b _ => h b)
    _ = (r * C : ℕ) := by simp

theorem ent_bound {k W : ℕ} (Z : ℕ → ℕ → ℤ) (B : ℕ) (hB1 : 1 ≤ B) (hZ : ∀ t c, |Z t c| ≤ B)
    {j0 : ℕ} {s : St} (hW : j0 ≤ W) (h : Inv k W (fun t c => (Z t c : ℚ)) j0 s) :
    ∀ i < k, ∀ c < W, ∃ N D : ℤ, D ≠ 0 ∧ ent s.1 i c * D = N ∧ |N| ≤ HB s.2.1.length B ∧ |D| ≤ HB s.2.1.length B := by
  have hpk : ∀ i ∈ s.2.1, i < k := h.2.2.1
  obtain ⟨G, hX, hrowP, hrowN, hg, -, -, -⟩ := inv_closed hW h
  set r := s.2.1.length
  set ZPQ : Matrix (Fin r) (Fin r) ℤ := fun a b => Z (Pf s a) (Qf s b) with hZPQ
  have hM : MPQ (fun t c => (Z t c : ℚ)) s = (Int.castRingHom ℚ).mapMatrix ZPQ := by
    ext a b; rfl
  set X : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun a b => G (Pf s a) (Pf s b) with hXdef
  have hdetM : (MPQ (fun t c => (Z t c : ℚ)) s).det = (ZPQ.det : ℚ) := by
    rw [hM, ← RingHom.map_det]; rfl
  have hdet0 : ZPQ.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hX
    rw [Matrix.det_mul, Matrix.det_one, hdetM, h0] at this
    simp at this
  have hXinv : X = (MPQ (fun t c => (Z t c : ℚ)) s)⁻¹ := (Matrix.inv_eq_left_inv hX).symm
  have hXadj : ∀ a b, X a b * (ZPQ.det : ℚ) = (ZPQ.adjugate a b : ℚ) := by
    intro a b
    rw [hXinv, Matrix.inv_def, hdetM, hM, ← RingHom.map_adjugate]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
    have : (ZPQ.det : ℚ) ≠ 0 := by exact_mod_cast hdet0
    rw [Ring.inverse_eq_inv']
    field_simp
    rfl
  have hZB : ∀ a b, |ZPQ a b| ≤ B := fun a b => hZ _ _
  have hdetB := det_bound ZPQ B hZB
  have hadjB := adj_bound ZPQ B hB1 hZB
  have hF : (r.factorial * B ^ r : ℕ) ≤ HB r B := by
    unfold HB
    have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB1
    calc r.factorial * B ^ r = 1 * (r.factorial * B ^ r) * 1 := by ring
      _ ≤ (r * r + r + 1) * (r.factorial * B ^ r) * B ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) this
  intro i hi c hc
  by_cases hp : i ∈ s.2.1
  · obtain ⟨a, ha⟩ : ∃ a : Fin r, Pf s a = i := by
      obtain ⟨a, ha1, ha2⟩ := List.getElem_of_mem hp
      exact ⟨⟨a, ha1⟩, by unfold Pf; rw [List.getD_eq_getElem _ _ ha1]; exact ha2⟩
    refine ⟨∑ b, ZPQ.adjugate a b * Z (Pf s b) c, ZPQ.det, hdet0, ?_, ?_, le_trans hdetB (by exact_mod_cast hF)⟩
    · rw [← ha, hrowP a c hc, Finset.sum_mul, Int.cast_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Int.cast_mul, ← hXadj a b]; simp only [hXdef, Matrix.of_apply]; ring
    · refine le_trans (sum_abs_le _ (r.factorial * B ^ r * B) ?_) ?_
      · intro b; rw [abs_mul]
        have := hZ (Pf s b) c
        have h2 := hadjB a b
        push_cast at h2 ⊢
        exact mul_le_mul h2 this (abs_nonneg _) (by positivity)
      · have : r * (r.factorial * B ^ r * B) ≤ HB r B := by
          unfold HB
          calc r * (r.factorial * B ^ r * B) = r * (r.factorial * B ^ r) * B := by ring
            _ ≤ (r * r + r + 1) * (r.factorial * B ^ r) * B ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) le_rfl) (by nlinarith)
        exact_mod_cast this
  · have hgv : ∀ b, G i (Pf s b) = -∑ a', (Z i (Qf s a') : ℚ) * X a' b := by
      have hMX : MPQ (fun t c => (Z t c : ℚ)) s * X = 1 := mul_eq_one_comm.mp hX
      intro b
      have e1 : (fun b => G i (Pf s b)) = Matrix.vecMul (fun b => G i (Pf s b)) (MPQ (fun t c => (Z t c : ℚ)) s * X) := by
        rw [hMX, Matrix.vecMul_one]
      have e2 : Matrix.vecMul (fun b => G i (Pf s b)) (MPQ (fun t c => (Z t c : ℚ)) s) = fun b' => -(Z i (Qf s b') : ℚ) := by
        funext b'
        have := hg i hi hp b'
        simp only [Matrix.vecMul, dotProduct, MPQ] at *
        linarith
      rw [← Matrix.vecMul_vecMul, e2] at e1
      have := congrFun e1 b
      rw [this]; simp [Matrix.vecMul, dotProduct]
    refine ⟨Z i c * ZPQ.det - ∑ b, ∑ a', Z i (Qf s a') * ZPQ.adjugate a' b * Z (Pf s b) c, ZPQ.det, hdet0, ?_, ?_,
      le_trans hdetB (by exact_mod_cast hF)⟩
    · rw [hrowN i hi hp c hc, add_mul, Finset.sum_mul, Int.cast_sub, Int.cast_mul, Int.cast_sum]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro b _
      rw [hgv b, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, Int.cast_sum]
      congr 1
      apply Finset.sum_congr rfl; intro a' _
      rw [Int.cast_mul, Int.cast_mul, ← hXadj a' b]; ring
    · have hs : |∑ b, ∑ a', Z i (Qf s a') * ZPQ.adjugate a' b * Z (Pf s b) c| ≤ (r * (r * (B * (r.factorial * B ^ r) * B)) : ℕ) := by
        apply sum_abs_le; intro b; apply sum_abs_le; intro a'
        rw [abs_mul, abs_mul]
        have h1 := hZ i (Qf s a'); have h2 := hadjB a' b; have h3 := hZ (Pf s b) c
        push_cast at h2 ⊢
        have : |Z i (Qf s a')| * |ZPQ.adjugate a' b| ≤ B * (r.factorial * B ^ r) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        exact mul_le_mul this h3 (abs_nonneg _) (by positivity)
      have h1 : |Z i c * ZPQ.det| ≤ (B * (r.factorial * B ^ r) : ℕ) := by
        rw [abs_mul]; push_cast; exact mul_le_mul (hZ i c) (by exact_mod_cast hdetB) (abs_nonneg _) (by positivity)
      calc _ ≤ |Z i c * ZPQ.det| + |∑ b, ∑ a', Z i (Qf s a') * ZPQ.adjugate a' b * Z (Pf s b) c| := abs_sub _ _
        _ ≤ (B * (r.factorial * B ^ r) : ℕ) + (r * (r * (B * (r.factorial * B ^ r) * B)) : ℕ) := add_le_add h1 hs
        _ ≤ HB r B := by
          have : B * (r.factorial * B ^ r) + r * (r * (B * (r.factorial * B ^ r) * B)) ≤ HB r B := by
            unfold HB
            have hB2 : B ≤ B ^ 2 := by nlinarith
            calc B * (r.factorial * B ^ r) + r * (r * (B * (r.factorial * B ^ r) * B))
                = (r.factorial * B ^ r) * B + (r * r) * (r.factorial * B ^ r) * (B * B) := by ring
              _ ≤ (r.factorial * B ^ r) * B ^ 2 + (r * r) * (r.factorial * B ^ r) * B ^ 2 := by
                  gcongr; nlinarith
              _ = (1 + r * r) * ((r.factorial * B ^ r) * B ^ 2) := by ring
              _ ≤ (r * r + r + 1) * ((r.factorial * B ^ r) * B ^ 2) := Nat.mul_le_mul_right _ (by omega)
              _ = (r * r + r + 1) * (r.factorial * B ^ r) * B ^ 2 := by ring
          exact_mod_cast this

theorem inv_adj {k W : ℕ} (Z : ℕ → ℕ → ℤ) (B : ℕ) (hB1 : 1 ≤ B) (hZ : ∀ t c, |Z t c| ≤ B)
    {j0 : ℕ} {s : St} (hW : j0 ≤ W) (h : Inv k W (fun t c => (Z t c : ℚ)) j0 s) :
    ∃ G : ℕ → ℕ → ℚ, ∃ Δ : ℤ, Δ ≠ 0 ∧ |Δ| ≤ (s.2.1.length.factorial * B ^ s.2.1.length : ℕ) ∧
      (∀ a b : Fin s.2.1.length, ∃ A : ℤ, |A| ≤ (s.2.1.length.factorial * B ^ s.2.1.length : ℕ) ∧
        G (Pf s a) (Pf s b) * Δ = A) ∧
      (Matrix.of fun a b => G (Pf s a) (Pf s b)) * MPQ (fun t c => (Z t c : ℚ)) s = 1 ∧
      (∀ i < k, ∀ c < W, ent s.1 i c = ∑ t ∈ Finset.range k, G i t * (Z t c : ℚ)) ∧
      (∀ i < k, i ∉ s.2.1 → G i i = 1 ∧ ∀ t < k, t ≠ i → t ∉ s.2.1 → G i t = 0) ∧
      (∀ i ∈ s.2.1, ∀ t < k, t ∉ s.2.1 → G i t = 0) ∧
      (∀ i < k, i ∉ s.2.1 → ∀ b, G i (Pf s b) = -∑ a', (Z i (Qf s a') : ℚ) * G (Pf s a') (Pf s b)) := by
  obtain ⟨G, hX, hrowP, hrowN, hg, hG, hGn, hGp⟩ := inv_closed hW h
  set r := s.2.1.length
  set ZPQ : Matrix (Fin r) (Fin r) ℤ := fun a b => Z (Pf s a) (Qf s b) with hZPQ
  have hM : MPQ (fun t c => (Z t c : ℚ)) s = (Int.castRingHom ℚ).mapMatrix ZPQ := by
    ext a b; rfl
  set X : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun a b => G (Pf s a) (Pf s b) with hXdef
  have hdetM : (MPQ (fun t c => (Z t c : ℚ)) s).det = (ZPQ.det : ℚ) := by
    rw [hM, ← RingHom.map_det]; rfl
  have hdet0 : ZPQ.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hX
    rw [Matrix.det_mul, Matrix.det_one, hdetM, h0] at this
    simp at this
  have hXinv : X = (MPQ (fun t c => (Z t c : ℚ)) s)⁻¹ := (Matrix.inv_eq_left_inv hX).symm
  have hXadj : ∀ a b, X a b * (ZPQ.det : ℚ) = (ZPQ.adjugate a b : ℚ) := by
    intro a b
    rw [hXinv, Matrix.inv_def, hdetM, hM, ← RingHom.map_adjugate]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
    have : (ZPQ.det : ℚ) ≠ 0 := by exact_mod_cast hdet0
    rw [Ring.inverse_eq_inv']
    field_simp
    rfl
  have hZB : ∀ a b, |ZPQ a b| ≤ B := fun a b => hZ _ _
  refine ⟨G, ZPQ.det, hdet0, det_bound ZPQ B hZB, fun a b => ⟨ZPQ.adjugate a b, adj_bound ZPQ B hB1 hZB a b, ?_⟩,
    hX, hG, hGn, hGp, ?_⟩
  · exact hXadj a b
  · intro i hi hp b
    have hMX : MPQ (fun t c => (Z t c : ℚ)) s * X = 1 := mul_eq_one_comm.mp hX
    have e1 : (fun b => G i (Pf s b)) = Matrix.vecMul (fun b => G i (Pf s b)) (MPQ (fun t c => (Z t c : ℚ)) s * X) := by
      rw [hMX, Matrix.vecMul_one]
    have e2 : Matrix.vecMul (fun b => G i (Pf s b)) (MPQ (fun t c => (Z t c : ℚ)) s) = fun b' => -(Z i (Qf s b') : ℚ) := by
      funext b'
      have := hg i hi hp b'
      simp only [Matrix.vecMul, dotProduct, MPQ] at *
      linarith
    rw [← Matrix.vecMul_vecMul, e2] at e1
    have := congrFun e1 b
    rw [this]; simp [Matrix.vecMul, dotProduct, X]

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

def resid (Zm : ℕ → ℕ → ℤ) (m : ℕ) (v : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∑ c ∈ range m, (Zm t c : ℚ) * v c - Zm t m

theorem fact_pow_mono (r m B : ℕ) (hr : r ≤ m) (hB : 1 ≤ B) : r.factorial * B ^ r ≤ m.factorial * B ^ m :=
  Nat.mul_le_mul (Nat.factorial_le hr) (Nat.pow_le_pow_right hB hr)

theorem len_le_of_nodup (l : List ℕ) (m : ℕ) (hnd : l.Nodup) (h : ∀ c ∈ l, c < m) : l.length ≤ m := by
  have := List.toFinset_card_of_nodup hnd
  rw [← this]
  calc l.toFinset.card ≤ (range m).card := Finset.card_le_card (fun c hc => Finset.mem_range.mpr (h c (List.mem_toFinset.mp hc)))
    _ = m := Finset.card_range m

theorem split_sum (m : ℕ) (pc : List ℕ) (f : ℕ → ℚ) :
    ∑ c ∈ range m, f c = ∑ c ∈ range m, (if c ∈ pc then f c else 0) + ∑ c ∈ range m, (if c ∈ pc then 0 else f c) := by
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring

theorem sum_fin_abs_le (n : ℕ) (f : Fin n → ℚ) (C : ℚ) (h : ∀ b, |f b| ≤ C) : |∑ b, f b| ≤ n * C := by
  calc |∑ b, f b| ≤ ∑ b, |f b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, C := Finset.sum_le_sum (fun b _ => h b)
    _ = n * C := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem solver_spec (Zm : ℕ → ℕ → ℤ) (k m B : ℕ) (hB1 : 1 ≤ B) (hZ : ∀ t c, |Zm t c| ≤ B) (s : St)
    (hI : Inv k (m+1) (fun t c => (Zm t c : ℚ)) m s) (z : ℕ → ℚ) (δ : ℚ) (hδ0 : 0 ≤ δ)
    (hres : ∀ t < k, |resid Zm m z t| ≤ δ)
    (hδ : δ * (1 + m * m * B * (m.factorial * B ^ m)) * (m.factorial * B ^ m) < 1) :
    (∀ t < k, resid Zm m (yOut s m z) t = 0) ∧
    (∀ c < m, |yOut s m z c - z c| ≤ m * (m.factorial * B ^ m) * δ) := by
  have hI' := hI
  obtain ⟨hnd, hlen, hpk, hpc, -, hU, hZz, hpcn⟩ := hI'
  obtain ⟨G, Δ, hΔ0, hΔB, hA, hX, hG, hGn, hGp, hGi⟩ := inv_adj Zm B hB1 hZ (Nat.le_succ m) hI
  have hrm : s.2.1.length ≤ m := by rw [hlen]; exact len_le_of_nodup _ m hpcn hpc
  have hFr : s.2.1.length.factorial * B ^ s.2.1.length ≤ m.factorial * B ^ m := fact_pow_mono _ m B hrm hB1
  have hFq : ((s.2.1.length.factorial * B ^ s.2.1.length : ℕ) : ℚ) ≤ (m.factorial : ℚ) * (B : ℚ) ^ m := by
    exact_mod_cast hFr
  have hrmq : (s.2.1.length : ℚ) ≤ m := by exact_mod_cast hrm
  set F : ℚ := (m.factorial : ℚ) * (B : ℚ) ^ m with hF
  have hF0 : 0 ≤ F := by positivity
  have hΔ1 : (1 : ℚ) ≤ |(Δ : ℚ)| := by
    have : (1 : ℤ) ≤ |Δ| := Int.one_le_abs hΔ0
    rw [← Int.cast_abs]; exact_mod_cast this
  have hΔF : |(Δ : ℚ)| ≤ F := by
    have h : ((|Δ| : ℤ) : ℚ) ≤ (((s.2.1.length.factorial * B ^ s.2.1.length : ℕ) : ℤ) : ℚ) := by exact_mod_cast hΔB
    rw [Int.cast_abs, Int.cast_natCast] at h
    linarith
  have hB0 : (0 : ℚ) ≤ B := by positivity
  have hZq : ∀ t c, |(Zm t c : ℚ)| ≤ B := by
    intro t c
    have h : ((|Zm t c| : ℤ) : ℚ) ≤ ((B : ℤ) : ℚ) := by exact_mod_cast hZ t c
    rwa [Int.cast_abs, Int.cast_natCast] at h
  choose Af hAfB hAfe using hA
  have hXb : ∀ a b : Fin s.2.1.length, |G (Pf s a) (Pf s b)| ≤ F := by
    intro a b
    have h1 : |G (Pf s a) (Pf s b)| * |(Δ : ℚ)| = |(Af a b : ℚ)| := by rw [← abs_mul, hAfe]
    have h2 : |(Af a b : ℚ)| ≤ F := by
      have h : ((|Af a b| : ℤ) : ℚ) ≤ (((s.2.1.length.factorial * B ^ s.2.1.length : ℕ) : ℤ) : ℚ) := by
        exact_mod_cast hAfB a b
      rw [Int.cast_abs, Int.cast_natCast] at h
      linarith
    nlinarith [abs_nonneg (G (Pf s a) (Pf s b))]

  have hlin : ∀ v : ℕ → ℚ, ∀ i < k, ∑ c ∈ range m, ent s.1 i c * v c - ent s.1 i m = ∑ t ∈ range k, G i t * resid Zm m v t := by
    intro v i hi
    have e1 : ∀ c ∈ range m, ent s.1 i c * v c = ∑ t ∈ range k, G i t * (Zm t c : ℚ) * v c := by
      intro c hc; rw [hG i hi c (by have := Finset.mem_range.mp hc; omega), Finset.sum_mul]
    rw [Finset.sum_congr rfl e1, hG i hi m (by omega), Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro t _
    simp only [resid, mul_sub, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro c _; ring
  have hlinP : ∀ w : ℕ → ℚ, ∀ a : Fin s.2.1.length, ∑ t ∈ range k, G (Pf s a) t * w t = ∑ b, G (Pf s a) (Pf s b) * w (Pf s b) := by
    intro w a
    exact sum_range_pv k s.2.1 hnd hpk _ (fun t ht htn => by rw [hGp _ (Pf_mem a) t ht htn, zero_mul])
  have hlinN : ∀ w : ℕ → ℚ, ∀ i < k, i ∉ s.2.1 → ∑ t ∈ range k, G i t * w t = w i + ∑ b, G i (Pf s b) * w (Pf s b) := by
    intro w i hi hin
    have e : ∀ t ∈ range k, G i t * w t = (if t = i then w i else 0) + (if t ∈ s.2.1 then G i t * w t else 0) := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      by_cases h1 : t = i
      · subst h1; rw [if_pos rfl, if_neg hin, (hGn t hi hin).1]; ring
      · by_cases h2 : t ∈ s.2.1
        · rw [if_neg h1, if_pos h2]; ring
        · rw [if_neg h1, if_neg h2, (hGn i hi hin).2 t ht' h1 h2]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' (range k) i, if_pos (Finset.mem_range.mpr hi)]
    congr 1
    rw [sum_range_pv k s.2.1 hnd hpk _ (fun t _ htn => by rw [if_neg htn])]
    apply Finset.sum_congr rfl; intro b _; exact if_pos (Pf_mem b)
  have hE1 : ∀ a b : Fin s.2.1.length, ent s.1 (Pf s a) (Qf s b) = if a = b then 1 else 0 := by
    intro a b
    have := hU b b.2 (Pf s a) (hpk _ (Pf_mem a))
    unfold Qf; rw [this]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]; exact if_pos rfl
    · rw [if_neg hab, if_neg]; intro he; exact hab (Pf_inj hnd a b he)
  have hE2 : ∀ i < k, i ∉ s.2.1 → ∀ c < m, ent s.1 i c = 0 := by
    intro i hi hin c hc
    by_cases hcp : c ∈ s.2.2
    · obtain ⟨b, hb1, hb2⟩ := List.getElem_of_mem hcp
      have hb1' : b < s.2.1.length := by rw [hlen]; exact hb1
      have := hU b hb1' i hi
      rw [List.getD_eq_getElem _ _ hb1, hb2] at this
      rw [this, if_neg]; intro he; exact hin (he ▸ getD_mem_of_lt _ _ hb1')
    · exact hZz c hc hcp i hi hin
  have hidx : ∀ a : Fin s.2.1.length, s.2.2.idxOf (Qf s a) = a := by
    intro a
    have ha : (a : ℕ) < s.2.2.length := by rw [← hlen]; exact a.2
    unfold Qf
    rw [List.getD_eq_getElem _ _ ha]
    exact hpcn.idxOf_getElem _ _
  have hsumQ : ∀ f : ℕ → ℚ, ∑ c ∈ range m, (if c ∈ s.2.2 then f c else 0) = ∑ a : Fin s.2.1.length, f (Qf s a) := by
    intro f
    rw [sum_range_pv m s.2.2 hpcn hpc _ (fun t _ htn => by rw [if_neg htn])]
    have e1 : ∑ a : Fin s.2.2.length, (if s.2.2.getD a 0 ∈ s.2.2 then f (s.2.2.getD a 0) else 0) =
        ∑ a ∈ range s.2.2.length, f (s.2.2.getD a 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun a => if s.2.2.getD a 0 ∈ s.2.2 then f (s.2.2.getD a 0) else 0)]
      apply Finset.sum_congr rfl; intro a ha; rw [if_pos (getD_mem_of_lt _ _ (Finset.mem_range.mp ha))]
    have e2 : ∑ a : Fin s.2.1.length, f (Qf s a) = ∑ a ∈ range s.2.1.length, f (s.2.2.getD a 0) :=
      Fin.sum_univ_eq_sum_range (fun a => f (s.2.2.getD a 0)) _
    rw [e1, e2, hlen]
  have hpcsum : ∀ (a : Fin s.2.1.length) (v : ℕ → ℚ), ∑ c ∈ range m, ent s.1 (Pf s a) c * v c =
      v (Qf s a) + ∑ c ∈ range m, (if c ∈ s.2.2 then 0 else ent s.1 (Pf s a) c * v c) := by
    intro a v
    rw [split_sum m s.2.2, hsumQ]
    congr 1
    simp only [hE1 a, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hyQ : ∀ a : Fin s.2.1.length, yOut s m z (Qf s a) =
      ent s.1 (Pf s a) m - ∑ c ∈ range m, (if c ∈ s.2.2 then 0 else ent s.1 (Pf s a) c * z c) := by
    intro a
    unfold yOut; rw [if_pos (Qf_mem hlen a), hidx a]; rfl
  have hyN : ∀ c, c ∉ s.2.2 → yOut s m z c = z c := by
    intro c hc; unfold yOut; rw [if_neg hc]

  have hpz : ∀ a : Fin s.2.1.length, ∑ c ∈ range m, ent s.1 (Pf s a) c * yOut s m z c - ent s.1 (Pf s a) m = 0 := by
    intro a
    rw [hpcsum a, hyQ a]
    have : ∑ c ∈ range m, (if c ∈ s.2.2 then 0 else ent s.1 (Pf s a) c * yOut s m z c) =
        ∑ c ∈ range m, (if c ∈ s.2.2 then 0 else ent s.1 (Pf s a) c * z c) := by
      apply Finset.sum_congr rfl; intro c _
      by_cases hc : c ∈ s.2.2
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, hyN c hc]
    rw [this]; ring
  set Xm : Matrix (Fin s.2.1.length) (Fin s.2.1.length) ℚ := Matrix.of fun a b => G (Pf s a) (Pf s b) with hXm
  have hvz : ∀ b : Fin s.2.1.length, resid Zm m (yOut s m z) (Pf s b) = 0 := by
    have hmv : Xm.mulVec (fun b => resid Zm m (yOut s m z) (Pf s b)) = 0 := by
      funext a
      have h1 := hlin (yOut s m z) (Pf s a) (hpk _ (Pf_mem a))
      rw [hpz a, hlinP] at h1
      simp only [Matrix.mulVec, dotProduct, hXm, Matrix.of_apply, Pi.zero_apply]
      exact h1.symm
    have hXinv : MPQ (fun t c => (Zm t c : ℚ)) s * Xm = 1 := mul_eq_one_comm.mp hX
    have : (fun b => resid Zm m (yOut s m z) (Pf s b)) = 0 := by
      rw [← Matrix.one_mulVec (fun b => resid Zm m (yOut s m z) (Pf s b)), ← hXinv, ← Matrix.mulVec_mulVec, hmv,
        Matrix.mulVec_zero]
    intro b; exact congrFun this b

  have hGb : ∀ i < k, i ∉ s.2.1 → ∀ b : Fin s.2.1.length, |G i (Pf s b)| ≤ m * B * F := by
    intro i hi hin b
    rw [hGi i hi hin b, abs_neg]
    have := sum_fin_abs_le s.2.1.length (fun a' => (Zm i (Qf s a') : ℚ) * G (Pf s a') (Pf s b)) (B * F)
      (fun a' => by rw [abs_mul]; exact mul_le_mul (hZq _ _) (hXb _ _) (abs_nonneg _) hB0)
    calc _ ≤ (s.2.1.length : ℚ) * (B * F) := this
      _ ≤ m * (B * F) := mul_le_mul_of_nonneg_right hrmq (by positivity)
      _ = m * B * F := by ring
  have hent0 : ∀ i < k, i ∉ s.2.1 → ent s.1 i m = 0 := by
    intro i hi hin
    have hz := hlin z i hi
    rw [hlinN _ i hi hin] at hz
    have hzero : ∑ c ∈ range m, ent s.1 i c * z c = 0 :=
      Finset.sum_eq_zero (fun c hc => by rw [hE2 i hi hin c (Finset.mem_range.mp hc), zero_mul])
    rw [hzero] at hz
    have hbd : |ent s.1 i m| ≤ δ * (1 + m * m * B * F) := by
      have h1 : |∑ b, G i (Pf s b) * resid Zm m z (Pf s b)| ≤ s.2.1.length * (m * B * F * δ) :=
        sum_fin_abs_le _ _ _ (fun b => by
          rw [abs_mul]; exact mul_le_mul (hGb i hi hin b) (hres _ (hpk _ (Pf_mem b))) (abs_nonneg _) (by positivity))
      have h2 : (s.2.1.length : ℚ) * (m * B * F * δ) ≤ m * (m * B * F * δ) :=
        mul_le_mul_of_nonneg_right hrmq (by positivity)
      have h3 : |ent s.1 i m| = |resid Zm m z i + ∑ b, G i (Pf s b) * resid Zm m z (Pf s b)| := by
        rw [← abs_neg, ← hz]; ring_nf
      rw [h3]
      calc _ ≤ |resid Zm m z i| + |∑ b, G i (Pf s b) * resid Zm m z (Pf s b)| := abs_add_le _ _
        _ ≤ δ + m * (m * B * F * δ) := by linarith [hres i hi]
        _ = δ * (1 + m * m * B * F) := by ring
    have hent : ent s.1 i m = Zm i m + ∑ b, G i (Pf s b) * Zm (Pf s b) m := by
      rw [hG i hi m (by omega)]; exact hlinN (fun t => (Zm t m : ℚ)) i hi hin
    have hGΔ : ∀ b, G i (Pf s b) * Δ = -(∑ a', (Zm i (Qf s a') : ℚ) * (Af a' b : ℚ)) := by
      intro b
      rw [hGi i hi hin b, neg_mul, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro a' _; rw [mul_assoc, hAfe a' b]
    have hN : ent s.1 i m * Δ = ((Zm i m * Δ + ∑ b, (-(∑ a', Zm i (Qf s a') * Af a' b)) * Zm (Pf s b) m : ℤ) : ℚ) := by
      push_cast
      rw [hent, add_mul, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro b _
      rw [mul_right_comm, hGΔ b]
    by_contra hne
    set N : ℤ := Zm i m * Δ + ∑ b, (-(∑ a', Zm i (Qf s a') * Af a' b)) * Zm (Pf s b) m with hNdef
    have hN0 : N ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero] at hN
      rcases mul_eq_zero.mp hN with h | h
      · exact hne h
      · exact hΔ0 (by exact_mod_cast h)
    have hN1 : (1 : ℚ) ≤ |(N : ℚ)| := by
      have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN0
      rw [← Int.cast_abs]; exact_mod_cast this
    have h4 : |ent s.1 i m| * |(Δ : ℚ)| = |(N : ℚ)| := by rw [← abs_mul, hN]
    have h5 : |ent s.1 i m| * |(Δ : ℚ)| ≤ |ent s.1 i m| * F := mul_le_mul_of_nonneg_left hΔF (abs_nonneg _)
    have h6 : |ent s.1 i m| * F ≤ δ * (1 + m * m * B * F) * F := mul_le_mul_of_nonneg_right hbd hF0
    linarith
  refine ⟨?_, ?_⟩
  · intro t ht
    by_cases htp : t ∈ s.2.1
    · obtain ⟨b, hb1, hb2⟩ := List.getElem_of_mem htp
      have := hvz ⟨b, hb1⟩
      have he : Pf s ⟨b, hb1⟩ = t := by unfold Pf; rw [List.getD_eq_getElem _ _ hb1]; exact hb2
      rwa [he] at this
    · have h1 := hlin (yOut s m z) t ht
      rw [hlinN _ t ht htp, Finset.sum_eq_zero (fun c hc => by rw [hE2 t ht htp c (Finset.mem_range.mp hc), zero_mul]),
        hent0 t ht htp] at h1
      simp only [hvz, mul_zero, Finset.sum_const_zero, add_zero] at h1
      linarith
  · intro c hc
    by_cases hcp : c ∈ s.2.2
    · obtain ⟨b, hb1, hb2⟩ := List.getElem_of_mem hcp
      have hb1' : b < s.2.1.length := by rw [hlen]; exact hb1
      have he : Qf s ⟨b, hb1'⟩ = c := by unfold Qf; rw [List.getD_eq_getElem _ _ hb1]; exact hb2
      rw [← he]
      set a : Fin s.2.1.length := ⟨b, hb1'⟩
      have h1 := hlin z (Pf s a) (hpk _ (Pf_mem a))
      rw [hlinP, hpcsum a z] at h1
      have h2 : yOut s m z (Qf s a) - z (Qf s a) = -∑ b, G (Pf s a) (Pf s b) * resid Zm m z (Pf s b) := by
        rw [hyQ a, ← h1]; ring
      rw [h2, abs_neg]
      have h3 := sum_fin_abs_le s.2.1.length (fun b => G (Pf s a) (Pf s b) * resid Zm m z (Pf s b)) (F * δ)
        (fun b => by rw [abs_mul]; exact mul_le_mul (hXb _ _) (hres _ (hpk _ (Pf_mem b))) (abs_nonneg _) hF0)
      calc _ ≤ (s.2.1.length : ℚ) * (F * δ) := h3
        _ ≤ m * (F * δ) := mul_le_mul_of_nonneg_right hrmq (by positivity)
        _ = m * F * δ := by ring
    · rw [hyN c hcp, sub_self, abs_zero]; positivity

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

theorem const_bound (N m : ℕ) (hm : m ≤ N) :
    2 ^ N * (1 + m * m * 2 ^ N * (m.factorial * (2 ^ N) ^ m)) * (m.factorial * (2 ^ N) ^ m) < 2 ^ aE N ∧
    m * m * (m.factorial * (2 ^ N) ^ m) * 2 ^ N * 2 ^ N < 2 ^ aE N := by
  have hF : m.factorial * (2 ^ N) ^ m ≤ 2 ^ (2 * N * N) := by
    have h1 : m.factorial ≤ 2 ^ (N * N) :=
      calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
        _ ≤ N ^ N := by
            rcases Nat.eq_zero_or_pos N with h0 | h0
            · subst h0; have : m = 0 := by omega
              subst this; simp
            · exact (Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right h0 hm)
        _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
        _ = 2 ^ (N * N) := by rw [← pow_mul]
    have h2 : (2 ^ N) ^ m ≤ 2 ^ (N * N) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)
    calc m.factorial * (2 ^ N) ^ m ≤ 2 ^ (N * N) * 2 ^ (N * N) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * N * N) := by rw [← pow_add]; ring_nf
  have hm2 : m ≤ 2 ^ N := hm.trans (Nat.lt_two_pow_self).le
  set F := m.factorial * (2 ^ N) ^ m
  have hX : m * m * 2 ^ N * F ≤ 2 ^ (3 * N + 2 * N * N) := by
    calc m * m * 2 ^ N * F ≤ 2 ^ N * 2 ^ N * 2 ^ N * 2 ^ (2 * N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm2 hm2) le_rfl) hF
      _ = 2 ^ (3 * N + 2 * N * N) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have h1X : 1 + m * m * 2 ^ N * F ≤ 2 ^ (3 * N + 2 * N * N + 1) := by
    have : 1 ≤ 2 ^ (3 * N + 2 * N * N) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have ha1 : 2 ^ (N + (3 * N + 2 * N * N + 1) + 2 * N * N) < 2 ^ aE N := by
    apply Nat.pow_lt_pow_right (by norm_num); unfold aE; nlinarith
  have ha2 : 2 ^ (N + N + 2 * N * N + N + N) < 2 ^ aE N := by
    apply Nat.pow_lt_pow_right (by norm_num); unfold aE; nlinarith
  constructor
  · calc 2 ^ N * (1 + m * m * 2 ^ N * F) * F ≤ 2 ^ N * 2 ^ (3 * N + 2 * N * N + 1) * 2 ^ (2 * N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1X) hF
      _ = 2 ^ (N + (3 * N + 2 * N * N + 1) + 2 * N * N) := by rw [← pow_add, ← pow_add]
      _ < 2 ^ aE N := ha1
  · calc m * m * F * 2 ^ N * 2 ^ N ≤ 2 ^ N * 2 ^ N * 2 ^ (2 * N * N) * 2 ^ N * 2 ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm2 hm2) hF) le_rfl) le_rfl
      _ = 2 ^ (N + N + 2 * N * N + N + N) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ < 2 ^ aE N := ha2

theorem aE_pos (N : ℕ) : 1 ≤ aE N := by unfold aE; omega

theorem tau_pos (N j : ℕ) : 0 < tau N j := by unfold tau; positivity

theorem tau_succ (N j : ℕ) : tau N (j + 1) = 2 ^ aE N * tau N j := by
  unfold tau; rw [mul_add, mul_one, pow_add]; ring

theorem tau_zero (N : ℕ) : tau N 0 = 2 * epsN N := by
  unfold tau epsN; rw [mul_zero, pow_zero, pow_succ]; field_simp

theorem tau_le (N j : ℕ) (hj : j ≤ 3 * N) : tau N j * 2 ^ aE N ≤ 1 := by
  unfold tau
  rw [div_mul_eq_mul_div, div_le_one (by positivity), ← pow_add, pow_add (2:ℚ) (aE N)]
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := Nat.mul_le_mul_left (aE N) hj; nlinarith

theorem tau_mono (N : ℕ) {j1 j2 : ℕ} (h : j1 ≤ j2) : tau N j1 ≤ tau N j2 := by
  unfold tau
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h)

theorem tau_lt_succ (N j : ℕ) : tau N j < tau N (j + 1) := by
  rw [tau_succ]
  have h1 : (2 : ℚ) ≤ 2 ^ aE N := by
    calc (2:ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ aE N := pow_le_pow_right₀ (by norm_num) (aE_pos N)
  have := tau_pos N j; nlinarith

theorem exists_good (N : ℕ) (vs : List ℚ) (hl : vs.length ≤ 3 * N) :
    ∃ j < 3 * N + 1, goodB N vs j = true := by
  by_contra hc
  push_neg at hc
  have hb : ∀ j ∈ range (3 * N + 1), ∃ v ∈ vs, tau N j ≤ v ∧ v < tau N (j + 1) := by
    intro j hj
    have := hc j (Finset.mem_range.mp hj)
    unfold goodB at this
    rw [ne_eq, List.all_eq_true] at this
    push_neg at this
    obtain ⟨v, hv, h⟩ := this
    simp at h
    exact ⟨v, hv, h⟩
  choose! f hf1 hf2 using hb
  have hcard : (vs.toFinset).card < (range (3 * N + 1)).card := by
    rw [Finset.card_range]; have := List.toFinset_card_le vs; omega
  obtain ⟨x, hx, y, hy, hxy, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun j hj => List.mem_toFinset.mpr (hf1 j hj))
  have h1 := hf2 x hx; have h2 := hf2 y hy
  rw [he] at h1
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · have := tau_mono N (show x + 1 ≤ y by omega); linarith [h1.2, h2.1]
  · have := tau_mono N (show y + 1 ≤ x by omega); linarith [h1.1, h2.2]

theorem lev_spec (N : ℕ) (vs : List ℚ) (hl : vs.length ≤ 3 * N) :
    lev N vs ≤ 3 * N ∧ ∀ v ∈ vs, v < tau N (lev N vs) ∨ tau N (lev N vs + 1) ≤ v := by
  obtain ⟨j, hj, hg⟩ := exists_good N vs hl
  have hlt : lev N vs < (List.range (3 * N + 1)).length := by
    unfold lev; rw [List.findIdx_lt_length]
    exact ⟨j, List.mem_range.mpr hj, hg⟩
  rw [List.length_range] at hlt
  refine ⟨by omega, ?_⟩
  have hgl : goodB N vs (lev N vs) = true := by
    have := List.findIdx_getElem (p := goodB N vs) (xs := List.range (3 * N + 1)) (w := by rw [List.length_range]; exact hlt)
    simp only [List.getElem_range] at this
    exact this
  intro v hv
  unfold goodB at hgl
  rw [List.all_eq_true] at hgl
  have := hgl v hv
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt] at this
  exact this

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

theorem getD_map_range (n : ℕ) (f : ℕ → ℚ) (c : ℕ) :
    ((List.range n).map f).getD c 0 = if c < n then f c else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem isInt_den_mul (d : ℕ) (q : ℚ) (h : q.den ∣ d) : ∃ z : ℤ, (d : ℚ) * q = z := by
  obtain ⟨e, he⟩ := h
  refine ⟨e * q.num, ?_⟩
  have h1 : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  have h2 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h3 : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact ((div_eq_iff h2).mp h1).symm
  calc (d : ℚ) * q = (e : ℚ) * ((q.den : ℚ) * q) := by rw [he]; push_cast; ring
    _ = ((e * q.num : ℤ) : ℚ) := by rw [h3]; push_cast; ring

theorem ent_mem_or_zero (QL : List (List ℚ)) (i c : ℕ) : ent QL i c ∈ QL.flatten ∨ ent QL i c = 0 := by
  unfold ent
  by_cases hi : i < QL.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hc : c < QL[i].length
    · left; rw [List.getD_eq_getElem _ _ hc]
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hi, List.getElem_mem hc⟩
    · right; rw [List.getD_eq_default (l := QL[i]) (d := 0) (by omega)]
  · right; rw [List.getD_eq_default (l := QL) (d := []) (by omega)]; rfl

theorem getD_mem_or_zero (cL : List ℚ) (i : ℕ) : cL.getD i 0 ∈ cL ∨ cL.getD i 0 = 0 := by
  by_cases hi : i < cL.length
  · left; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  · right; rw [List.getD_eq_default _ _ (by omega)]

theorem den_dvd_D0 (QL : List (List ℚ)) (cL : List ℚ) (q : ℚ) (h : q ∈ QL.flatten ++ cL) : q.den ∣ D0f QL cL :=
  List.dvd_prod (List.mem_map_of_mem h)

theorem D0_int (QL : List (List ℚ)) (cL : List ℚ) (q : ℚ) (h : q ∈ QL.flatten ++ cL ∨ q = 0) :
    ∃ z : ℤ, (D0f QL cL : ℚ) * q = z := by
  rcases h with h | h
  · exact isInt_den_mul _ _ (den_dvd_D0 QL cL q h)
  · exact ⟨0, by rw [h]; simp⟩

theorem mem_rowsFor (m : ℕ) (τ D : ℚ) (QL : List (List ℚ)) (cL zL : List ℚ) (i : ℕ) (r : List ℚ) :
    r ∈ rowsFor m τ D QL cL zL i ↔ (zL.getD i 0 < τ ∧ r = eRow m i 0) ∨ (1 - zL.getD i 0 < τ ∧ r = eRow m i 1) ∨
      (|fv m QL cL (fun j => zL.getD j 0) i| < τ ∧ r = mRow m D QL cL i) := by
  unfold rowsFor
  simp only [List.mem_append]
  constructor
  · intro h
    rcases h with (h | h) | h
    · by_cases h1 : zL.getD i 0 < τ
      · rw [if_pos h1] at h; exact Or.inl ⟨h1, List.mem_singleton.mp h⟩
      · rw [if_neg h1] at h; simp at h
    · by_cases h1 : 1 - zL.getD i 0 < τ
      · rw [if_pos h1] at h; exact Or.inr (Or.inl ⟨h1, List.mem_singleton.mp h⟩)
      · rw [if_neg h1] at h; simp at h
    · by_cases h1 : |fv m QL cL (fun j => zL.getD j 0) i| < τ
      · rw [if_pos h1] at h; exact Or.inr (Or.inr ⟨h1, List.mem_singleton.mp h⟩)
      · rw [if_neg h1] at h; simp at h
  · intro h
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
    · left; left; rw [if_pos h1]; simp [h]
    · left; right; rw [if_pos h1]; simp [h]
    · right; rw [if_pos h1]; simp [h]

theorem mem_sysR (m : ℕ) (τ D : ℚ) (QL : List (List ℚ)) (cL zL : List ℚ) (r : List ℚ) :
    r ∈ sysR m τ D QL cL zL ↔ ∃ i < m, r ∈ rowsFor m τ D QL cL zL i := by
  unfold sysR; simp [List.mem_flatMap]

theorem resid_row (Zm : ℕ → ℕ → ℤ) (R0 : List (List ℚ)) (hZ : ∀ t c, (Zm t c : ℚ) = ent R0 t c)
    (m : ℕ) (v : ℕ → ℚ) (t : ℕ) :
    resid Zm m v t = ∑ c ∈ range m, (R0.getD t []).getD c 0 * v c - (R0.getD t []).getD m 0 := by
  unfold resid; simp only [hZ]; rfl

theorem sum_eRow (m i : ℕ) (r : ℚ) (v : ℕ → ℚ) (hi : i < m) :
    ∑ c ∈ range m, (eRow m i r).getD c 0 * v c - (eRow m i r).getD m 0 = v i - r := by
  unfold eRow
  rw [getD_map_range, if_pos (show m < m + 1 by omega), if_pos rfl]
  congr 1
  rw [Finset.sum_congr rfl (fun c hc => by
    rw [getD_map_range, if_pos (by have := Finset.mem_range.mp hc; omega), if_neg (by have := Finset.mem_range.mp hc; omega)])]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range m) i, if_pos (Finset.mem_range.mpr hi)]

theorem sum_mRow (m : ℕ) (D : ℚ) (QL : List (List ℚ)) (cL : List ℚ) (i : ℕ) (v : ℕ → ℚ) :
    ∑ c ∈ range m, (mRow m D QL cL i).getD c 0 * v c - (mRow m D QL cL i).getD m 0 = D * fv m QL cL v i := by
  unfold mRow fv
  rw [getD_map_range, if_pos (show m < m + 1 by omega), if_pos rfl]
  rw [Finset.sum_congr rfl (fun c hc => by
    rw [getD_map_range, if_pos (by have := Finset.mem_range.mp hc; omega), if_neg (by have := Finset.mem_range.mp hc; omega)])]
  rw [mul_add, Finset.mul_sum]
  have : ∀ c ∈ range m, D * ent QL i c * v c = D * (ent QL i c * v c) := fun c _ => by ring
  rw [Finset.sum_congr rfl this]; ring

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

theorem fv_congr (m : ℕ) (QL : List (List ℚ)) (cL : List ℚ) (f g : ℕ → ℚ) (h : ∀ j < m, f j = g j) (i : ℕ) :
    fv m QL cL f i = fv m QL cL g i := by
  unfold fv; congr 1; apply Finset.sum_congr rfl; intro j hj; rw [h j (Finset.mem_range.mp hj)]

theorem len_flatMap3 (f : ℕ → List ℚ) (hf : ∀ i, (f i).length = 3) (m : ℕ) :
    ((List.range m).flatMap f).length = 3 * m := by
  induction m with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; ring

theorem valsL_length (m : ℕ) (QL : List (List ℚ)) (cL zL : List ℚ) : (valsL m QL cL zL).length = 3 * m :=
  len_flatMap3 _ (fun _ => rfl) m

theorem eRow_entry (m i c : ℕ) (r : ℚ) (hr : r = 0 ∨ r = 1) :
    (eRow m i r).getD c 0 = 0 ∨ (eRow m i r).getD c 0 = 1 := by
  unfold eRow; rw [getD_map_range]
  split_ifs <;> simp [hr]

theorem zo_entry (x : ℚ) (N : ℕ) (h : x = 0 ∨ x = 1) : (∃ z : ℤ, x = z) ∧ |x| ≤ 2 ^ N := by
  have h1N : (1 : ℚ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  rcases h with h | h <;> subst h
  · exact ⟨⟨0, by simp⟩, by simp⟩
  · exact ⟨⟨1, by simp⟩, by simpa using h1N⟩

theorem mem_valsL (m : ℕ) (QL : List (List ℚ)) (cL zL : List ℚ) (i : ℕ) (hi : i < m) :
    zL.getD i 0 ∈ valsL m QL cL zL ∧ 1 - zL.getD i 0 ∈ valsL m QL cL zL ∧
      |fv m QL cL (fun j => zL.getD j 0) i| ∈ valsL m QL cL zL := by
  unfold valsL
  refine ⟨?_, ?_, ?_⟩ <;> exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩

theorem row_entry (N m : ℕ) (τ : ℚ) (QL : List (List ℚ)) (cL zL : List ℚ)
    (hQB : ∀ i c, |(D0f QL cL : ℚ) * ent QL i c| ≤ 2 ^ N) (hcB : ∀ i, |(D0f QL cL : ℚ) * cL.getD i 0| ≤ 2 ^ N)
    (r : List ℚ) (hr : r ∈ sysR m τ (D0f QL cL) QL cL zL) (c : ℕ) :
    (∃ z : ℤ, r.getD c 0 = z) ∧ |r.getD c 0| ≤ 2 ^ N := by
  have h1N : (1 : ℚ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  obtain ⟨i, hi, hri⟩ := (mem_sysR _ _ _ _ _ _ r).mp hr
  rcases (mem_rowsFor _ _ _ _ _ _ _ r).mp hri with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · subst h; exact zo_entry _ N (eRow_entry m i c 0 (Or.inl rfl))
  · subst h; exact zo_entry _ N (eRow_entry m i c 1 (Or.inr rfl))
  · subst h; unfold mRow; rw [getD_map_range]
    split_ifs
    · obtain ⟨z, hz⟩ := D0_int QL cL (cL.getD i 0) (by
        rcases getD_mem_or_zero cL i with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr h)
      exact ⟨⟨-z, by rw [hz]; push_cast; ring⟩, by rw [abs_neg]; exact hcB i⟩
    · obtain ⟨z, hz⟩ := D0_int QL cL (ent QL i c) (by
        rcases ent_mem_or_zero QL i c with h | h
        · exact Or.inl (List.mem_append_left _ h)
        · exact Or.inr h)
      exact ⟨⟨z, hz⟩, hQB i c⟩
    · exact ⟨⟨0, by simp⟩, by simp⟩

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

set_option maxHeartbeats 1000000 in
theorem decodeL_kkt (N m : ℕ) (QL : List (List ℚ)) (cL zL : List ℚ) (hmN : m ≤ N)
    (hD1 : 1 ≤ D0f QL cL)
    (hQB : ∀ i c, |(D0f QL cL : ℚ) * ent QL i c| ≤ 2 ^ N) (hcB : ∀ i, |(D0f QL cL : ℚ) * cL.getD i 0| ≤ 2 ^ N)
    (hDB : (D0f QL cL : ℚ) ≤ 2 ^ N)
    (hz : ∀ i < m, 0 ≤ zL.getD i 0 ∧ zL.getD i 0 ≤ 1 ∧
      (0 < zL.getD i 0 → fv m QL cL (fun j => zL.getD j 0) i ≤ epsN N) ∧
      (zL.getD i 0 < 1 → -epsN N ≤ fv m QL cL (fun j => zL.getD j 0) i)) :
    (∀ i < m, 0 ≤ (decodeL N m QL cL zL).getD i 0 ∧ (decodeL N m QL cL zL).getD i 0 ≤ 1 ∧
      (0 < (decodeL N m QL cL zL).getD i 0 → fv m QL cL (fun j => (decodeL N m QL cL zL).getD j 0) i ≤ 0) ∧
      ((decodeL N m QL cL zL).getD i 0 < 1 → 0 ≤ fv m QL cL (fun j => (decodeL N m QL cL zL).getD j 0) i)) ∧
    (∀ i < m, 1 / 4 ≤ zL.getD i 0 → zL.getD i 0 ≤ 3 / 4 →
      0 < (decodeL N m QL cL zL).getD i 0 ∧ (decodeL N m QL cL zL).getD i 0 < 1) := by
  set ze : ℕ → ℚ := fun j => zL.getD j 0 with hze
  set vs := valsL m QL cL zL with hvs
  set τ := tau N (lev N vs) with hτ
  set R0 := sysR m τ (D0f QL cL) QL cL zL with hR0
  set k := R0.length with hk
  set s := gaussN k (m + 1) R0 m with hs
  set y := yOut s m ze with hy
  have hdecE : decodeL N m QL cL zL = (List.range m).map y := rfl
  have hdec : ∀ j < m, (decodeL N m QL cL zL).getD j 0 = y j := by
    intro j hj; rw [hdecE, getD_map_range, if_pos hj]
  have hfvy : ∀ i, fv m QL cL (fun j => (decodeL N m QL cL zL).getD j 0) i = fv m QL cL y i :=
    fv_congr m QL cL _ _ hdec

  have hentR : ∀ t c, (∃ z : ℤ, ent R0 t c = z) ∧ |ent R0 t c| ≤ 2 ^ N := by
    intro t c
    unfold ent
    by_cases ht : t < R0.length
    · rw [List.getD_eq_getElem _ _ ht]
      exact row_entry N m τ QL cL zL hQB hcB _ (List.getElem_mem ht) c
    · rw [List.getD_eq_default (l := R0) (d := []) (by omega)]
      exact ⟨⟨0, by simp⟩, by simp⟩
  set Zm : ℕ → ℕ → ℤ := fun t c => (ent R0 t c).num with hZm
  have hZ : ∀ t c, (Zm t c : ℚ) = ent R0 t c := by
    intro t c
    obtain ⟨z, hz⟩ := (hentR t c).1
    simp only [hZm, hz, Rat.num_intCast]
  have hZB : ∀ t c, |Zm t c| ≤ ((2 ^ N : ℕ) : ℤ) := by
    intro t c
    have h := (hentR t c).2
    rw [← hZ, ← Int.cast_abs] at h
    exact_mod_cast h
  have hI : Inv k (m + 1) (fun t c => (Zm t c : ℚ)) m s := by
    have h := inv_gauss k (m + 1) R0 m (by omega) m le_rfl
    rw [List.take_of_length_le (by simp)] at h
    have he : (fun t c => (Zm t c : ℚ)) = ent R0 := by funext t c; exact hZ t c
    rw [he]; exact h

  have hvl : vs.length ≤ 3 * N := by rw [hvs, valsL_length]; omega
  obtain ⟨hlev, hgap⟩ := lev_spec N vs hvl
  have hτ0 : 0 < τ := tau_pos N _
  have hτa : τ * 2 ^ aE N ≤ 1 := tau_le N _ hlev
  have hτ' : tau N (lev N vs + 1) = 2 ^ aE N * τ := tau_succ N _
  have hε : 0 < epsN N := by unfold epsN; positivity
  have hετ : 2 * epsN N ≤ τ := by rw [← tau_zero]; exact tau_mono N (Nat.zero_le _)
  have h1N : (1 : ℚ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)

  have hres : ∀ t < k, |resid Zm m ze t| ≤ ((2 ^ N : ℕ) : ℚ) * τ := by
    intro t ht
    rw [resid_row Zm R0 hZ, List.getD_eq_getElem _ _ ht]
    push_cast
    obtain ⟨i, hi, hri⟩ := (mem_sysR _ _ _ _ _ _ _).mp (List.getElem_mem ht)
    obtain ⟨hz0, hz1, -, -⟩ := hz i hi
    rcases (mem_rowsFor _ _ _ _ _ _ _ _).mp hri with ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩
    · rw [h, sum_eRow m i 0 ze hi, sub_zero, abs_of_nonneg hz0]; nlinarith
    · rw [h, sum_eRow m i 1 ze hi, abs_sub_comm, abs_of_nonneg (by linarith)]; nlinarith
    · rw [h, sum_mRow, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hDB hc.le (abs_nonneg _) (by positivity)

  obtain ⟨hC1, hC2⟩ := const_bound N m hmN
  set F : ℚ := (m.factorial : ℚ) * (((2 ^ N : ℕ) : ℚ)) ^ m with hF
  have hF0 : 0 ≤ F := by positivity
  have hC1q : ((2 ^ N : ℕ) : ℚ) * (1 + m * m * ((2 ^ N : ℕ) : ℚ) * F) * F < 2 ^ aE N := by
    rw [hF]; exact_mod_cast hC1
  have hC2q : (m : ℚ) * m * F * ((2 ^ N : ℕ) : ℚ) * ((2 ^ N : ℕ) : ℚ) < 2 ^ aE N := by
    rw [hF]; exact_mod_cast hC2
  have hδ : ((2 ^ N : ℕ) : ℚ) * τ * (1 + m * m * ((2 ^ N : ℕ) : ℚ) * F) * F < 1 := by
    have : ((2 ^ N : ℕ) : ℚ) * τ * (1 + m * m * ((2 ^ N : ℕ) : ℚ) * F) * F =
        τ * (((2 ^ N : ℕ) : ℚ) * (1 + m * m * ((2 ^ N : ℕ) : ℚ) * F) * F) := by ring
    rw [this]
    calc _ < τ * 2 ^ aE N := mul_lt_mul_of_pos_left hC1q hτ0
      _ ≤ 1 := hτa
  obtain ⟨hA, hDist⟩ := solver_spec Zm k m (2 ^ N) Nat.one_le_two_pow hZB s hI ze _ (by positivity) hres hδ

  have hrow : ∀ r ∈ R0, ∑ c ∈ range m, r.getD c 0 * y c - r.getD m 0 = 0 := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
    have := hA t ht
    rw [resid_row Zm R0 hZ, List.getD_eq_getElem _ _ ht] at this
    exact this
  have hmemR : ∀ i < m, ∀ r, r ∈ rowsFor m τ (D0f QL cL) QL cL zL i → r ∈ R0 :=
    fun i hi r hr => (mem_sysR _ _ _ _ _ _ _).mpr ⟨i, hi, hr⟩
  have e1 : ∀ i < m, ze i < τ → y i = 0 := by
    intro i hi h
    have := hrow _ (hmemR i hi _ ((mem_rowsFor _ _ _ _ _ _ _ _).mpr (Or.inl ⟨h, rfl⟩)))
    rw [sum_eRow m i 0 y hi] at this; linarith
  have e2 : ∀ i < m, 1 - ze i < τ → y i = 1 := by
    intro i hi h
    have := hrow _ (hmemR i hi _ ((mem_rowsFor _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨h, rfl⟩))))
    rw [sum_eRow m i 1 y hi] at this; linarith
  have e3 : ∀ i < m, |fv m QL cL ze i| < τ → fv m QL cL y i = 0 := by
    intro i hi h
    have := hrow _ (hmemR i hi _ ((mem_rowsFor _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨h, rfl⟩))))
    rw [sum_mRow] at this
    have hD0 : (D0f QL cL : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ D0f QL cL := by exact_mod_cast hD1
      linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hD0
    · exact h'

  set η : ℚ := m * F * (((2 ^ N : ℕ) : ℚ) * τ) with hη
  have hm1 : ∀ i < m, (1 : ℚ) ≤ m := fun i hi => by exact_mod_cast (show 1 ≤ m by omega)
  have hBq : ((2 ^ N : ℕ) : ℚ) = 2 ^ N := by push_cast; rfl
  have hηlt : ∀ i < m, η < 2 ^ aE N * τ := by
    intro i hi
    have h1 := hm1 i hi
    have h2 : (m : ℚ) * F * ((2 ^ N : ℕ) : ℚ) ≤ (m : ℚ) * m * F * ((2 ^ N : ℕ) : ℚ) * ((2 ^ N : ℕ) : ℚ) := by
      have hB1 : (1 : ℚ) ≤ ((2 ^ N : ℕ) : ℚ) := by rw [hBq]; exact h1N
      have h3 : (0 : ℚ) ≤ (m : ℚ) * F * ((2 ^ N : ℕ) : ℚ) := by positivity
      calc (m : ℚ) * F * ((2 ^ N : ℕ) : ℚ) = 1 * ((m : ℚ) * F * ((2 ^ N : ℕ) : ℚ)) * 1 := by ring
        _ ≤ (m : ℚ) * ((m : ℚ) * F * ((2 ^ N : ℕ) : ℚ)) * ((2 ^ N : ℕ) : ℚ) := by gcongr
        _ = _ := by ring
    have : η = (m : ℚ) * F * ((2 ^ N : ℕ) : ℚ) * τ := by rw [hη]; ring
    rw [this]
    calc (m : ℚ) * F * ((2 ^ N : ℕ) : ℚ) * τ ≤ ((m : ℚ) * m * F * ((2 ^ N : ℕ) : ℚ) * ((2 ^ N : ℕ) : ℚ)) * τ :=
          mul_le_mul_of_nonneg_right h2 hτ0.le
      _ < 2 ^ aE N * τ := mul_lt_mul_of_pos_right hC2q hτ0
  have hdev : ∀ i < m, |fv m QL cL y i - fv m QL cL ze i| < 2 ^ aE N * τ := by
    intro i hi
    have hs : fv m QL cL y i - fv m QL cL ze i = ∑ j ∈ range m, ent QL i j * (y j - ze j) := by
      unfold fv; rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hs]
    have hQ : ∀ j, |ent QL i j| ≤ 2 ^ N := by
      intro j
      have h1 : (1 : ℚ) ≤ D0f QL cL := by exact_mod_cast hD1
      have := hQB i j
      rw [abs_mul, abs_of_nonneg (by linarith)] at this
      nlinarith [abs_nonneg (ent QL i j)]
    calc |∑ j ∈ range m, ent QL i j * (y j - ze j)| ≤ ∑ j ∈ range m, |ent QL i j * (y j - ze j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range m, (2 ^ N : ℚ) * η := by
          apply Finset.sum_le_sum; intro j hj
          rw [abs_mul]
          exact mul_le_mul (hQ j) (hDist j (Finset.mem_range.mp hj)) (abs_nonneg _) (by positivity)
      _ = (m : ℚ) * m * F * ((2 ^ N : ℕ) : ℚ) * ((2 ^ N : ℕ) : ℚ) * τ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hη, hBq]; ring
      _ < 2 ^ aE N * τ := mul_lt_mul_of_pos_right hC2q hτ0

  have h8 : (8 : ℚ) ≤ 2 ^ aE N := by
    calc (8 : ℚ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ aE N := pow_le_pow_right₀ (by norm_num) (by unfold aE; nlinarith)
  have hτ8 : τ ≤ 1 / 8 := by nlinarith
  refine ⟨?_, ?_⟩
  swap
  · intro i hi hq1 hq3
    rw [hdec i hi]
    obtain ⟨mv1, mv2, -⟩ := mem_valsL m QL cL zL i hi
    have g1 := hgap _ mv1
    have g2 := hgap _ mv2
    rw [hτ'] at g1 g2
    change ze i < τ ∨ 2 ^ aE N * τ ≤ ze i at g1
    change 1 - ze i < τ ∨ 2 ^ aE N * τ ≤ 1 - ze i at g2
    change 1 / 4 ≤ ze i at hq1
    change ze i ≤ 3 / 4 at hq3
    have hd := abs_le.mp (hDist i hi)
    have hηi := hηlt i hi
    rcases g1 with h1 | h1
    · linarith
    rcases g2 with h2 | h2
    · linarith
    constructor <;> linarith
  intro i hi
  rw [hdec i hi, hfvy i]
  obtain ⟨hz0, hz1, hzp, hzn⟩ := hz i hi
  obtain ⟨mv1, mv2, mv3⟩ := mem_valsL m QL cL zL i hi
  have g1 := hgap _ mv1
  have g2 := hgap _ mv2
  have g3 := hgap _ mv3
  rw [hτ'] at g1 g2 g3
  change ze i < τ ∨ 2 ^ aE N * τ ≤ ze i at g1
  change 1 - ze i < τ ∨ 2 ^ aE N * τ ≤ 1 - ze i at g2
  change |fv m QL cL ze i| < τ ∨ 2 ^ aE N * τ ≤ |fv m QL cL ze i| at g3
  change 0 ≤ ze i at hz0
  change ze i ≤ 1 at hz1
  change 0 < ze i → fv m QL cL ze i ≤ epsN N at hzp
  change ze i < 1 → -epsN N ≤ fv m QL cL ze i at hzn
  have hd := abs_le.mp (hDist i hi)
  have hdv := abs_lt.mp (hdev i hi)
  have hηi := hηlt i hi
  have hττ : τ < 2 ^ aE N * τ := by
    have : (2 : ℚ) ≤ 2 ^ aE N := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ aE N := pow_le_pow_right₀ (by norm_num) (aE_pos N)
    nlinarith
  have hcube : 0 ≤ y i ∧ y i ≤ 1 := by
    rcases g1 with h1 | h1
    · rw [e1 i hi h1]; norm_num
    · rcases g2 with h2 | h2
      · rw [e2 i hi h2]; norm_num
      · constructor <;> linarith
  refine ⟨hcube.1, hcube.2, ?_, ?_⟩
  · intro hy0
    rcases g3 with h3 | h3
    · rw [e3 i hi h3]
    · by_cases hf : 0 ≤ fv m QL cL ze i
      · rw [abs_of_nonneg hf] at h3
        have hz00 : ze i = 0 := by
          by_contra hne
          have := hzp (lt_of_le_of_ne hz0 (Ne.symm hne)); linarith
        rw [e1 i hi (by rw [hz00]; exact hτ0)] at hy0; exact absurd hy0 (lt_irrefl 0)
      · push_neg at hf
        rw [abs_of_neg hf] at h3
        linarith
  · intro hy1
    rcases g3 with h3 | h3
    · rw [e3 i hi h3]
    · by_cases hf : 0 ≤ fv m QL cL ze i
      · rw [abs_of_nonneg hf] at h3
        linarith
      · push_neg at hf
        rw [abs_of_neg hf] at h3
        have hz11 : ze i = 1 := by
          by_contra hne
          have := hzn (lt_of_le_of_ne hz1 hne); linarith
        rw [e2 i hi (by rw [hz11]; simp [hτ0])] at hy1; exact absurd hy1 (lt_irrefl 1)

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
namespace NetworkEquilibriumCLS.LinearNash.KKTRound
open Finset

theorem le_two_pow_encNat (n : ℕ) : n ≤ 2 ^ (encNat n).length := by
  have h1 : n < 2 ^ n.size := Nat.lt_size_self n
  have h2 : n.size = n.bits.length := (Nat.size_eq_bits_len n).symm
  have h3 : n.bits.length ≤ (encNat n).length := by simp [encNat]
  calc n ≤ 2 ^ n.size := h1.le
    _ ≤ 2 ^ (encNat n).length := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem den_le (q : ℚ) : q.den ≤ 2 ^ (encRat q).length := by
  calc q.den ≤ 2 ^ (encNat q.den).length := le_two_pow_encNat _
    _ ≤ 2 ^ (encRat q).length := Nat.pow_le_pow_right (by norm_num) (by simp [encRat])

theorem num_le (q : ℚ) : q.num.natAbs ≤ 2 ^ (encRat q).length := by
  calc q.num.natAbs ≤ 2 ^ (encNat q.num.natAbs).length := le_two_pow_encNat _
    _ ≤ 2 ^ (encRat q).length := Nat.pow_le_pow_right (by norm_num) (by simp [encRat, encInt]; omega)

def encSum (L : List ℚ) : ℕ := (L.map (fun q => (encRat q).length)).sum

theorem prod_den_le (L : List ℚ) : (L.map Rat.den).prod ≤ 2 ^ encSum L := by
  induction L with
  | nil => simp [encSum]
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, encSum, List.sum_cons, pow_add] at ih ⊢
    exact Nat.mul_le_mul (den_le a) ih

theorem prod_den_mul_le (L : List ℚ) (q : ℚ) (hq : q ∈ L) :
    ((L.map Rat.den).prod : ℚ) * |q| ≤ 2 ^ encSum L := by
  induction L with
  | nil => simp at hq
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, encSum, List.sum_cons, pow_add, Nat.cast_mul] at ih ⊢
    rcases List.mem_cons.mp hq with rfl | h
    · have e : (q.den : ℚ) * |q| = q.num.natAbs := by
        have h1 : (q.den : ℚ) * q = q.num := by
          have := Rat.mul_den_eq_num q; linarith
        have : (q.den : ℚ) * |q| = |(q.den : ℚ) * q| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ q.den)]
        rw [this, h1]; simp
      have h2 : ((q.num.natAbs : ℕ) : ℚ) ≤ 2 ^ (encRat q).length := by exact_mod_cast num_le q
      have h3 : (((L.map Rat.den).prod : ℕ) : ℚ) ≤ 2 ^ (L.map (fun q => (encRat q).length)).sum := by
        exact_mod_cast prod_den_le L
      calc (q.den : ℚ) * ((L.map Rat.den).prod : ℕ) * |q| = ((q.den : ℚ) * |q|) * ((L.map Rat.den).prod : ℕ) := by ring
        _ ≤ 2 ^ (encRat q).length * 2 ^ (L.map (fun q => (encRat q).length)).sum := by
            rw [e]; exact mul_le_mul h2 h3 (by positivity) (by positivity)
    · have h2 : (a.den : ℚ) ≤ 2 ^ (encRat a).length := by exact_mod_cast den_le a
      have := ih h
      calc (a.den : ℚ) * ((L.map Rat.den).prod : ℕ) * |q| = (a.den : ℚ) * (((L.map Rat.den).prod : ℕ) * |q|) := by ring
        _ ≤ 2 ^ (encRat a).length * 2 ^ (L.map (fun q => (encRat q).length)).sum :=
            mul_le_mul h2 this (by positivity) (by positivity)

theorem encSum_append (L L' : List ℚ) : encSum (L ++ L') = encSum L + encSum L' := by
  simp [encSum]

theorem encSum_le_encList (L : List ℚ) : encSum L ≤ (encList encRat L).length := by
  simp [encSum, encList, List.length_flatMap]

theorem encSum_flatten (R : List (List ℚ)) : encSum R.flatten ≤ (encList (encList encRat) R).length := by
  have : encSum R.flatten ≤ (R.flatMap (encList encRat)).length := by
    induction R with
    | nil => simp [encSum]
    | cons a R ih =>
      simp only [List.flatten_cons, encSum_append, List.flatMap_cons, List.length_append]
      have := encSum_le_encList a
      omega
  calc encSum R.flatten ≤ (R.flatMap (encList encRat)).length := this
    _ ≤ _ := by simp [encList]

theorem length_le_encSum (L : List ℚ) : L.length ≤ encSum L := by
  induction L with
  | nil => simp [encSum]
  | cons a L ih =>
    simp only [encSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have : 1 ≤ (encRat a).length := by simp [encRat, encInt]
    omega

theorem encQ_bound {m : ℕ} (p : Quadratic m) :
    encSum ((qRows p).flatten ++ qLin p) ≤ (encQuadratic p).length ∧ m ≤ (encQuadratic p).length := by
  have h1 := encSum_flatten (qRows p)
  have h2 := encSum_le_encList (qLin p)
  have h3 := length_le_encSum (qLin p)
  have hl : (qLin p).length = m := by simp [qLin]
  have hE : (encQuadratic p).length = (encNat m).length + (encList (encList encRat) (qRows p)).length +
      (encList encRat (qLin p)).length := by
    simp [encQuadratic, encVector, qRows, qLin, List.length_append]; omega
  rw [encSum_append]
  constructor <;> omega

theorem ent_qRows {m : ℕ} (p : Quadratic m) (i j : Fin m) : ent (qRows p) i j = p.Q i j := by
  simp [ent, qRows, List.getD_eq_getElem?_getD]

theorem lin_qLin {m : ℕ} (p : Quadratic m) (i : Fin m) : (qLin p).getD i 0 = p.c i := by
  simp [qLin, List.getD_eq_getElem?_getD]

theorem fv_eq {m : ℕ} (p : Quadratic m) (w : ℕ → ℚ) (i : Fin m) :
    ((fv m (qRows p) (qLin p) w i : ℚ) : ℝ) = sourceGradient p (fun j => (w j : ℝ)) i := by
  unfold fv sourceGradient
  rw [lin_qLin]
  push_cast
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => (ent (qRows p) i j : ℝ) * (w j : ℝ)) m]
  apply Finset.sum_congr rfl
  intro j _
  rw [ent_qRows]

end NetworkEquilibriumCLS.LinearNash.KKTRound

end

section
set_option autoImplicit false
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.KKTRound

theorem solution : ∀ (m : ℕ), 0 < m → ∀ (p : Quadratic m) (z : Fin m → ℚ),
    ApproxQuadraticKKT p (roundEps (encQuadratic p) : ℝ) (fun i => (z i : ℝ)) →
    (roundDecode p (List.ofFn z)).length = m ∧
    QuadraticKKT p (fun i => ((roundDecode p (List.ofFn z)).getD i 0 : ℝ)) ∧
    ∀ i : Fin m, 1 / 4 ≤ z i → z i ≤ 3 / 4 →
      0 < (roundDecode p (List.ofFn z)).getD i 0 ∧ (roundDecode p (List.ofFn z)).getD i 0 < 1 := by
  intro m _ p z hA
  obtain ⟨_, hcube, hsig⟩ := hA
  set N := (encQuadratic p).length with hN
  obtain ⟨hS, hmN⟩ := encQ_bound p
  have hlen : (roundDecode p (List.ofFn z)).length = m := by simp [roundDecode, decodeL]
  refine ⟨hlen, ?_⟩
  have hzL : ∀ j (hj : j < m), (List.ofFn z).getD j 0 = z ⟨j, hj⟩ := by
    intro j hj; simp [List.getD_eq_getElem?_getD, hj]
  have hzfun : (fun j : Fin m => (((List.ofFn z).getD j 0 : ℚ) : ℝ)) = fun j => (z j : ℝ) := by
    funext j; rw [hzL j j.2]
  have hD0 : D0f (qRows p) (qLin p) ≤ 2 ^ N :=
    (prod_den_le _).trans (Nat.pow_le_pow_right (by norm_num) hS)
  have hD1 : 1 ≤ D0f (qRows p) (qLin p) := by
    unfold D0f; apply Nat.one_le_iff_ne_zero.mpr; apply Nat.pos_iff_ne_zero.mp; apply List.prod_pos; intro a ha; obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha; exact q.den_pos
  have hmem : ∀ q, q ∈ (qRows p).flatten ++ qLin p ∨ q = 0 → |(D0f (qRows p) (qLin p) : ℚ) * q| ≤ 2 ^ N := by
    intro q hq
    rcases hq with hq | hq
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (D0f (qRows p) (qLin p) : ℚ) * |q| ≤ 2 ^ encSum ((qRows p).flatten ++ qLin p) := prod_den_mul_le _ q hq
        _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hS
    · rw [hq]; simp
  have hQB : ∀ i c, |(D0f (qRows p) (qLin p) : ℚ) * ent (qRows p) i c| ≤ 2 ^ N := by
    intro i c
    apply hmem
    rcases ent_mem_or_zero (qRows p) i c with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr h
  have hcB : ∀ i, |(D0f (qRows p) (qLin p) : ℚ) * (qLin p).getD i 0| ≤ 2 ^ N := by
    intro i
    apply hmem
    rcases getD_mem_or_zero (qLin p) i with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr h
  have hDB : (D0f (qRows p) (qLin p) : ℚ) ≤ 2 ^ N := by exact_mod_cast hD0
  have hz : ∀ i < m, 0 ≤ (List.ofFn z).getD i 0 ∧ (List.ofFn z).getD i 0 ≤ 1 ∧
      (0 < (List.ofFn z).getD i 0 → fv m (qRows p) (qLin p) (fun j => (List.ofFn z).getD j 0) i ≤ epsN N) ∧
      ((List.ofFn z).getD i 0 < 1 → -epsN N ≤ fv m (qRows p) (qLin p) (fun j => (List.ofFn z).getD j 0) i) := by
    intro i hi
    have hf := fv_eq p (fun j => (List.ofFn z).getD j 0) ⟨i, hi⟩
    rw [hzfun] at hf
    rw [hzL i hi]
    have hc := hcube ⟨i, hi⟩
    obtain ⟨hs1, hs2⟩ := hsig ⟨i, hi⟩
    dsimp only at hc hs1 hs2
    have hε : ((roundEps (encQuadratic p) : ℚ) : ℝ) = ((epsN N : ℚ) : ℝ) := rfl
    refine ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2, fun h => ?_, fun h => ?_⟩
    · have := hs1 (by exact_mod_cast h)
      rw [← hf, hε] at this; exact_mod_cast this
    · have := hs2 (by exact_mod_cast h)
      rw [← hf, hε] at this; exact_mod_cast this
  obtain ⟨key, keyI⟩ := decodeL_kkt N m (qRows p) (qLin p) (List.ofFn z) hmN hD1 hQB hcB hDB hz
  have hRD : roundDecode p (List.ofFn z) = decodeL N m (qRows p) (qLin p) (List.ofFn z) := rfl
  rw [hRD]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i h1 h3 => ?_⟩
  rotate_left 2
  · rw [← hzL i i.2] at h1 h3
    exact keyI i i.2 h1 h3
  · obtain ⟨h1, h2, -, -⟩ := key i i.2
    dsimp only
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · obtain ⟨-, -, h3, h4⟩ := key i i.2
    have hf := fv_eq p (fun j => (decodeL N m (qRows p) (qLin p) (List.ofFn z)).getD j 0) i
    refine ⟨fun h => ?_, fun h => ?_⟩
    all_goals dsimp only at h
    · have := h3 (by exact_mod_cast h)
      change sourceGradient p (fun j => (((decodeL N m (qRows p) (qLin p) (List.ofFn z)).getD j 0 : ℚ) : ℝ)) i ≤ 0
      rw [← hf]; exact_mod_cast this
    · have := h4 (by exact_mod_cast h)
      change -0 ≤ sourceGradient p (fun j => (((decodeL N m (qRows p) (qLin p) (List.ofFn z)).getD j 0 : ℚ) : ℝ)) i
      rw [← hf, neg_zero]; exact_mod_cast this

end

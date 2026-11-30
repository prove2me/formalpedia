-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:23:01.732264+00:00
-- url     : https://prove2.me/submissions/0bb1ce4a-753f-4e00-ad36-9bdbe2697eee

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Theorems.hex_fb.hex_a8.Thm_RecoveryStorage3SUM_Adaptive_pass_rate
import Theorems.hex_25.hex_e6.Thm_RecoveryStorage3SUM_Adaptive_lemma_4_6
import Theorems.hex_f3.hex_e5.Thm_RecoveryStorage3SUM_Adaptive_isolation_prob
import Theorems.hex_b2.hex_3f.Thm_RecoveryStorage3SUM_Adaptive_clean_prob
import Theorems.hex_8d.hex_f0.Thm_RecoveryStorage3SUM_Adaptive_recover_of_good

set_option autoImplicit false

namespace RS3_U410
open RecoveryStorage3SUM.Adaptive
open MeasureTheory

lemma u_mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma u_part_subset {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

lemma u_residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

lemma u_mem_partPairs_iff {X B : Finset ℤ} (a b : ℤ) :
    (a, b) ∈ partPairs X B ↔ a ∈ X ∧ b ∈ B := by
  unfold partPairs
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

lemma u_length_partPairs (X B : Finset ℤ) : (partPairs X B).length = X.card * B.card := by
  unfold partPairs
  rw [List.length_flatMap]
  simp only [List.length_map, Finset.length_sort]
  rw [List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul]

lemma u_disc {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (c : ℤ) (hp : 0 < run.p)
    (hsize : ∀ k i, (part (run.π k) i).card * B.card ≤ 2 * run.p)
    (hinv : ∀ k i, CorrectInverter (2 * run.p) (paddedMap (part (run.π k) i) B R run.p) (inv k i))
    (hiso : ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (run.π k) i ∧
        ∀ ab' ∈ unmarkedClass A B R run.p (residue run.p c), ab'.1 ∈ part (run.π k) i → ab'.1 = ab.1) :
    ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c),
      ab.1 ∈ discovered B R run inv (residue run.p c) := by
  classical
  set r := residue run.p c with hrdef
  have hr : r < run.p := u_residue_lt run.p hp c
  set M := unmarkedClass A B R run.p r with hMdef
  intro ab hab
  obtain ⟨k, i, hai, hisol⟩ := hiso ab hab
  have habM := hab
  simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product] at habM
  obtain ⟨⟨_, hbB⟩, hres, hunm⟩ := habM
  set X := part (run.π k) i with hX
  have hmemP : (ab.1, ab.2) ∈ partPairs X B := (u_mem_partPairs_iff _ _).2 ⟨hai, hbB⟩
  obtain ⟨x₀, hx₀, hget⟩ := List.getElem_of_mem hmemP
  have hx₀2 : x₀ < 2 * run.p := by
    have h1 := u_length_partPairs X B
    have h2 : X.card * B.card ≤ 2 * run.p := hsize k i
    omega
  have hG₀ : paddedMap X B R run.p x₀ = r := by
    unfold paddedMap
    rw [List.getElem?_eq_getElem hx₀, hget]
    simp [hunm, hres]
  have hI := hinv k i r (by omega)
  unfold InvertsAt at hI
  revert hI
  rcases hq : inv k i r with _ | x
  · intro hI; exact absurd hG₀ (hI x₀ hx₀2)
  · intro hI
    obtain ⟨_, hGx⟩ := hI
    have hcase : ∃ ab', (partPairs X B)[x]? = some ab' ∧ ab'.1 + ab'.2 ∉ markedSet R B ∧
        residue run.p (ab'.1 + ab'.2) = r := by
      unfold paddedMap at hGx
      revert hGx
      rcases hpp : (partPairs X B)[x]? with _ | ab'
      · intro h; simp only at h; omega
      · intro h
        simp only at h
        split_ifs at h with hm
        · omega
        · exact ⟨ab', rfl, hm, h⟩
    obtain ⟨ab', hpp, hm', hres'⟩ := hcase
    have hab'mem : ab' ∈ partPairs X B := List.mem_of_getElem? hpp
    obtain ⟨h1, h2⟩ := u_mem_partPairs hab'mem
    have hab'M : ab' ∈ M := by
      simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨u_part_subset _ _ h1, h2⟩, hres', hm'⟩
    have heq : ab'.1 = ab.1 := hisol ab' hab'M h1
    unfold discovered
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨k, i, ?_⟩
    rw [hq]
    simp only
    have hG' : paddedMap (part (run.π k) i) B R run.p x = r := hGx
    rw [if_pos hG']
    rw [show (partPairs (part (run.π k) i) B)[x]? = some ab' from hpp]
    simp [heq]

lemma u_padded_selfmap (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) :
    IsSelfMap (2 * p) (paddedMap X B R p) := by
  intro x _
  unfold paddedMap
  have h1 : x % p < p := Nat.mod_lt _ hp
  split
  · split_ifs
    all_goals first
      | omega
      | exact lt_of_lt_of_le (u_residue_lt p hp _) (by omega : p ≤ 2 * p)
  · omega

section CL
open Classical

lemma unifProb_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ unifProb S E := by
  unfold unifProb; positivity

lemma unifProb_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    unifProb S E ≤ unifProb S F := by
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩)

lemma unifProb_union {α ι : Type*} (S : Finset α) (T : Finset ι) (E : ι → α → Prop) :
    unifProb S (fun x => ∃ i ∈ T, E i x) ≤ ∑ i ∈ T, unifProb S (E i) := by
  unfold unifProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := T.biUnion (fun i => S.filter (E i))) ?_)) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨hxS, i, hi, he⟩ := hx
    exact ⟨i, hi, hxS, he⟩
  · exact_mod_cast Finset.card_biUnion_le

lemma unifProb_sub {α : Type*} (S T : Finset α) (hST : S ⊆ T) (E : α → Prop) (c : ℝ)
    (hT : (T.card : ℝ) ≤ c * S.card) (hS : S.Nonempty) : unifProb S E ≤ c * unifProb T E := by
  unfold unifProb
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0:ℝ) < T.card := by exact_mod_cast (hS.mono hST).card_pos
  have h1 : ((S.filter E).card : ℝ) ≤ (T.filter E).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hST)
  have h0 : (0:ℝ) ≤ ((T.filter E).card : ℝ) / T.card := by positivity
  rw [div_le_iff₀ hSpos]
  calc ((S.filter E).card : ℝ) ≤ (T.filter E).card := h1
    _ = ((T.filter E).card / T.card) * T.card := by field_simp
    _ ≤ ((T.filter E).card / T.card) * (c * S.card) := mul_le_mul_of_nonneg_left hT h0
    _ = c * ((T.filter E).card / T.card) * S.card := by ring

lemma unifProb_prod_fst {α β : Type*} (s : Finset α) (t : Finset β) (P : α → Prop)
    (ht : t.Nonempty) : unifProb (s ×ˢ t) (fun x => P x.1) = unifProb s P := by
  unfold unifProb
  have hc : ((s ×ˢ t).filter fun x => P x.1).card = (s.filter P).card * t.card := by
    rw [← Finset.card_product]; congr 1; ext x; simp [and_assoc, and_comm, and_left_comm]
  rw [hc, Finset.card_product]
  have : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  push_cast
  rw [mul_div_mul_right _ _ this.ne']

/-- Probability that an accepted attempt is not clean for `c`. -/
lemma accepted_notclean (H κ : ℕ) (δ : ℝ) (cK : ℕ) (C : ℝ) (A B R : Finset ℤ) (c : ℤ)
    (hne : (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).Nonempty)
    (hcard : ((attemptSpace A δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) ≤
        2 * ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).card : ℝ))
    (hcl : unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) ≤ C) :
    unifProb (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ))
      (fun x => ¬ CleanFor B R x.1 c) ≤ 2 * C := by
  have hsub : passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ) ⊆
      attemptSpace A δ (logCount cK A.card) (numParts A.card δ) := by
    unfold passingAttempts; exact Finset.filter_subset _ _
  have h1 := unifProb_sub _ _ hsub (fun x => ¬ CleanFor B R x.1 c) 2 hcard hne
  have htne : (partitionsSpace A (logCount cK A.card) (numParts A.card δ)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hx' := hsub hx
    unfold attemptSpace at hx'
    exact ⟨x.2, (Finset.mem_product.1 hx').2⟩
  have h2 : unifProb (attemptSpace A δ (logCount cK A.card) (numParts A.card δ))
      (fun x => ¬ CleanFor B R x.1 c) = unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) := by
    unfold attemptSpace
    exact unifProb_prod_fst _ _ (fun p => ¬ CleanFor B R p c) htne
  rw [h2] at h1
  linarith

lemma exists_large (C D : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    1 ≤ Real.log n ∧ 8 * C / Real.log n ^ 2 ≤ Real.exp (-(2 * D)) := by
  set K₀ : ℝ := max 1 (8 * C * Real.exp (2 * D)) with hK₀
  refine ⟨⌈Real.exp K₀⌉₊, fun n hn => ?_⟩
  have hn' : Real.exp K₀ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hlog : K₀ ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos K₀) hn'
    rwa [Real.log_exp] at this
  have h1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlog
  refine ⟨h1, ?_⟩
  have hl2 : Real.log n ≤ Real.log n ^ 2 := by nlinarith
  have hpos : 0 < Real.log n ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hE : 8 * C ≤ Real.exp (-(2 * D)) * Real.log n := by
    have h3 : 8 * C * Real.exp (2 * D) ≤ Real.log n := le_trans (le_max_right _ _) hlog
    have h4 : Real.exp (-(2 * D)) * Real.exp (2 * D) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-(2 * D)) := Real.exp_pos _
    calc 8 * C = 8 * C * Real.exp (2 * D) * Real.exp (-(2 * D)) := by
          rw [mul_assoc (8 * C), mul_comm (Real.exp (2 * D)), h4, mul_one]
      _ ≤ Real.log n * Real.exp (-(2 * D)) := mul_le_mul_of_nonneg_right h3 h5.le
      _ = Real.exp (-(2 * D)) * Real.log n := by ring
  calc 8 * C ≤ Real.exp (-(2 * D)) * Real.log n := hE
    _ ≤ Real.exp (-(2 * D)) * Real.log n ^ 2 :=
        mul_le_mul_of_nonneg_left hl2 (Real.exp_pos _).le

/-- `x^k ≤ n^{-D}` when `x ≤ exp(-2D)` and `2k ≥ log n`. -/
lemma pow_le_rpow (x D : ℝ) (k n : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp (-(2 * D))) (hD : 0 ≤ D)
    (hn : 1 ≤ n) (hk : Real.log n ≤ 2 * k) : x ^ k ≤ (n : ℝ) ^ (-D) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hnpos]
  calc x ^ k ≤ Real.exp (-(2 * D)) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = Real.exp (-(2 * D) * k) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log n * -D) := by
        apply Real.exp_le_exp.2
        nlinarith

lemma unifProb_sub' {α : Type*} (S T : Finset α) (hST : S ⊆ T) (E : α → Prop) (c : ℝ) (hc : 0 ≤ c)
    (hT : (T.card : ℝ) ≤ c * S.card) : unifProb S E ≤ c * unifProb T E := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp only [unifProb, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg hc (unifProb_nonneg _ _)
  · exact unifProb_sub S T hST E c hT hS

lemma unifProb_false {α : Type*} (S : Finset α) (E : α → Prop) (h : ∀ x ∈ S, ¬ E x) :
    unifProb S E = 0 := by
  unfold unifProb
  rw [Finset.filter_eq_empty_iff.2 h]
  simp

lemma unifProb_or {α : Type*} (S : Finset α) (E F : α → Prop) :
    unifProb S (fun x => E x ∨ F x) ≤ unifProb S E + unifProb S F := by
  unfold unifProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := S.filter E ∪ S.filter F) ?_)) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  · exact_mod_cast Finset.card_union_le _ _

lemma unifProb_prod_le {α β : Type*} (s : Finset α) (t : Finset β) (E : α → β → Prop) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a ∈ s, unifProb t (E a) ≤ ε) :
    unifProb (s ×ˢ t) (fun x => E x.1 x.2) ≤ ε := by
  rcases t.eq_empty_or_nonempty with ht | ht
  · subst ht; simp [unifProb, hε]
  have htpos : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hcard : ((s ×ˢ t).filter fun x => E x.1 x.2).card = ∑ a ∈ s, (t.filter (E a)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hle : ∀ a ∈ s, ((t.filter (E a)).card : ℝ) ≤ ε * t.card := by
    intro a ha
    have := h a ha
    unfold unifProb at this
    rwa [div_le_iff₀ htpos] at this
  unfold unifProb
  rw [hcard, Finset.card_product]
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs; simp [hε]
  have hspos : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ (by positivity)]
  push_cast
  calc (∑ a ∈ s, ((t.filter (E a)).card : ℝ)) ≤ ∑ _a ∈ s, ε * t.card := Finset.sum_le_sum hle
    _ = ε * (s.card * t.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma unifAvg_le {α : Type*} (S : Finset α) (f : α → ℝ) (bad : α → Prop) (a : ℝ) (ha : 0 ≤ a)
    (h1 : ∀ x ∈ S, f x ≤ 1 + a) (h2 : ∀ x ∈ S, ¬ bad x → f x ≤ a) :
    unifAvg S f ≤ unifProb S bad + a := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp [unifAvg, unifProb, ha]
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold unifAvg unifProb
  rw [← Finset.sum_filter_add_sum_filter_not S bad f]
  have hA : ∑ x ∈ S.filter bad, f x ≤ (S.filter bad).card * (1 + a) := by
    have := Finset.sum_le_sum (s := S.filter bad) (g := fun _ => 1 + a)
      (fun x hx => h1 x (Finset.mem_filter.1 hx).1)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hB : ∑ x ∈ S.filter (fun x => ¬ bad x), f x ≤ (S.filter (fun x => ¬ bad x)).card * a := by
    have := Finset.sum_le_sum (s := S.filter (fun x => ¬ bad x)) (g := fun _ => a)
      (fun x hx => h2 x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hc := Finset.card_filter_add_card_filter_not (s := S) bad
  have hc' : ((S.filter bad).card : ℝ) + (S.filter (fun x => ¬ bad x)).card = S.card := by
    exact_mod_cast hc
  have hid : ((S.filter bad).card : ℝ) * (1 + a) + (S.filter (fun x => ¬ bad x)).card * a =
      (S.filter bad).card + a * S.card := by rw [← hc']; ring
  rw [div_le_iff₀ hSpos, add_mul, div_mul_cancel₀ _ hSpos.ne']
  linarith

/-- If `P(¬E)`, bounded through `F`, is at most `1/2`, then `E` keeps half of `P`. -/
lemma card_half {α : Type*} (P : Finset α) (E : α → Prop) [DecidablePred E] (F : α → Prop)
    (hF : ∀ x ∈ P, ¬ E x → F x) (h : unifProb P F ≤ 1 / 2) :
    (P.card : ℝ) ≤ 2 * (P.filter E).card := by
  have h1 : P.card ≤ (P.filter E).card + (P.filter F).card := by
    refine le_trans (Finset.card_le_card (t := P.filter E ∪ P.filter F) ?_) (Finset.card_union_le _ _)
    intro x hx
    by_cases hE : E x
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hE⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hF x hx hE⟩)
  rcases P.eq_empty_or_nonempty with hP | hP
  · subst hP; simp
  have hPpos : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  have h2 : ((P.filter F).card : ℝ) ≤ P.card / 2 := by
    unfold unifProb at h
    rw [div_le_iff₀ hPpos] at h
    linarith
  have h1' : (P.card : ℝ) ≤ (P.filter E).card + (P.filter F).card := by exact_mod_cast h1
  linarith

lemma inv_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (build : ι → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hlaw : InverterLaw μ build η)
    (N : ι → ℕ) (f : ι → ℕ → ℕ) (hf : ∀ i, IsSelfMap (N i) (f i)) :
    μ.real {ω | ∃ i, ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} ≤
      (Fintype.card ι : ℝ) * η := by
  have hset : {ω | ∃ i, ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} =
      ⋃ i, {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} := by
    ext ω; simp
  rw [hset]
  refine le_trans (measureReal_iUnion_fintype_le _) ?_
  have : ∀ i, μ.real {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} ≤ η := fun i =>
    ENNReal.toReal_le_of_le_ofReal hη (hlaw i (N i) (f i) (hf i))
  calc ∑ i, μ.real {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)}
        ≤ ∑ _i : ι, η := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]

lemma run_inv_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ)
    (build : Fin K × Fin L → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hlaw : InverterLaw μ build η) (x : ℕ × (Fin K → A → Fin L)) (hp : 0 < x.1) :
    μ.real {ω | ¬ ∀ k i, CorrectInverter (2 * x.1) (paddedMap (part (x.2 k) i) B R x.1)
      (runInverters B R build (toRun x) ω k i)} ≤ (K : ℝ) * L * η := by
  have h := inv_union μ build η hη hlaw (fun _ => 2 * x.1)
    (fun ki => paddedMap (part (x.2 ki.1) ki.2) B R x.1)
    (fun _ => u_padded_selfmap _ _ _ _ hp)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  push Not at hω
  obtain ⟨k, i, hki⟩ := hω
  exact ⟨(k, i), hki⟩

lemma exists_large1 (C D : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    1 ≤ Real.log n ∧ C / Real.log n ≤ Real.exp (-(2 * D)) := by
  set K₀ : ℝ := max 1 (C * Real.exp (2 * D)) with hK₀
  refine ⟨⌈Real.exp K₀⌉₊, fun n hn => ?_⟩
  have hn' : Real.exp K₀ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hlog : K₀ ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos K₀) hn'
    rwa [Real.log_exp] at this
  have h1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlog
  refine ⟨h1, ?_⟩
  have hpos : 0 < Real.log n := by linarith
  rw [div_le_iff₀ hpos]
  have h3 : C * Real.exp (2 * D) ≤ Real.log n := le_trans (le_max_right _ _) hlog
  have h4 : Real.exp (-(2 * D)) * Real.exp (2 * D) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-(2 * D)) := Real.exp_pos _
  calc C = C * Real.exp (2 * D) * Real.exp (-(2 * D)) := by
        rw [mul_assoc C, mul_comm (Real.exp (2 * D)), h4, mul_one]
    _ ≤ Real.log n * Real.exp (-(2 * D)) := mul_le_mul_of_nonneg_right h3 h5.le
    _ = Real.exp (-(2 * D)) * Real.log n := by ring

lemma log_ge_one (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma tau_ge_one (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ₀ : 0 ≤ δ) : 1 ≤ heavyThreshold n δ := by
  unfold heavyThreshold
  have h1 : 1 ≤ (n:ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hδ₀
  have h2 := log_ge_one n hn
  have h3 : 1 ≤ Real.log n ^ 2 := one_le_pow₀ h2
  nlinarith

lemma tau_le (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ₁ : δ < 1) : heavyThreshold n δ ≤ (n:ℝ) ^ 3 := by
  unfold heavyThreshold
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : (n:ℝ) ^ δ ≤ n := by
    calc (n:ℝ) ^ δ ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hδ₁.le
      _ = n := Real.rpow_one _
  have h2 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < n); linarith
  have h3 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h4 : 0 ≤ (n:ℝ) ^ δ := by positivity
  have h5 : Real.log n ^ 2 ≤ (n:ℝ) ^ 2 := pow_le_pow_left₀ h3 h2 2
  calc (n:ℝ) ^ δ * Real.log n ^ 2 ≤ n * (n:ℝ) ^ 2 := mul_le_mul h1 h5 (by positivity) (by linarith)
    _ = (n:ℝ) ^ 3 := by ring

lemma att_facts (A : Finset ℤ) (δ : ℝ) (K L : ℕ) (x : ℕ × (Fin K → A → Fin L))
    (hx : x ∈ attemptSpace A δ K L) :
    primeLow A.card δ ≤ x.1 ∧ Nat.Prime x.1 ∧ ∀ k, IsBalanced (x.2 k) := by
  unfold attemptSpace primeSpace partitionsSpace balancedSpace at hx
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, Fintype.mem_piFinset,
    Finset.mem_univ, true_and] at hx
  exact ⟨hx.1.1.1, hx.1.2, hx.2⟩

lemma part_size (A B : Finset ℤ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hn : 3 ≤ A.card)
    (hB : B.card = A.card) (p : ℕ) (hp : primeLow A.card δ ≤ p)
    (π : A → Fin (numParts A.card δ)) (hπ : IsBalanced π) (i : Fin (numParts A.card δ)) :
    (part π i).card * B.card ≤ 2 * p := by
  have hτ := tau_ge_one A.card hn δ hδ₀
  have hL6 : 6 * heavyThreshold A.card δ ≤ (numParts A.card δ : ℝ) := Nat.le_ceil _
  have hLpos : (0:ℝ) < numParts A.card δ := by linarith
  have hpart : (part π i).card ≤ (A.card + numParts A.card δ - 1) / numParts A.card δ := (hπ i).2
  have hn0 : (0:ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have hpartR : ((part π i).card : ℝ) ≤ A.card / numParts A.card δ + 1 := by
    calc ((part π i).card : ℝ)
        ≤ (((A.card + numParts A.card δ - 1) / numParts A.card δ : ℕ) : ℝ) := by
          exact_mod_cast hpart
      _ ≤ ((A.card + numParts A.card δ - 1 : ℕ) : ℝ) / numParts A.card δ := Nat.cast_div_le
      _ ≤ ((A.card : ℝ) + numParts A.card δ) / numParts A.card δ := by
          gcongr
          have : A.card + numParts A.card δ - 1 ≤ A.card + numParts A.card δ := Nat.sub_le _ _
          exact_mod_cast this
      _ = A.card / numParts A.card δ + 1 := by field_simp
  have hnδ : (A.card:ℝ) ^ δ ≤ 6 * heavyThreshold A.card δ := by
    unfold heavyThreshold
    have := log_ge_one A.card hn
    have h0 : 0 ≤ (A.card:ℝ) ^ δ := by positivity
    have h3 : 1 ≤ Real.log A.card ^ 2 := one_le_pow₀ this
    nlinarith
  have hnpow : (0:ℝ) < (A.card:ℝ) ^ δ := by positivity
  have h2δ : (A.card:ℝ) ^ (2:ℝ) / (A.card:ℝ) ^ δ = (A.card:ℝ) ^ (2 - δ) := by
    rw [Real.rpow_sub hn0]
  have hn2 : (A.card:ℝ) ^ (2:ℝ) = A.card * A.card := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  have hfirst : (A.card:ℝ) * A.card / numParts A.card δ ≤ (A.card:ℝ) ^ (2 - δ) := by
    rw [← h2δ, hn2]
    exact div_le_div_of_nonneg_left (by positivity) hnpow (by linarith)
  have hn1 : (1:ℝ) ≤ A.card := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hsecond : (A.card:ℝ) ≤ (A.card:ℝ) ^ (2 - δ) := by
    calc (A.card:ℝ) = (A.card:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (A.card:ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hlog3 : 1 ≤ Real.log A.card ^ 3 := one_le_pow₀ (log_ge_one A.card hn)
  have hpl : (A.card:ℝ) ^ (2 - δ) * Real.log A.card ^ 3 ≤ primeLow A.card δ := Nat.le_ceil _
  have hpR : (primeLow A.card δ : ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : (0:ℝ) ≤ (A.card:ℝ) ^ (2 - δ) := by positivity
  have hgoal : ((part π i).card : ℝ) * (B.card : ℝ) ≤ 2 * p := by
    rw [hB]
    calc ((part π i).card : ℝ) * A.card ≤ (A.card / numParts A.card δ + 1) * A.card :=
          mul_le_mul_of_nonneg_right hpartR hn0.le
      _ = A.card * A.card / numParts A.card δ + A.card := by ring
      _ ≤ (A.card:ℝ) ^ (2 - δ) + (A.card:ℝ) ^ (2 - δ) := add_le_add hfirst hsecond
      _ ≤ 2 * ((A.card:ℝ) ^ (2 - δ) * Real.log A.card ^ 3) := by nlinarith
      _ ≤ 2 * p := by linarith
  exact_mod_cast hgoal

noncomputable def Fset (A B R : Finset ℤ) (p : ℕ) (c : ℤ) : Finset A :=
  A.attach.filter fun a => ∃ b, (a.1, b) ∈ unmarkedClass A B R p (residue p c)

def Iso {K L : ℕ} (A B R : Finset ℤ) (p : ℕ) (c : ℤ) (πs : Fin K → A → Fin L) : Prop :=
  ∀ a ∈ Fset A B R p c, ∃ k : Fin K, ∀ a' ∈ Fset A B R p c, a' ≠ a → πs k a' ≠ πs k a

lemma Fset_card (A B R : Finset ℤ) (p : ℕ) (c : ℤ) :
    (Fset A B R p c).card ≤ (unmarkedClass A B R p (residue p c)).card := by
  calc (Fset A B R p c).card = ((Fset A B R p c).map (Function.Embedding.subtype _)).card :=
        (Finset.card_map _).symm
    _ ≤ ((unmarkedClass A B R p (residue p c)).image Prod.fst).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_map, Fset, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coe_subtype] at ha
        obtain ⟨x, ⟨b, hb⟩, rfl⟩ := ha
        exact Finset.mem_image.2 ⟨(x.1, b), hb, rfl⟩
    _ ≤ _ := Finset.card_image_le

lemma iso_hiso (A B R : Finset ℤ) (p : ℕ) (c : ℤ) {K L : ℕ} (πs : Fin K → A → Fin L)
    (h : Iso A B R p c πs) :
    ∀ ab ∈ unmarkedClass A B R p (residue p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (πs k) i ∧
        ∀ ab' ∈ unmarkedClass A B R p (residue p c), ab'.1 ∈ part (πs k) i → ab'.1 = ab.1 := by
  intro ab hab
  have haA : ab.1 ∈ A := by
    unfold unmarkedClass at hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    exact hab.1.1
  set a : A := ⟨ab.1, haA⟩ with hadef
  have haF : a ∈ Fset A B R p c := by
    simp only [Fset, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨ab.2, hab⟩
  obtain ⟨k, hk⟩ := h a haF
  refine ⟨k, πs k a, ?_, ?_⟩
  · unfold part
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨a, rfl, rfl⟩
  · intro ab' hab' hpart
    unfold part at hpart
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hpart
    obtain ⟨x, hx, hxv⟩ := hpart
    have hxF : x ∈ Fset A B R p c := by
      simp only [Fset, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨ab'.2, by rw [hxv]; exact hab'⟩
    by_contra hne
    have hxa : x ≠ a := by
      intro hxa
      apply hne
      rw [← hxv, hxa]
    exact hk x hxF hxa hx

lemma iso_prob (A B R : Finset ℤ) (p : ℕ) (c : ℤ) (K L : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hL : 6 * τ ≤ L)
    (hM : ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤ 2 * τ) :
    unifProb (partitionsSpace A K L) (fun πs => ¬ Iso A B R p c πs) ≤ 2 * τ * ((1:ℝ) / 3) ^ K := by
  have hF : ((Fset A B R p c).card : ℝ) ≤ 2 * τ :=
    le_trans (by exact_mod_cast Fset_card A B R p c) hM
  have hLpos : (0:ℝ) < L := by linarith
  refine le_trans (unifProb_mono _ _ (fun πs => ∃ a ∈ Fset A B R p c, ∀ k : Fin K,
      ∃ a' ∈ Fset A B R p c, a' ≠ a ∧ πs k a' = πs k a) ?_) ?_
  · intro πs _ h
    unfold Iso at h
    push Not at h
    exact h
  refine le_trans (isolation_prob A K L (Fset A B R p c)) ?_
  have hq : ((Fset A B R p c).card : ℝ) / L ≤ 1 / 3 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hq0 : 0 ≤ ((Fset A B R p c).card : ℝ) / L := by positivity
  exact mul_le_mul hF (pow_le_pow_left₀ hq0 hq K) (by positivity) (by linarith)

lemma att_iso (A B R : Finset ℤ) (δ : ℝ) (c : ℤ) (K L : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hL : 6 * τ ≤ L) :
    unifProb (attemptSpace A δ K L) (fun x =>
      ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * τ ∧ ¬ Iso A B R x.1 c x.2) ≤
      2 * τ * ((1:ℝ) / 3) ^ K := by
  unfold attemptSpace
  refine unifProb_prod_le _ _ (fun p πs =>
    ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤ 2 * τ ∧ ¬ Iso A B R p c πs) _
    (by positivity) (fun p _ => ?_)
  by_cases hs : ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤ 2 * τ
  · exact le_trans (unifProb_mono _ _ _ (fun πs _ h => h.2)) (iso_prob A B R p c K L τ hτ hL hs)
  · rw [unifProb_false _ _ (fun πs _ h => hs h.1)]; positivity

lemma decay (n K cK : ℕ) (hn : 1 ≤ n) (hK : (cK:ℝ) * Real.log n ≤ K) :
    ((1:ℝ) / 3) ^ K ≤ (n:ℝ) ^ (-(cK:ℝ)) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have he : (1:ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    have := Real.exp_one_lt_d9
    exact inv_anti₀ (Real.exp_pos 1) (by linarith)
  rw [Real.rpow_def_of_pos hnpos]
  calc ((1:ℝ) / 3) ^ K ≤ Real.exp (-1) ^ K := pow_le_pow_left₀ (by norm_num) he K
    _ = Real.exp (-(K:ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log n * -(cK:ℝ)) := Real.exp_le_exp.2 (by linarith)

lemma decay_d (n cK : ℕ) (d : ℝ) (hn : 8 ≤ n) (hcK : d + 4 ≤ (cK:ℝ)) :
    8 * (n:ℝ) ^ 3 * (n:ℝ) ^ (-(cK:ℝ)) ≤ (n:ℝ) ^ (-d) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0:ℝ) < n := by linarith
  have h3 : (n:ℝ) ^ 3 = (n:ℝ) ^ ((3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
  rw [h3, mul_assoc, ← Real.rpow_add hnpos]
  have h1 : (n:ℝ) ^ (((3:ℕ):ℝ) + -(cK:ℝ)) ≤ (n:ℝ) ^ (-d + -1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have h2 : (n:ℝ) ^ (-d + -1) = (n:ℝ) ^ (-d) * (n:ℝ)⁻¹ := by
    rw [Real.rpow_add hnpos, Real.rpow_neg_one]
  have h8 : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) ^ (-d) := by positivity
  calc 8 * (n:ℝ) ^ (((3:ℕ):ℝ) + -(cK:ℝ)) ≤ 8 * ((n:ℝ) ^ (-d) * (n:ℝ)⁻¹) := by rw [← h2]; gcongr
    _ = (n:ℝ) ^ (-d) * (8 / n) := by ring
    _ ≤ (n:ℝ) ^ (-d) * 1 := by gcongr; rw [div_le_one hnpos]; exact h8
    _ = _ := mul_one _

/-- `n^3 n^{-cK} ≤ 1 / (2 log n)` once `cK ≥ 5`. -/
lemma decay_log (n cK : ℕ) (hn : 3 ≤ n) (hcK : 5 ≤ cK) :
    (n:ℝ) ^ 3 * (n:ℝ) ^ (-(cK:ℝ)) ≤ 1 / (2 * Real.log n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0:ℝ) < n := by linarith
  have hlog := log_ge_one n hn
  have h3 : (n:ℝ) ^ 3 = (n:ℝ) ^ ((3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
  rw [h3, ← Real.rpow_add hnpos]
  have hc : (5:ℝ) ≤ cK := by exact_mod_cast hcK
  have h1 : (n:ℝ) ^ (((3:ℕ):ℝ) + -(cK:ℝ)) ≤ (n:ℝ) ^ (-2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have h2 : (n:ℝ) ^ (-2:ℝ) = 1 / ((n:ℝ) ^ 2) := by
    rw [Real.rpow_neg hnpos.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hl : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hnpos
  have h4 : 2 * Real.log n ≤ (n:ℝ) ^ 2 := by nlinarith
  refine le_trans h1 ?_
  rw [h2]
  exact one_div_le_one_div_of_le (by positivity) h4

theorem main
(H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ∃ cK₀ : ℕ, ∀ cK : ℕ, cK₀ ≤ cK → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (A B R : Finset ℤ) (c : ℤ), n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (build : Fin (logCount cK A.card) × Fin (numParts A.card δ) → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ)
        (η : ℝ), 0 ≤ η → InverterLaw μ build η →
        unifAvg ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).filter
              fun x => CleanFor B R x.1 c)
            (fun x => μ.real {ω |
              recoverOutput B R (toRun x) (runInverters B R build (toRun x) ω)
                  (numParts A.card δ) (residue x.1 c) ≠
                unmarkedClass A B R x.1 (residue x.1 c)}) ≤
          C / Real.log A.card + (logCount cK A.card : ℝ) * (numParts A.card δ : ℝ) * η := by
  refine ⟨5, fun cK hcK => ?_⟩
  have hcK1 : 1 ≤ cK := by omega
  obtain ⟨n₁, hpass⟩ := pass_rate H κ δ hδ₀ hδ₁ cK hcK1
  obtain ⟨C₂, n₂, hC₂, h46⟩ := lemma_4_6 H κ δ hδ₀ hδ₁ cK hcK1
  obtain ⟨C₁, n₄, hC₁, hclean⟩ := clean_prob H κ δ hδ₀ hδ₁
  obtain ⟨n₃, hlarge⟩ := exists_large1 (4 * C₁) 0
  refine ⟨4 * (C₂ + 1), max (max n₁ n₂) (max n₃ (max n₄ 8)), by positivity, ?_⟩
  intro A B R c hn hB hAb hBb hc hR hcov Ω _ μ _ build η hη hlaw
  have hn1 : n₁ ≤ A.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ A.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ A.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n₄ ≤ A.card :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn8 : 8 ≤ A.card :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  obtain ⟨hlog1, hCsmall⟩ := hlarge A.card hn3
  simp only [mul_zero, neg_zero, Real.exp_zero] at hCsmall
  have hlpos : 0 < Real.log A.card := by linarith
  obtain ⟨hne, hcard⟩ := hpass A B R hn1 hB hAb hBb hR hcov
  have h46' := h46 A B R c hn2 hB hAb hBb hc hR hcov
  have hcl := accepted_notclean H κ δ cK (C₁ / Real.log A.card ^ 2) A B R c hne hcard
    (hclean A B R c hn4 hB hAb hBb hc hR)
  have hτ1 := tau_ge_one A.card (by omega) δ hδ₀
  have hτpos : (0:ℝ) < heavyThreshold A.card δ := by linarith
  have hL6 : 6 * heavyThreshold A.card δ ≤ (numParts A.card δ : ℝ) := Nat.le_ceil _
  have hKL0 : (0:ℝ) ≤ (logCount cK A.card : ℝ) * (numParts A.card δ : ℝ) * η := by positivity
  refine le_trans (unifAvg_le _ _ (fun x => ¬ (((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤
      2 * heavyThreshold A.card δ ∧ Iso A B R x.1 c x.2)) _ hKL0 ?_ ?_) ?_
  · intro x _
    have : μ.real {ω | recoverOutput B R (toRun x) (runInverters B R build (toRun x) ω)
          (numParts A.card δ) (residue x.1 c) ≠ unmarkedClass A B R x.1 (residue x.1 c)} ≤ 1 :=
      measureReal_le_one
    linarith
  · intro x hx hgood
    rw [not_not] at hgood
    obtain ⟨hsmall, hiso⟩ := hgood
    have hxP := (Finset.mem_filter.1 hx).1
    have hxcl : CleanFor B R x.1 c := (Finset.mem_filter.1 hx).2
    have hxatt : x ∈ attemptSpace A δ (logCount cK A.card) (numParts A.card δ) := by
      unfold passingAttempts at hxP; exact (Finset.mem_filter.1 hxP).1
    obtain ⟨hpl, hprime, hbal⟩ := att_facts A δ _ _ x hxatt
    have hp : 0 < x.1 := hprime.pos
    have hsize : ∀ k i, (part (x.2 k) i).card * B.card ≤ 2 * x.1 := fun k i =>
      part_size A B δ hδ₀ hδ₁ (by omega) hB x.1 hpl (x.2 k) (hbal k) i
    have hcap : 2 * (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ numParts A.card δ := by
      have : ((2 * (unmarkedClass A B R x.1 (residue x.1 c)).card : ℕ) : ℝ) ≤ numParts A.card δ := by
        push_cast; linarith
      exact_mod_cast this
    refine le_trans (measureReal_mono ?_) (run_inv_bound μ B R build η hη hlaw x hp)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hall
    apply hω
    exact recover_of_good B R (toRun x) _ (numParts A.card δ) c hp hsize hall hxcl hcap
      (iso_hiso A B R x.1 c x.2 hiso)
  · refine add_le_add ?_ le_rfl
    have hhalf := card_half (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ))
      (fun x => CleanFor B R x.1 c) (fun x => ¬ CleanFor B R x.1 c) (fun x _ h => h) (by
        refine le_trans hcl ?_
        have hl2 : Real.log A.card ≤ Real.log A.card ^ 2 := by nlinarith
        have h1 : 2 * (C₁ / Real.log A.card ^ 2) ≤ 2 * (C₁ / Real.log A.card) := by
          gcongr
        have h2 : 2 * (C₁ / Real.log A.card) ≤ 1 / 2 := by
          rw [div_le_iff₀ hlpos] at hCsmall
          rw [← mul_div_assoc, div_le_iff₀ hlpos]; linarith
        linarith)
    have hsubP : ∀ (E : ℕ × (Fin (logCount cK A.card) → A → Fin (numParts A.card δ)) → Prop)
        [DecidablePred E], (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).filter E ⊆
          attemptSpace A δ (logCount cK A.card) (numParts A.card δ) := by
      intro E _ x hx
      have := (Finset.mem_filter.1 hx).1
      unfold passingAttempts at this
      exact (Finset.mem_filter.1 this).1
    refine le_trans (unifProb_sub' _ (attemptSpace A δ (logCount cK A.card) (numParts A.card δ))
      (hsubP _) _ 4 (by norm_num) (by linarith)) ?_
    -- split the bad event
    have hor := unifProb_or (attemptSpace A δ (logCount cK A.card) (numParts A.card δ))
      (fun x => 2 * heavyThreshold A.card δ < ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ))
      (fun x => ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold A.card δ ∧
        ¬ Iso A B R x.1 c x.2)
    have hmono := unifProb_mono (attemptSpace A δ (logCount cK A.card) (numParts A.card δ))
      (fun x => ¬ (((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤
        2 * heavyThreshold A.card δ ∧ Iso A B R x.1 c x.2))
      (fun x => 2 * heavyThreshold A.card δ < ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ∨
        (((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold A.card δ ∧
          ¬ Iso A B R x.1 c x.2)) (by
        intro x _ h
        by_cases hs : ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold A.card δ
        · exact Or.inr ⟨hs, fun hi => h ⟨hs, hi⟩⟩
        · exact Or.inl (lt_of_not_ge hs))
    have htne : (partitionsSpace A (logCount cK A.card) (numParts A.card δ)).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      have hx' : x ∈ attemptSpace A δ (logCount cK A.card) (numParts A.card δ) := by
        unfold passingAttempts at hx; exact (Finset.mem_filter.1 hx).1
      unfold attemptSpace at hx'
      exact ⟨x.2, (Finset.mem_product.1 hx').2⟩
    have hbig : unifProb (attemptSpace A δ (logCount cK A.card) (numParts A.card δ))
        (fun x => 2 * heavyThreshold A.card δ < ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ)) ≤
        C₂ / Real.log A.card := by
      have := unifProb_prod_fst (primeSpace A.card δ)
        (partitionsSpace A (logCount cK A.card) (numParts A.card δ))
        (fun p => 2 * heavyThreshold A.card δ < ((unmarkedClass A B R p (residue p c)).card : ℝ)) htne
      unfold attemptSpace
      rw [this]
      exact h46'.1
    have hatt := att_iso A B R δ c (logCount cK A.card) (numParts A.card δ)
      (heavyThreshold A.card δ) hτpos hL6
    have hdec := decay A.card (logCount cK A.card) cK (by omega) (Nat.le_ceil _)
    have htau := tau_le A.card (by omega) δ hδ₁
    have hfin := decay_log A.card cK (by omega) hcK
    have h3pos : (0:ℝ) ≤ ((1:ℝ) / 3) ^ (logCount cK A.card) := by positivity
    have hnpos : (0:ℝ) ≤ (A.card:ℝ) ^ (-(cK:ℝ)) := by positivity
    have hiso_small : 2 * heavyThreshold A.card δ * ((1:ℝ) / 3) ^ (logCount cK A.card) ≤
        1 / Real.log A.card := by
      calc 2 * heavyThreshold A.card δ * ((1:ℝ) / 3) ^ (logCount cK A.card)
          ≤ 2 * ((A.card:ℝ) ^ 3 * (A.card:ℝ) ^ (-(cK:ℝ))) := by
            rw [mul_assoc]; gcongr
        _ ≤ 2 * (1 / (2 * Real.log A.card)) := by gcongr
        _ = 1 / Real.log A.card := by field_simp
    have hsum : C₂ / Real.log A.card + 1 / Real.log A.card = (C₂ + 1) / Real.log A.card := by ring
    have hgoal : 4 * (4 * (C₂ + 1) / Real.log A.card) / 4 = 4 * (C₂ + 1) / Real.log A.card := by ring
    calc 4 * unifProb (attemptSpace A δ (logCount cK A.card) (numParts A.card δ)) _
        ≤ 4 * (C₂ / Real.log A.card + 1 / Real.log A.card) := by linarith
      _ = 4 * (C₂ + 1) / Real.log A.card := by ring

end CL

end RS3_U410

open RecoveryStorage3SUM.Adaptive in
open MeasureTheory Classical in
theorem solution
(H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ∃ cK₀ : ℕ, ∀ cK : ℕ, cK₀ ≤ cK → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (A B R : Finset ℤ) (c : ℤ), n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (build : Fin (logCount cK A.card) × Fin (numParts A.card δ) → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ)
        (η : ℝ), 0 ≤ η → InverterLaw μ build η →
        unifAvg ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).filter
              fun x => CleanFor B R x.1 c)
            (fun x => μ.real {ω |
              recoverOutput B R (toRun x) (runInverters B R build (toRun x) ω)
                  (numParts A.card δ) (residue x.1 c) ≠
                unmarkedClass A B R x.1 (residue x.1 c)}) ≤
          C / Real.log A.card + (logCount cK A.card : ℝ) * (numParts A.card δ : ℝ) * η := by
  exact RS3_U410.main H κ δ hδ₀ hδ₁

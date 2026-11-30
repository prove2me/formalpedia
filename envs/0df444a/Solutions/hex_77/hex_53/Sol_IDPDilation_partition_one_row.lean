-- Prove2me | solution 1 for IDPDilation.partition_one_row
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:42.44005+00:00
-- url     : https://prove2.me/submissions/3f2fe36c-a0fb-4525-ae53-ff6123ba444d

import Mathlib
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
theorem solution (K : ℕ) (hK : 1 ≤ K) (ℓ : ℕ) (w : Fin ℓ → ℕ)
    (hw : ∀ j, 1 ≤ w j ∧ w j ≤ K) (k : ℕ)
    (hsum : ∑ j, w j = k * (K * (Finset.Icc 1 K).lcm id)) :
    ∃ g : Fin ℓ → Fin k, ∀ l, ∑ j ∈ Finset.univ.filter (fun j => g j = l), w j =
      K * (Finset.Icc 1 K).lcm id :=
  FourBlockIP.FPT.L5.partition K hK ℓ w hw k hsum

-- Prove2me | solution 1 for Prove2MeErdos1095.exact_exceptions
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T20:05:05.290301+00:00
-- url     : https://prove2.me/submissions/51518a5a-13fa-4eca-9351-ff99d532d57f

import Mathlib
import Theorems.hex_dd.hex_8d.Thm_Prove2MeErdos1095_finite_witness_7_42513
import Theorems.hex_6e.hex_b5.Thm_Prove2MeErdos1095_finite_witness_42513_66887
import Theorems.hex_b8.hex_42.Thm_Prove2MeErdos1095_finite_witness_66887_88044
import Theorems.hex_2c.hex_1d.Thm_Prove2MeErdos1095_finite_witness_88044_100001
import Theorems.hex_db.hex_25.Thm_Prove2MeErdos1095_finite_witness_100001_104000000
import Theorems.hex_3f.hex_a7.Thm_TaoFivePrimes_schoenfeld_psi_error_large

/-! Supporting lemmas for the Erdős–Selfridge least common multiple bound. -/

private lemma coprime_factorial_iff (n k : ℕ) :
    k.factorial.Coprime (n.choose k) ↔
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  constructor
  · intro h p hp hpd
    by_contra! hpk
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hp.dvd_factorial.mpr hpk, hpd⟩) h
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpf hpd
    exact (not_lt_of_ge (hp.dvd_factorial.mp hpf)) (h p hp hpd)

private lemma small_classification_fin (k : Fin 7) :
    (∃ n : Fin 60, (k : ℕ) + 1 < (n : ℕ) ∧
      (n : ℕ) < Nat.lcmUpto (k : ℕ) ∧
      (k : ℕ).factorial.Coprime (Nat.fast_choose (n : ℕ) (k : ℕ))) ↔
      k = 4 ∨ k = 5 := by
  revert k
  decide +kernel

private lemma small_lcm_le (k : Fin 7) : Nat.lcmUpto (k : ℕ) ≤ 60 := by
  revert k
  decide +kernel

private lemma small_classification (k : ℕ) (hk : k ≤ 6) :
    (∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ k = 4 ∨ k = 5 := by
  let i : Fin 7 := ⟨k, by omega⟩
  have hi : (i : ℕ) = k := rfl
  have hc := small_classification_fin i
  have hb : Nat.lcmUpto k ≤ 60 := small_lcm_le i
  simp only [← Nat.choose_eq_fast_choose, coprime_factorial_iff, hi] at hc
  constructor
  · rintro ⟨n, hkn, hnl, hp⟩
    rcases hc.mp ⟨⟨n, hnl.trans_le hb⟩, hkn, hnl, hp⟩ with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)
  · intro h
    have hij : i = 4 ∨ i = 5 := h.imp (fun h4 => Fin.ext h4) (fun h5 => Fin.ext h5)
    obtain ⟨n, hkn, hnl, hp⟩ := hc.mpr hij
    exact ⟨n, hkn, hnl, hp⟩

private lemma classification_of_large_witnesses
    (large : ∀ k : ℕ, 7 ≤ k → ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p)
    (k : ℕ) (hk : 2 ≤ k) :
    (∃ n : ℕ, k + 1 < n ∧ n < (Finset.Icc 1 k).lcm id ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  change (∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
    ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ _
  by_cases h : k ≤ 6
  · rw [small_classification k h]
    omega
  · exact iff_of_true (large k (by omega)) (by omega)

/-- The sufficient digit comparison in Lucas’s theorem. -/
private lemma not_dvd_choose_of_digits {p n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) (hd : ∀ j < a, k / p ^ j % p ≤ n / p ^ j % p) :
    ¬ p ∣ n.choose k := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction a generalizing n k with
  | zero =>
      have : k = 0 := by simpa using hk
      simp [this, hp.ne_one]
  | succ a ih =>
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p := p) (n := n) (k := k)
      have hlo : k % p ≤ n % p := by simpa using hd 0 (by omega)
      have hhi : k / p < p ^ a := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).2
        simpa [pow_succ] using hk
      have hih : ¬ p ∣ (n / p).choose (k / p) := by
        apply ih hhi
        intro j hj
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact hd (j + 1) (by omega)
      have hlow : ¬ p ∣ (n % p).choose (k % p) := by
        intro h
        have hfactor := hp.factorization_pos_of_dvd (Nat.choose_pos hlo).ne' h
        rw [Nat.factorization_choose_eq_zero_of_lt (Nat.mod_lt n hp.pos)] at hfactor
        exact (Nat.lt_irrefl 0) hfactor
      exact fun h => hp.not_dvd_mul hlow hih ((hmod.dvd_iff (dvd_refl p)).mp h)

private def digitCeiling (p u v : ℕ) : ℕ :=
  if u / p = v / p then v % p else p - 1

private lemma mod_le_digitCeiling {p u v x : ℕ} (hp : 0 < p) (hu : u ≤ x) (hv : x ≤ v) :
    x % p ≤ digitCeiling p u v := by
  unfold digitCeiling
  split_ifs with heq
  · have hx : x / p = v / p := le_antisymm (Nat.div_le_div_right hv) (heq ▸ Nat.div_le_div_right hu)
    have hadd := Nat.mod_add_div x p
    rw [hx] at hadd
    have hvadd := Nat.mod_add_div v p
    omega
  · have := Nat.mod_lt x hp
    omega

private lemma witness_interval {a b n k : ℕ} (hak : a ≤ k) (hkb : k ≤ b)
    (hlo : b + 1 < n) (hhi : n < Nat.lcmUpto a)
    (hd : ∀ p ∈ b.primesLE, ∀ j ≤ p.log b,
      digitCeiling p (max a p / p ^ j) (b / p ^ j) ≤ n / p ^ j % p) :
    k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  refine ⟨by omega, hhi.trans_le ?_, ?_⟩
  · apply Nat.le_of_dvd (Nat.lcmUpto_pos k)
    exact Finset.lcm_mono (Finset.Icc_subset_Icc_right hak)
  · intro p hp hpd
    by_contra! hpk
    have hpb : p ∈ b.primesLE := Nat.mem_primesLE.mpr ⟨hpk.trans hkb, hp⟩
    have hpow : k < p ^ (p.log b + 1) :=
      hkb.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt b)
    apply not_dvd_choose_of_digits hp hpow _ hpd
    intro j hj
    refine (mod_le_digitCeiling hp.pos (Nat.div_le_div_right (max_le hak hpk))
      (Nat.div_le_div_right hkb)).trans (hd p hpb j (by omega))

private def certificatePrimes (b : ℕ) : List ℕ :=
  (List.range (b + 1)).filter (fun p => decide p.Prime)

private lemma certificatePrimes_nodup (b : ℕ) : (certificatePrimes b).Nodup :=
  List.nodup_range.filter _

private lemma certificatePrimes_mem {p b : ℕ} : p ∈ certificatePrimes b ↔ p ∈ b.primesLE := by
  simp [certificatePrimes, Nat.mem_primesLE]

private def markIndices (flags : ByteArray) (indices : List ℕ) : ByteArray :=
  indices.foldl (fun flags i => flags.set! i 0) flags

private lemma markIndices_size (flags : ByteArray) (indices : List ℕ) :
    (markIndices flags indices).size = flags.size := by
  induction indices generalizing flags with
  | nil => rfl
  | cons i indices ih =>
    change (markIndices (flags.set! i 0) indices).size = _
    rw [ih, ByteArray.size_set!]

private lemma markIndices_get (flags : ByteArray) (indices : List ℕ) (k : ℕ) (hk : k < flags.size) :
    (markIndices flags indices)[k]! = if k ∈ indices then 0 else flags[k]! := by
  induction indices generalizing flags with
  | nil => simp [markIndices]
  | cons i indices ih =>
    have hk0 : k < (flags.set! i 0).size := by simpa using hk
    change (markIndices (flags.set! i 0) indices)[k]! = _
    rw [ih _ hk0]
    by_cases hi : i = k
    · subst i
      simp [ByteArray.getElem!_set!_self _ _ _ hk]
    · by_cases hmem : k ∈ indices <;> simp [List.mem_cons, Ne.symm hi, hi, hmem]

private lemma fold_range {α : Type} (n : ℕ) (g : α → ℕ → α) (a : α) :
    (List.range n).foldl g a = n.fold (fun i _ acc => g acc i) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, Nat.fold_succ, ih]; rfl

private def makeFlags (n : ℕ) : ByteArray :=
  n.fold (fun _ _ flags => flags.push 1) (ByteArray.emptyWithCapacity n)

private lemma makeFlags_data (n : ℕ) : (makeFlags n).data = Array.replicate n 1 := by
  have h (cap k : ℕ) :
      (k.fold (fun _ _ (flags : ByteArray) => flags.push 1) (ByteArray.emptyWithCapacity cap)).data =
        Array.replicate k 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.fold_succ, ByteArray.data_push, ih, Array.replicate_succ]
  exact h n n

private lemma makeFlags_size (n : ℕ) : (makeFlags n).size = n := by
  rw [← ByteArray.size_data, makeFlags_data, Array.size_replicate]

private lemma makeFlags_get (n k : ℕ) (h : k < n) : (makeFlags n)[k]! = 1 := by
  rw [getElem!_pos _ _ (by simpa only [makeFlags_size] using h)]
  change (makeFlags n).data[k]'(by simpa only [ByteArray.size_data, makeFlags_size] using h) = 1
  simp [makeFlags_data]

private def oddCompositeCount (B d : ℕ) : ℕ := (B / d + 2 - d) / 2

private def oddCompositeIndex (d j : ℕ) : ℕ := d * d / 2 + d * j

private lemma oddCompositeIndex_eq {d j : ℕ} :
    oddCompositeIndex d j = (d * (d + 2 * j)) / 2 := by
  unfold oddCompositeIndex
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
  omega

private def oddCompositeIndices (B d : ℕ) : List ℕ :=
  (List.range (oddCompositeCount B d)).map (oddCompositeIndex d)

private lemma oddCompositeIndices_mem {B d p : ℕ} (hd : 0 < d) (hdo : d % 2 = 1)
    (hpo : p % 2 = 1) (hpB : p ≤ B) :
    p / 2 ∈ oddCompositeIndices B d ↔ d * d ≤ p ∧ d ∣ p := by
  simp only [oddCompositeIndices, List.mem_map, List.mem_range, oddCompositeIndex_eq]
  constructor
  · rintro ⟨j, _, hj⟩
    have hodd : d * (d + 2 * j) % 2 = 1 := Nat.odd_mul_odd hdo (by omega)
    have heq : d * (d + 2 * j) = p := by omega
    rw [← heq]
    exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), dvd_mul_right _ _⟩
  · rintro ⟨hle, ⟨v, rfl⟩⟩
    have hleft : d ≤ v := Nat.le_of_mul_le_mul_left hle hd
    have hright : v ≤ B / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hpB)
    rw [Nat.mul_mod, hdo, Nat.one_mul, Nat.mod_mod] at hpo
    have heven : v = d + 2 * ((v - d) / 2) := by omega
    refine ⟨(v - d) / 2, ?_, ?_⟩
    · unfold oddCompositeCount
      omega
    · rw [← heven]

private def markOddMultiples (B : ℕ) (flags : ByteArray) (d : ℕ) : ByteArray :=
  (oddCompositeCount B d).fold (fun j _ acc => acc.set! (oddCompositeIndex d j) 0) flags

private lemma markOddMultiples_eq (B : ℕ) (flags : ByteArray) (d : ℕ) :
    markOddMultiples B flags d = markIndices flags (oddCompositeIndices B d) := by
  rw [markIndices, oddCompositeIndices, List.foldl_map, fold_range]
  rfl

private def oddSieveMark (B : ℕ) (flags : ByteArray) (trial : List ℕ) : ByteArray :=
  trial.foldl (markOddMultiples B) flags

private lemma oddSieveMark_get (B : ℕ) (flags : ByteArray) (trial : List ℕ) {k : ℕ}
    (hk : k < flags.size) :
    (oddSieveMark B flags trial)[k]! =
      if ∃ d ∈ trial, k ∈ oddCompositeIndices B d then 0 else flags[k]! := by
  induction trial generalizing flags with
  | nil => simp [oddSieveMark]
  | cons d trial ih =>
    change (oddSieveMark B (markOddMultiples B flags d) trial)[k]! = _
    rw [markOddMultiples_eq, ih _ (by simpa [markIndices_size] using hk), markIndices_get _ _ _ hk]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    by_cases h : k ∈ oddCompositeIndices B d <;> simp [h]

private def collectOddFlags (flags : ByteArray) (n : ℕ) : List ℕ :=
  (n.fold (fun i _ acc =>
    if 1 ≤ i ∧ flags[i]! = 1 then (2 * i + 1) :: acc else acc) ([] : List ℕ)).reverse

private lemma collectOddFlags_eq (flags : ByteArray) (n : ℕ) :
    collectOddFlags flags n =
      ((List.range n).filter (fun i => decide (1 ≤ i ∧ flags[i]! = 1))).map (fun i => 2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold collectOddFlags at ih ⊢
    rw [Nat.fold_succ, List.range_succ, List.filter_append, List.map_append]
    by_cases h : 1 ≤ n ∧ flags[n]! = 1
    · simp [h, ih]
    · simp [h, ih]

private def oddTrial (B : ℕ) : List ℕ :=
  (certificatePrimes B.sqrt).filter fun p => p % 2 = 1

private lemma oddTrial_mem {d B : ℕ} : d ∈ oddTrial B ↔ d ≤ B.sqrt ∧ d.Prime ∧ d % 2 = 1 := by
  simp [oddTrial, certificatePrimes_mem, Nat.mem_primesLE, and_assoc]

private def sievedPrimes (B : ℕ) : List ℕ :=
  if B < 2 then []
  else
    let n := (B + 1) / 2
    let flags := oddSieveMark B (makeFlags n) (oddTrial B)
    2 :: collectOddFlags flags n

private lemma certPrime_pairwise (B : ℕ) : (certificatePrimes B).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := B + 1)).filter _

private lemma collectOddFlags_pairwise (flags : ByteArray) (n : ℕ) :
    (collectOddFlags flags n).Pairwise (· < ·) := by
  rw [collectOddFlags_eq, List.pairwise_map]
  exact ((List.pairwise_lt_range (n := n)).filter _).imp (fun {a b} h => by omega)

private lemma sievedPrimes_eq (B : ℕ) : sievedPrimes B = certificatePrimes B := by
  refine List.Pairwise.eq_of_mem_iff ?_ (certPrime_pairwise B) ?_
  · unfold sievedPrimes
    split
    · simp
    · rw [List.pairwise_cons]
      refine ⟨?_, collectOddFlags_pairwise _ _⟩
      simp only [collectOddFlags_eq, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rintro _ ⟨i, ⟨_, hi, _⟩, rfl⟩
      omega
  · intro p
    rw [certificatePrimes_mem, Nat.mem_primesLE]
    by_cases hB : B < 2
    · simp only [sievedPrimes, if_pos hB, List.not_mem_nil, false_iff]
      exact fun h => by have := h.2.two_le; omega
    · simp only [sievedPrimes, if_neg hB, List.mem_cons, collectOddFlags_eq,
        List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨i, ⟨hi, hpos, hf⟩, rfl⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · have hpB : 2 * i + 1 ≤ B := by omega
          have hpo : (2 * i + 1) % 2 = 1 := by omega
          refine ⟨hpB, ?_⟩
          by_contra hc
          let d := (2 * i + 1).minFac
          have hpr : d.Prime := Nat.minFac_prime (by omega)
          have hdvd : d ∣ 2 * i + 1 := Nat.minFac_dvd _
          have hdtwo : d ≠ 2 := by
            intro he
            rw [he, Nat.dvd_iff_mod_eq_zero] at hdvd
            omega
          have hdo : d % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hdtwo)
          have hsq : d * d ≤ 2 * i + 1 :=
            (Nat.le_div_iff_mul_le hpr.pos).mp (Nat.minFac_le_div (by omega) hc)
          have hmem : d ∈ oddTrial B := oddTrial_mem.mpr ⟨Nat.le_sqrt.mpr (hsq.trans hpB), hpr, hdo⟩
          have hind := (oddCompositeIndices_mem hpr.pos hdo hpo hpB).mpr ⟨hsq, hdvd⟩
          rw [show (2 * i + 1) / 2 = i by omega] at hind
          rw [oddSieveMark_get _ _ _ (by simpa only [makeFlags_size] using hi),
            if_pos ⟨d, hmem, hind⟩] at hf
          exact (by decide : ¬(0 : UInt8) = 1) hf
      · rintro ⟨hpB, hp⟩
        by_cases htwo : p = 2
        · exact Or.inl htwo
        · have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two htwo)
          let i := p / 2
          have he : 2 * i + 1 = p := by dsimp [i]; omega
          have hi : i < (B + 1) / 2 := by omega
          refine Or.inr ⟨i, ⟨hi, by have := hp.two_le; omega, ?_⟩, he⟩
          rw [oddSieveMark_get _ _ _ (by simpa only [makeFlags_size] using hi),
            if_neg ?_, makeFlags_get _ _ hi]
          rintro ⟨d, hd, hidx⟩
          obtain ⟨_, hdprime, hdo⟩ := oddTrial_mem.mp hd
          obtain ⟨hsq, hdvd⟩ := (oddCompositeIndices_mem hdprime.pos hdo hpo hpB).mp hidx
          have heq := (Nat.prime_dvd_prime_iff_eq hdprime hp).mp hdvd
          subst d
          have hmul := Nat.mul_le_mul_right p hp.two_le
          have := hp.two_le
          omega

@[csimp] private theorem certificatePrimes_csimp : certificatePrimes = sievedPrimes :=
  funext fun b => (sievedPrimes_eq b).symm

private def certificateLcm (b : ℕ) : ℕ :=
  ((certificatePrimes b).map (fun p => p ^ p.log b)).prod

private lemma certificateLcm_eq (b : ℕ) : certificateLcm b = Nat.lcmUpto b := by
  have hs : (certificatePrimes b).toFinset = b.primesLE := by
    ext p; simp [certificatePrimes_mem]
  rw [certificateLcm, ← List.prod_toFinset _ (certificatePrimes_nodup b), hs,
    Nat.lcmUpto_eq_prod_pow_log]

private def witnessDigit (n p j : ℕ) : ℕ := n % (p ^ (j + 1)) / p ^ j

private lemma witnessDigit_eq (n p j : ℕ) : witnessDigit n p j = n / p ^ j % p := by
  rw [witnessDigit, pow_succ, Nat.mod_mul_right_div_self]

private lemma primeDigits_digit (n p b j : ℕ) (hj : j ≤ p.log b) :
    n % (p ^ (p.log b + 1)) / p ^ j % p = n / p ^ j % p := by
  have hpow : p ^ (j + 1) ∣ p ^ (p.log b + 1) := pow_dvd_pow p (by omega)
  rw [← witnessDigit_eq, ← witnessDigit_eq, witnessDigit, witnessDigit,
    Nat.mod_mod_of_dvd _ hpow]

private def checkPrimeDigits (a b n p : ℕ) : Bool :=
  let len := p.log b + 1
  let reduced := n % p ^ len
  (List.range len).all fun j =>
    decide (digitCeiling p (max a p / p ^ j) (b / p ^ j) ≤ reduced / p ^ j % p)

/-- One reduction of the witness modulo a product of prime powers per group. -/
private def checkPrimeChunks (a b n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, p :: ps =>
      let primes := p :: ps.take 127
      let modulus := (primes.map (fun q => q ^ (q.log b + 1))).prod
      primes.all (checkPrimeDigits a b (n % modulus)) && checkPrimeChunks a b n fuel (ps.drop 127)

private lemma dvd_product_of_mem (x : ℕ) (xs : List ℕ) (h : x ∈ xs) : x ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private lemma checkPrimeChunks_sound (a b n fuel : ℕ) (ps : List ℕ)
    (h : checkPrimeChunks a b n fuel ps = true) :
    ∀ p ∈ ps, checkPrimeDigits a b n p = true := by
  induction fuel generalizing ps with
  | zero => cases ps <;> simp [checkPrimeChunks] at h ⊢
  | succ fuel ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      simp only [checkPrimeChunks, Bool.and_eq_true, List.all_eq_true] at h
      intro p hp
      have hm : p ∈ (q :: qs.take 127) ++ qs.drop 127 := by simpa using hp
      rcases List.mem_append.mp hm with hpart | hrest
      · have hdvd := dvd_product_of_mem _ _ (List.mem_map_of_mem (f := fun t : ℕ => t ^ (t.log b + 1)) hpart)
        simpa only [checkPrimeDigits, Nat.mod_mod_of_dvd _ hdvd] using h.1 p hpart
      · exact ih _ h.2 _ hrest

private def checkInterval (a b n : ℕ) : Bool :=
  let primes := certificatePrimes b
  decide (b + 1 < n) && decide (n < certificateLcm a) && checkPrimeChunks a b n b primes

private lemma checkInterval_sound {a b n k : ℕ} (hak : a ≤ k) (hkb : k ≤ b)
    (h : checkInterval a b n = true) :
    k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq, certificateLcm_eq] at h
  refine witness_interval hak hkb h.1.1 h.1.2 ?_
  intro p hp j hj
  have hd := checkPrimeChunks_sound a b n b _ h.2 p (certificatePrimes_mem.mpr hp)
  have hcheck := of_decide_eq_true (List.all_eq_true.mp hd j (List.mem_range.mpr (by omega)))
  simpa only [primeDigits_digit n p b j hj] using hcheck

/-- Adjust the exponent of each prime in the least common multiple before multiplying. -/
private def reconstructWitness (b s h t : ℕ) : ℕ :=
  let factors := (certificatePrimes b).map fun p =>
    p ^ (p.log b + (if p ≤ s then 1 else 0) - (if h ≤ p then 1 else 0))
  t * factors.prod - 1

private structure WitnessRow where
  lo : ℕ
  hi : ℕ
  witness : ℕ

private def checkRows (finish : ℕ) : ℕ → List WitnessRow → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: rows =>
      decide (row.lo = start) && decide (start ≤ row.hi) &&
        checkInterval row.lo row.hi row.witness && checkRows finish (row.hi + 1) rows

private lemma checkRows_sound {finish start k : ℕ} {rows : List WitnessRow}
    (h : checkRows finish start rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil =>
      simp [checkRows] at h
      omega
  | cons row rows ih =>
      simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hrow : k ≤ row.hi
      · exact ⟨row.witness, checkInterval_sound (h.1.1.1 ▸ hstart) hrow h.1.2⟩
      · exact ih h.2 (by omega)

private def WitnessRow.ofCompressed (a b s h t : ℕ) : WitnessRow :=
  ⟨a, b, reconstructWitness b s h t⟩


/-! The following residue sieve is adapted from Ethan Yang, erdos-1095-lean,
    Erdos1095/Sieve. Copyright 2026 Ethan Yang under Apache-2.0.
    Imports are consolidated for the platform, and the code is ported to Lean 4.33.1. -/

/-!
# Finite Bonferroni inequalities

This module proves the odd lower truncation needed by the finite sieve for
Erdős 1095.  The result is deliberately stated for an arbitrary finite
universe and an arbitrary finite family of predicates.  In particular, no
probability space and no independence assumption are hidden in the theorem.
-/

open scoped BigOperators

namespace Erdos1095.Sieve

open Finset

private lemma sum_range_choose_eq_sum_range_of_le {m J : ℕ} (h : m ≤ J) :
    (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j)) =
      ∑ j ∈ range (m + 1), ((-1 : ℤ) ^ j * m.choose j) := by
  rw [← sum_subset (range_mono (Nat.add_le_add_right h 1))]
  intro j hjJ hjm
  rw [mem_range] at hjJ
  rw [mem_range, Nat.not_lt] at hjm
  simp [Nat.choose_eq_zero_of_lt hjm]

/-- The pointwise numerical form of the odd Bonferroni inequality.

For a point lying in exactly `m` events, the left side is its contribution to
the inclusion--exclusion sum truncated after degree `J`. -/
lemma alternating_choose_sum_le_indicator_zero {m J : ℕ} (hJ : Odd J) :
    (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j)) ≤
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    rw [show (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * Nat.choose 0 j)) = 1 by
      rw [sum_eq_single 0]
      · simp
      · intro j hj hj0
        have : 0 < j := Nat.pos_of_ne_zero hj0
        simp [Nat.choose_eq_zero_of_lt this]
      · simp]
    simp
  rw [if_neg hm]
  by_cases hmJ : m ≤ J
  · rw [sum_range_choose_eq_sum_range_of_le hmJ,
      Int.alternating_sum_range_choose_of_ne hm]
  · have hJm : J < m := Nat.lt_of_not_ge hmJ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Int.alternating_sum_range_choose_eq_choose]
    rw [Odd.neg_one_pow hJ]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)

/-- The pointwise numerical form of the even Bonferroni inequality. -/
lemma indicator_zero_le_alternating_choose_sum {m J : ℕ} (hJ : Even J) :
    (if m = 0 then 1 else 0) ≤
      ∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * m.choose j) := by
  by_cases hm : m = 0
  · subst m
    rw [show (∑ j ∈ range (J + 1), ((-1 : ℤ) ^ j * Nat.choose 0 j)) = 1 by
      rw [sum_eq_single 0]
      · simp
      · intro j hj hj0
        have : 0 < j := Nat.pos_of_ne_zero hj0
        simp [Nat.choose_eq_zero_of_lt this]
      · simp]
    simp
  rw [if_neg hm]
  by_cases hmJ : m ≤ J
  · rw [sum_range_choose_eq_sum_range_of_le hmJ,
      Int.alternating_sum_range_choose_of_ne hm]
  · have hJm : J < m := Nat.lt_of_not_ge hmJ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Int.alternating_sum_range_choose_eq_choose]
    rw [Even.neg_one_pow hJ]
    exact Int.natCast_nonneg _

/-- The indices of events which contain `x`. -/
def hitIndices {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event] (x : alpha) : Finset iota :=
  indices.filter fun i ↦ event i x

@[simp] lemma mem_hitIndices {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event]
    {i : iota} {x : alpha} :
    i ∈ hitIndices indices event x ↔ i ∈ indices ∧ event i x := by
  simp [hitIndices]

/-- Number of points of `universe` lying in every event indexed by `S`.
For `S = ∅`, this is the cardinality of the whole universe. -/
def intersectionCount {iota alpha : Type*} [DecidableEq alpha]
    (U : Finset alpha) (event : iota → alpha → Prop)
    [DecidableRel event] (S : Finset iota) : ℕ :=
  #(U.filter fun x ↦ ∀ i ∈ S, event i x)

/-- Number of points of `universe` avoiding every indexed event. -/
def avoidanceCount {iota alpha : Type*} [DecidableEq alpha]
    (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event] : ℕ :=
  #(U.filter fun x ↦ ∀ i ∈ indices, ¬ event i x)

private lemma truncated_subsets_at_point {iota alpha : Type*} [DecidableEq iota]
    (indices : Finset iota) (event : iota → alpha → Prop)
    [DecidableRel event]
    (x : alpha) (J : ℕ) :
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0) =
      ∑ j ∈ range (J + 1), (-1 : ℤ) ^ j * (hitIndices indices event x).card.choose j := by
  classical
  let h := hitIndices indices event x
  calc
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0) =
        ∑ S ∈ (indices.powerset.filter fun S ↦ #S ≤ J).filter
          (fun S ↦ ∀ i ∈ S, event i x), (-1 : ℤ) ^ #S := by
            simp only [sum_filter]
    _ = ∑ S ∈ h.powerset.filter fun S ↦ #S ≤ J, (-1 : ℤ) ^ #S := by
      congr 1
      ext S
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hSind, hcard⟩, hall⟩
        refine ⟨?hSh, hcard⟩
        intro i hi
        exact (mem_hitIndices indices event).2 ⟨hSind hi, hall i hi⟩
      · rintro ⟨hSh, hcard⟩
        have hSind : S ⊆ indices := fun i hi ↦ ((mem_hitIndices indices event).1 (hSh hi)).1
        have hall : ∀ i ∈ S, event i x :=
          fun i hi ↦ ((mem_hitIndices indices event).1 (hSh hi)).2
        exact ⟨⟨hSind, hcard⟩, hall⟩
    _ = ∑ j ∈ range (J + 1), (-1 : ℤ) ^ j * h.card.choose j := by
      calc
        (∑ S ∈ h.powerset.filter fun S ↦ #S ≤ J, (-1 : ℤ) ^ #S) =
            ∑ j ∈ range (J + 1),
              ∑ S ∈ h.powersetCard j, (-1 : ℤ) ^ #S := by
                rw [← sum_biUnion]
                · apply sum_congr
                  · ext S
                    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range,
                      Nat.lt_succ_iff, mem_powersetCard]
                    constructor
                    · rintro ⟨hSh, hcard⟩
                      exact ⟨#S, hcard, hSh, rfl⟩
                    · rintro ⟨j, hj, hSh, hcard⟩
                      exact ⟨hSh, hcard ▸ hj⟩
                  · intro S hS
                    rfl
                · intro j hj j' hj' hjne
                  apply disjoint_left.2
                  intro S hS hS'
                  have hc := (mem_powersetCard.1 hS).2
                  have hc' := (mem_powersetCard.1 hS').2
                  omega
        _ = _ := by
          apply sum_congr rfl
          intro j hj
          calc
            (∑ S ∈ h.powersetCard j, (-1 : ℤ) ^ #S) =
                ∑ _S ∈ h.powersetCard j, (-1 : ℤ) ^ j := by
                  apply sum_congr rfl
                  intro S hS
                  rw [(mem_powersetCard.1 hS).2]
            _ = (-1 : ℤ) ^ j * h.card.choose j := by
              rw [sum_const, nsmul_eq_mul, card_powersetCard]
              ring

/-- Odd Bonferroni lower bound for a finite family of predicates.

This is the exact combinatorial statement used by the sieve: the casted
avoidance count dominates the alternating sum of intersection counts through
an odd degree. -/
theorem odd_bonferroni_lower {iota alpha : Type*} [DecidableEq iota]
    [DecidableEq alpha] (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event]
    {J : ℕ} (hJ : Odd J) :
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * intersectionCount U event S) ≤
      avoidanceCount U indices event := by
  classical
  calc
    (∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * (intersectionCount U event S : ℤ)) =
        ∑ x ∈ U, ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
          if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
            calc
              _ = ∑ S ∈ indices.powerset.filter (fun S ↦ #S ≤ J), ∑ x ∈ U,
                  if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
                    apply sum_congr rfl
                    intro S hS
                    simp only [intersectionCount, card_eq_sum_ones, Nat.cast_sum, mul_sum,
                      sum_filter]
                    apply sum_congr rfl
                    intro x hx
                    split_ifs <;> simp
              _ = _ := by
                rw [sum_comm]
    _ ≤ ∑ x ∈ U, if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0 := by
      apply sum_le_sum
      intro x hxU
      rw [truncated_subsets_at_point indices event x J]
      refine (alternating_choose_sum_le_indicator_zero
        (m := (hitIndices indices event x).card) hJ).trans_eq ?_
      by_cases hh : (hitIndices indices event x).card = 0
      · rw [if_pos hh]
        have hnone : ∀ i ∈ indices, ¬ event i x := by
          intro i hi hei
          have hi' : i ∈ hitIndices indices event x :=
            (mem_hitIndices indices event).2 ⟨hi, hei⟩
          rw [card_eq_zero.mp hh] at hi'
          simp at hi'
        rw [if_pos hnone]
      · rw [if_neg hh]
        have hsome : ¬ (∀ i ∈ indices, ¬ event i x) := by
          intro hnone
          apply hh
          exact Nat.eq_zero_of_not_pos fun hpos ↦ by
            obtain ⟨i, hi⟩ := card_pos.mp hpos
            exact (hnone i ((mem_hitIndices indices event).1 hi).1)
              ((mem_hitIndices indices event).1 hi).2
        rw [if_neg hsome]
    _ = (avoidanceCount U indices event : ℤ) := by
      simp only [avoidanceCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> simp

/-- Even Bonferroni upper bound for a finite family of predicates. -/
theorem even_bonferroni_upper {iota alpha : Type*} [DecidableEq iota]
    [DecidableEq alpha] (U : Finset alpha) (indices : Finset iota)
    (event : iota → alpha → Prop)
    [DecidableRel event]
    {J : ℕ} (hJ : Even J) :
    avoidanceCount U indices event ≤
      ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * intersectionCount U event S := by
  classical
  calc
    (avoidanceCount U indices event : ℤ) =
        ∑ x ∈ U, if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0 := by
      simp only [avoidanceCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> simp
    _ ≤ ∑ x ∈ U, ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
          if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
      apply sum_le_sum
      intro x hxU
      rw [truncated_subsets_at_point indices event x J]
      calc
        (if ∀ i ∈ indices, ¬ event i x then (1 : ℤ) else 0) =
            if (hitIndices indices event x).card = 0 then 1 else 0 := by
          by_cases hh : (hitIndices indices event x).card = 0
          · rw [if_pos hh]
            have hnone : ∀ i ∈ indices, ¬ event i x := by
              intro i hi hei
              have hi' : i ∈ hitIndices indices event x :=
                (mem_hitIndices indices event).2 ⟨hi, hei⟩
              rw [card_eq_zero.mp hh] at hi'
              simp at hi'
            rw [if_pos hnone]
          · rw [if_neg hh]
            have hsome : ¬ (∀ i ∈ indices, ¬ event i x) := by
              intro hnone
              apply hh
              exact Nat.eq_zero_of_not_pos fun hpos ↦ by
                obtain ⟨i, hi⟩ := card_pos.mp hpos
                exact (hnone i ((mem_hitIndices indices event).1 hi).1)
                  ((mem_hitIndices indices event).1 hi).2
            rw [if_neg hsome]
        _ ≤ _ := indicator_zero_le_alternating_choose_sum
          (m := (hitIndices indices event x).card) hJ
    _ = ∑ S ∈ indices.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℤ) ^ #S * (intersectionCount U event S : ℤ) := by
      calc
        _ = ∑ S ∈ indices.powerset.filter (fun S ↦ #S ≤ J), ∑ x ∈ U,
            if ∀ i ∈ S, event i x then (-1 : ℤ) ^ #S else 0 := by
              rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl
          intro S hS
          simp only [intersectionCount, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
          apply sum_congr rfl
          intro x hx
          split_ifs <;> simp

end Erdos1095.Sieve


/-!
# Pairwise-coprime residue systems

This module packages the exact finite Chinese-remainder calculation used by
the sieve.  Forbidden residues are stored as `Fin (q i)`, so canonicality is
part of their type.  This representation is convenient for the later
prime-indexed systems (whose moduli are `p` or `p ^ 2`) and prevents hidden
assumptions about representatives.

The central contract is `card_combinedResidues`: for a finite set `S` of
pairwise-coprime positive moduli, the simultaneous forbidden conditions give
exactly the product of the individual forbidden-set cardinalities modulo the
product modulus.
-/

open scoped BigOperators Function

namespace Erdos1095.Sieve

open Finset

/-- A finite-sieve residue system.  Pairwise coprimality is global; all
theorems may then restrict it to an arbitrary finite set of indices. -/
structure ResidueSystem (iota : Type*) where
  modulus : iota → ℕ
  modulus_pos : ∀ i, 0 < modulus i
  forbidden : (i : iota) → Finset (Fin (modulus i))
  pairwise_coprime : Pairwise (Nat.Coprime on modulus)

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Product modulus attached to a finite set of sieve conditions. -/
def combinedModulus (S : Finset iota) : ℕ := ∏ i ∈ S, sys.modulus i

/-- Product of the forbidden-set cardinalities on `S`. -/
def forbiddenProduct (S : Finset iota) : ℕ := ∏ i ∈ S, #(sys.forbidden i)

/-- All choices of one forbidden residue at every index in `S`. -/
def forbiddenAssignments (S : Finset iota) :
    Finset (∀ i, i ∈ S → Fin (sys.modulus i)) :=
  S.pi sys.forbidden

omit [DecidableEq iota] in
private lemma moduli_ne_zero (S : Finset iota) :
    ∀ i ∈ S, sys.modulus i ≠ 0 :=
  fun i _ ↦ (sys.modulus_pos i).ne'

omit [DecidableEq iota] in
private lemma moduli_pairwise (S : Finset iota) :
    Set.Pairwise (S : Set iota) (Nat.Coprime on sys.modulus) := by
  intro i hi j hj hij
  exact sys.pairwise_coprime hij

/-- The canonical simultaneous representative supplied by the Chinese
remainder theorem.  The assignment is only defined on `S`; it is extended by
zero outside `S` solely to match Mathlib's CRT interface. -/
noncomputable def crtValue (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) : ℕ := by
  classical
  let values : iota → ℕ := fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0
  exact (Nat.chineseRemainderOfFinset values sys.modulus S
    (sys.moduli_ne_zero S) (sys.moduli_pairwise S) : ℕ)

lemma crtValue_modEq (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) {i : iota} (hi : i ∈ S) :
    sys.crtValue S a ≡ (a i hi : ℕ) [MOD sys.modulus i] := by
  classical
  unfold crtValue
  simpa [hi] using
    (Nat.chineseRemainderOfFinset
      (fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0)
      sys.modulus S (sys.moduli_ne_zero S) (sys.moduli_pairwise S)).property i hi

lemma crtValue_lt (S : Finset iota)
    (a : ∀ i, i ∈ S → Fin (sys.modulus i)) :
    sys.crtValue S a < sys.combinedModulus S := by
  classical
  unfold crtValue combinedModulus
  exact Nat.chineseRemainderOfFinset_lt_prod
    (fun i ↦ if hi : i ∈ S then (a i hi : ℕ) else 0)
    sys.modulus (sys.moduli_ne_zero S) (sys.moduli_pairwise S)

omit [DecidableEq iota] in
lemma combinedModulus_pos (S : Finset iota) : 0 < sys.combinedModulus S := by
  classical
  simp only [combinedModulus]
  exact Finset.prod_pos fun i _ ↦ sys.modulus_pos i

/-- Componentwise congruence implies congruence modulo the product. -/
lemma modEq_combined (S : Finset iota) {a b : ℕ}
    (h : ∀ i ∈ S, a ≡ b [MOD sys.modulus i]) :
    a ≡ b [MOD sys.combinedModulus S] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [combinedModulus, Nat.modEq_one]
  | @insert i S hi ih =>
      rw [combinedModulus, prod_insert hi]
      apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
      · exact ⟨h i (mem_insert_self i S), ih fun j hj ↦ h j (mem_insert_of_mem hj)⟩
      · rw [Nat.coprime_prod_right_iff]
        intro j hj
        exact sys.pairwise_coprime (ne_of_mem_of_not_mem hj hi).symm

lemma crtValue_injective (S : Finset iota) :
    Function.Injective (sys.crtValue S) := by
  classical
  intro a b hab
  funext i hi
  apply Fin.ext
  have ha := (sys.crtValue_modEq S a hi).symm
  have hb := sys.crtValue_modEq S b hi
  rw [hab] at ha
  exact (ha.trans hb).eq_of_lt_of_lt (a i hi).isLt (b i hi).isLt

/-- The simultaneous forbidden residue classes, represented canonically
modulo `combinedModulus S`. -/
noncomputable def combinedResidues (S : Finset iota) : Finset ℕ :=
  (sys.forbiddenAssignments S).image (sys.crtValue S)

lemma card_forbiddenAssignments (S : Finset iota) :
    #(sys.forbiddenAssignments S) = sys.forbiddenProduct S := by
  classical
  simp [forbiddenAssignments, forbiddenProduct]

/-- Exact CRT cardinality: simultaneous forbidden choices neither collide nor
disappear modulo the product modulus. -/
lemma card_combinedResidues (S : Finset iota) :
    #(sys.combinedResidues S) = sys.forbiddenProduct S := by
  classical
  rw [combinedResidues, card_image_of_injective _ (sys.crtValue_injective S),
    sys.card_forbiddenAssignments S]

lemma combinedResidues_lt {S : Finset iota} {r : ℕ}
    (hr : r ∈ sys.combinedResidues S) : r < sys.combinedModulus S := by
  classical
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
  exact sys.crtValue_lt S a

/-- `t` hits every forbidden condition indexed by `S`. -/
def Hits (S : Finset iota) (t : ℕ) : Prop :=
  ∀ i ∈ S, (⟨t % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩ :
    Fin (sys.modulus i)) ∈ sys.forbidden i

noncomputable instance instDecidableHits (S : Finset iota) (t : ℕ) : Decidable (sys.Hits S t) :=
  Classical.propDecidable _

lemma crtValue_mem_combinedResidues {S : Finset iota}
    {a : ∀ i, i ∈ S → Fin (sys.modulus i)}
    (ha : a ∈ sys.forbiddenAssignments S) :
    sys.crtValue S a ∈ sys.combinedResidues S := by
  classical
  exact mem_image.mpr ⟨a, ha, rfl⟩

lemma hits_crtValue {S : Finset iota}
    {a : ∀ i, i ∈ S → Fin (sys.modulus i)}
    (ha : a ∈ sys.forbiddenAssignments S) :
    sys.Hits S (sys.crtValue S a) := by
  classical
  intro i hi
  have hmod : sys.crtValue S a % sys.modulus i = (a i hi : ℕ) := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (a i hi).isLt] using
      sys.crtValue_modEq S a hi
  change a ∈ S.pi sys.forbidden at ha
  rw [Finset.mem_pi] at ha
  simpa only [Fin.mk.injEq, hmod] using ha i hi

/-- Below the product modulus, membership in `combinedResidues` is equivalent
to satisfying all the component forbidden conditions. -/
lemma mem_combinedResidues_iff {S : Finset iota} {r : ℕ}
    (hr : r < sys.combinedModulus S) :
    r ∈ sys.combinedResidues S ↔ sys.Hits S r := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact sys.hits_crtValue ha
  · intro hhit
    let a : ∀ i, i ∈ S → Fin (sys.modulus i) :=
      fun i _ ↦ ⟨r % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩
    have ha : a ∈ sys.forbiddenAssignments S := by
      rw [forbiddenAssignments, mem_pi]
      intro i hi
      exact hhit i hi
    have hmod : r ≡ sys.crtValue S a [MOD sys.combinedModulus S] := by
      apply sys.modEq_combined S
      intro i hi
      exact (Nat.mod_modEq r (sys.modulus i)).symm.trans
        (sys.crtValue_modEq S a hi).symm
    have heq : r = sys.crtValue S a :=
      hmod.eq_of_lt_of_lt hr (sys.crtValue_lt S a)
    rw [heq]
    exact sys.crtValue_mem_combinedResidues ha

/-- Simultaneous hits depend only on the residue modulo the combined modulus. -/
lemma hits_iff_mod_mem_combinedResidues (S : Finset iota) (t : ℕ) :
    sys.Hits S t ↔ t % sys.combinedModulus S ∈ sys.combinedResidues S := by
  classical
  have hQ := sys.combinedModulus_pos S
  rw [sys.mem_combinedResidues_iff (Nat.mod_lt _ hQ)]
  constructor
  · intro h i hi
    have hdiv : sys.modulus i ∣ sys.combinedModulus S := by
      exact Finset.dvd_prod_of_mem sys.modulus hi
    have hm : t % sys.combinedModulus S ≡ t [MOD sys.modulus i] :=
      (Nat.mod_modEq t (sys.combinedModulus S)).of_dvd hdiv
    have hm' : (t % sys.combinedModulus S) % sys.modulus i = t % sys.modulus i := hm
    convert h i hi using 1
    apply Fin.ext
    exact hm'
  · intro h i hi
    have hdiv : sys.modulus i ∣ sys.combinedModulus S := by
      exact Finset.dvd_prod_of_mem sys.modulus hi
    have hm : t % sys.combinedModulus S ≡ t [MOD sys.modulus i] :=
      (Nat.mod_modEq t (sys.combinedModulus S)).of_dvd hdiv
    have hm' : (t % sys.combinedModulus S) % sys.modulus i = t % sys.modulus i := hm
    convert h i hi using 1
    apply Fin.ext
    exact hm'.symm

end ResidueSystem

section IntervalCounts

open Finset

/-- The number of representatives in `1, ..., T` belonging to one residue
class modulo `q`. -/
def intervalResidueCount (q r T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}

/-- Every single residue class in an interval of length `T` has discrepancy
at most one from `T / q`.  The representative `r` need not be canonical. -/
lemma intervalResidueCount_discrepancy (q r T : ℕ) (hq : 0 < q) :
    |(intervalResidueCount q r T : ℝ) - (T : ℝ) / q| ≤ 1 := by
  let a : ℚ := ((T : ℚ) - r) / q
  let b : ℚ := ((0 : ℚ) - r) / q
  have hba : b ≤ a := by
    dsimp [a, b]
    apply (div_le_div_iff_of_pos_right (by exact_mod_cast hq)).2
    have hT : (0 : ℚ) ≤ T := by positivity
    linarith
  have hfloor : ⌊b⌋ ≤ ⌊a⌋ := Int.floor_mono hba
  have hcard := Nat.Ioc_filter_modEq_card 0 T hq r
  have hIcc : Finset.Icc 1 T = Finset.Ioc 0 T := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have hcard' : (intervalResidueCount q r T : ℤ) = ⌊a⌋ - ⌊b⌋ := by
    rw [intervalResidueCount, hIcc]
    change (↑(#({x ∈ Finset.Ioc 0 T | x ≡ r [MOD q]})) : ℤ) =
      max (⌊a⌋ - ⌊b⌋) 0 at hcard
    simpa only [max_eq_left (sub_nonneg.mpr hfloor)] using hcard
  have hlen : a - b = (T : ℚ) / q := by
    dsimp [a, b]
    field_simp
    ring
  have hloQ : (-1 : ℚ) ≤ ((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q := by
    rw [hcard', Int.cast_sub, ← hlen]
    have ha : a - 1 < (⌊a⌋ : ℚ) := Int.sub_one_lt_floor a
    have hb : (⌊b⌋ : ℚ) ≤ b := Int.floor_le b
    linarith
  have hhiQ : (((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) ≤ 1 := by
    rw [hcard', Int.cast_sub, ← hlen]
    have ha : (⌊a⌋ : ℚ) ≤ a := Int.floor_le a
    have hb : b - 1 < (⌊b⌋ : ℚ) := Int.sub_one_lt_floor b
    linarith
  rw [abs_le]
  constructor
  · have hloR : ((-1 : ℚ) : ℝ) ≤
        (((((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) : ℚ) : ℝ) :=
      Rat.cast_le.2 hloQ
    norm_num at hloR
    simpa using hloR
  · have hhiR :
        (((((intervalResidueCount q r T : ℤ) : ℚ) - (T : ℚ) / q) : ℚ) : ℝ) ≤
          ((1 : ℚ) : ℝ) := Rat.cast_le.2 hhiQ
    norm_num at hhiR
    simpa using hhiR

/-- Number of members of `1, ..., T` whose canonical residue lies in `R`. -/
def intervalResidueSetCount (q T : ℕ) (R : Finset ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | t % q ∈ R}

private lemma intervalResidueSet_eq_biUnion (q T : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q) :
    {t ∈ Finset.Icc 1 T | t % q ∈ R} =
      R.biUnion fun r ↦ {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]} := by
  classical
  ext t
  simp only [mem_filter, mem_Icc, mem_biUnion]
  constructor
  · rintro ⟨ht, hmem⟩
    exact ⟨t % q, hmem, ht, (Nat.mod_modEq t q).symm⟩
  · rintro ⟨r, hr, ht, hmod⟩
    refine ⟨ht, ?_⟩
    have heq : t % q = r := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hR r hr)] using hmod
    rwa [heq]

private lemma intervalResidueClasses_pairwise (q T : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < q) :
    (R : Set ℕ).PairwiseDisjoint
      (fun r ↦ {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}) := by
  classical
  intro r hr s hs hrs
  change Disjoint {t ∈ Finset.Icc 1 T | t ≡ r [MOD q]}
    {t ∈ Finset.Icc 1 T | t ≡ s [MOD q]}
  rw [disjoint_left]
  intro t htr hts
  simp only [mem_filter] at htr hts
  have hrsMod : r ≡ s [MOD q] := htr.2.symm.trans hts.2
  exact hrs (hrsMod.eq_of_lt_of_lt (hR r hr) (hR s hs))

/-- A union of `b` canonical residue classes has discrepancy at most `b`
over the interval `1, ..., T`. -/
lemma intervalResidueSetCount_discrepancy (q T : ℕ) (R : Finset ℕ)
    (hq : 0 < q) (hR : ∀ r ∈ R, r < q) :
    |(intervalResidueSetCount q T R : ℝ) - (T : ℝ) * #R / q| ≤ #R := by
  classical
  have hcount : intervalResidueSetCount q T R =
      ∑ r ∈ R, intervalResidueCount q r T := by
    rw [intervalResidueSetCount, intervalResidueSet_eq_biUnion q T R hR,
      card_biUnion (intervalResidueClasses_pairwise q T R hR)]
    rfl
  rw [hcount, Nat.cast_sum]
  calc
    |(∑ r ∈ R, (intervalResidueCount q r T : ℝ)) - (T : ℝ) * #R / q| =
        |∑ r ∈ R, ((intervalResidueCount q r T : ℝ) - (T : ℝ) / q)| := by
          congr 1
          rw [sum_sub_distrib]
          simp only [sum_const, nsmul_eq_mul]
          ring
    _ ≤ ∑ r ∈ R, |(intervalResidueCount q r T : ℝ) - (T : ℝ) / q| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
      exact sum_le_sum fun r _ ↦ intervalResidueCount_discrepancy q r T hq
    _ = (#R : ℝ) := by simp

end IntervalCounts

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Number of `t` in `1, ..., T` hitting every condition indexed by `S`. -/
noncomputable def simultaneousCount (S : Finset iota) (T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | sys.Hits S t}

lemma simultaneousCount_eq_residueCount (S : Finset iota) (T : ℕ) :
    sys.simultaneousCount S T =
      intervalResidueSetCount (sys.combinedModulus S) T (sys.combinedResidues S) := by
  classical
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_Icc]
  exact and_congr_right fun _ ↦ sys.hits_iff_mod_mem_combinedResidues S t

/-- Exact CRT plus interval counting: the simultaneous-hit count differs from
`T * (number of combined residues) / (product modulus)` by at most the number
of combined residues. -/
lemma simultaneousCount_discrepancy (S : Finset iota) (T : ℕ) :
    |(sys.simultaneousCount S T : ℝ) -
        (T : ℝ) * sys.forbiddenProduct S / sys.combinedModulus S| ≤
      sys.forbiddenProduct S := by
  classical
  rw [sys.simultaneousCount_eq_residueCount S T, ← sys.card_combinedResidues S]
  exact intervalResidueSetCount_discrepancy (sys.combinedModulus S) T
    (sys.combinedResidues S) (sys.combinedModulus_pos S)
    (fun r hr ↦ sys.combinedResidues_lt hr)

end ResidueSystem

end Erdos1095.Sieve


/-!
# The unconditional finite sieve

This module assembles the combinatorial Bonferroni inequality and the exact
CRT count into the finite sieve used in the proof of Erdős 1095.  Its public
quantities mirror the manuscript:

* `density sys i = b_i / q_i`;
* `totalDensity sys I = λ`;
* `avoidanceProduct sys I = ∏ (1 - δ_i)`;
* `elementaryDensity sys I j = e_j(δ)`;
* `sieveError sys I J = E_J`.

All theorems are finite and unconditional.  In particular, the module assumes
neither a sieve theorem nor a probabilistic independence result.
-/

open scoped BigOperators

namespace Erdos1095.Sieve

open Finset

namespace ResidueSystem

variable {iota : Type*} [DecidableEq iota] (sys : ResidueSystem iota)

/-- Forbidden density `b_i / q_i`. -/
noncomputable def density (i : iota) : ℝ :=
  #(sys.forbidden i) / sys.modulus i

/-- Total forbidden density on the active index set. -/
noncomputable def totalDensity (I : Finset iota) : ℝ :=
  ∑ i ∈ I, sys.density i

/-- Product of the complementary densities. -/
noncomputable def avoidanceProduct (I : Finset iota) : ℝ :=
  ∏ i ∈ I, (1 - sys.density i)

/-- The `j`th elementary symmetric function of the active densities. -/
noncomputable def elementaryDensity (I : Finset iota) (j : ℕ) : ℝ :=
  ∑ S ∈ I.powersetCard j, ∏ i ∈ S, sys.density i

/-- Odd/even inclusion--exclusion truncation through degree `J`. -/
noncomputable def densityTruncation (I : Finset iota) (J : ℕ) : ℝ :=
  ∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J,
    (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i

/-- Sum of the CRT discrepancy weights through degree `J`. -/
def sieveError (I : Finset iota) (J : ℕ) : ℕ :=
  ∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J, sys.forbiddenProduct S

/-- Number of multipliers `1 ≤ t ≤ T` which avoid every active forbidden
set. -/
noncomputable def survivorCount (I : Finset iota) (T : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 T | ∀ i ∈ I, ¬ sys.Hits {i} t}

omit [DecidableEq iota] in
lemma density_nonneg (i : iota) : 0 ≤ sys.density i := by
  unfold density
  positivity

omit [DecidableEq iota] in
lemma card_forbidden_le_modulus (i : iota) : #(sys.forbidden i) ≤ sys.modulus i := by
  calc
    #(sys.forbidden i) ≤ #(Finset.univ : Finset (Fin (sys.modulus i))) :=
      Finset.card_le_card (subset_univ _)
    _ = sys.modulus i := by simp

omit [DecidableEq iota] in
lemma density_le_one (i : iota) : sys.density i ≤ 1 := by
  unfold density
  have hq : (0 : ℝ) < sys.modulus i := by exact_mod_cast sys.modulus_pos i
  rw [div_le_one hq]
  exact_mod_cast sys.card_forbidden_le_modulus i

omit [DecidableEq iota] in
lemma one_sub_density_nonneg (i : iota) : 0 ≤ 1 - sys.density i :=
  sub_nonneg.mpr (sys.density_le_one i)

omit [DecidableEq iota] in
lemma totalDensity_nonneg (I : Finset iota) : 0 ≤ sys.totalDensity I := by
  exact sum_nonneg fun i _ ↦ sys.density_nonneg i

lemma totalDensity_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.totalDensity (insert i I) = sys.density i + sys.totalDensity I := by
  simp [totalDensity, hi]

omit [DecidableEq iota] in
lemma densityProduct_eq (S : Finset iota) :
    (∏ i ∈ S, sys.density i) =
      (sys.forbiddenProduct S : ℝ) / sys.combinedModulus S := by
  classical
  simp only [density, forbiddenProduct, combinedModulus, prod_div_distrib]
  push_cast
  rfl

lemma densityTruncation_eq_elementary (I : Finset iota) (J : ℕ) :
    sys.densityTruncation I J =
      ∑ j ∈ Finset.range (J + 1), (-1 : ℝ) ^ j * sys.elementaryDensity I j := by
  classical
  unfold densityTruncation elementaryDensity
  calc
    (∑ S ∈ I.powerset.filter fun S ↦ #S ≤ J,
        (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i) =
        ∑ j ∈ Finset.range (J + 1),
          ∑ S ∈ I.powersetCard j,
            (-1 : ℝ) ^ #S * ∏ i ∈ S, sys.density i := by
              rw [← sum_biUnion]
              · apply sum_congr
                · ext S
                  simp only [mem_filter, mem_powerset, mem_biUnion, mem_range,
                    Nat.lt_succ_iff, mem_powersetCard]
                  constructor
                  · rintro ⟨hSI, hcard⟩
                    exact ⟨#S, hcard, hSI, rfl⟩
                  · rintro ⟨j, hj, hSI, hcard⟩
                    exact ⟨hSI, hcard ▸ hj⟩
                · intro S hS
                  rfl
              · intro j hj j' hj' hjne
                exact disjoint_left.2 fun S hS hS' ↦ hjne
                  ((mem_powersetCard.1 hS).2.symm.trans (mem_powersetCard.1 hS').2)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [(mem_powersetCard.1 hS).2]

omit [DecidableEq iota] in
@[simp] lemma elementaryDensity_zero (I : Finset iota) :
    sys.elementaryDensity I 0 = 1 := by
  simp [elementaryDensity]

lemma elementaryDensity_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I) (j : ℕ) :
    sys.elementaryDensity (insert i I) (j + 1) =
      sys.elementaryDensity I (j + 1) +
        sys.density i * sys.elementaryDensity I j := by
  classical
  unfold elementaryDensity
  rw [powersetCard_succ_insert hi j]
  have hdisj : Disjoint (I.powersetCard (j + 1))
      ((I.powersetCard j).image (insert i)) := by
    apply disjoint_left.2
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self i B))
  rw [sum_union hdisj]
  have hinj : Set.InjOn (insert i) (↑(I.powersetCard j) : Set (Finset iota)) := by
    intro A hA B hB hAB
    have hiA : i ∉ A := fun hii ↦ hi ((mem_powersetCard.mp hA).1 hii)
    have hiB : i ∉ B := fun hii ↦ hi ((mem_powersetCard.mp hB).1 hii)
    have := congrArg (fun S : Finset iota ↦ S.erase i) hAB
    simpa [hiA, hiB] using this
  rw [sum_image hinj, mul_sum]
  apply congrArg (sys.elementaryDensity I (j + 1) + ·)
  apply sum_congr rfl
  intro S hS
  have hiS : i ∉ S := fun hii ↦ hi ((mem_powersetCard.mp hS).1 hii)
  rw [prod_insert hiS]

@[simp] lemma densityTruncation_zero (I : Finset iota) :
    sys.densityTruncation I 0 = 1 := by
  rw [sys.densityTruncation_eq_elementary]
  simp

lemma densityTruncation_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I) (J : ℕ) :
    sys.densityTruncation (insert i I) (J + 1) =
      sys.densityTruncation I (J + 1) - sys.density i * sys.densityTruncation I J := by
  classical
  let left : Finset (Finset iota) := I.powerset.filter fun S ↦ #S ≤ J + 1
  let right : Finset (Finset iota) :=
    (I.powerset.filter fun S ↦ #S ≤ J).image (insert i)
  have himage :
      (I.powerset.image (insert i)).filter (fun S ↦ #S ≤ J + 1) = right := by
    ext A
    simp only [right, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨B, hBI, rfl⟩, hcard⟩
      have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp hBI) hii)
      refine ⟨B, ⟨hBI, ?_⟩, rfl⟩
      simpa [card_insert_of_notMem hiB] using hcard
    · rintro ⟨B, ⟨hBI, hcard⟩, rfl⟩
      have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp hBI) hii)
      exact ⟨⟨B, hBI, rfl⟩, by simpa [card_insert_of_notMem hiB] using hcard⟩
  have hdisj : Disjoint left right := by
    apply disjoint_left.2
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powerset.mp (mem_filter.mp hA).1) (mem_insert_self i B))
  have hinj : Set.InjOn (insert i)
      (↑(I.powerset.filter fun S ↦ #S ≤ J) : Set (Finset iota)) := by
    intro A hA B hB hAB
    have hiA : i ∉ A := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hA).1) hii)
    have hiB : i ∉ B := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hB).1) hii)
    have := congrArg (fun S : Finset iota ↦ S.erase i) hAB
    simpa [hiA, hiB] using this
  unfold densityTruncation
  rw [powerset_insert, filter_union, himage, sum_union hdisj, sum_image hinj]
  congr 1
  calc
    (∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
        (-1 : ℝ) ^ #(insert i S) * ∏ a ∈ insert i S, sys.density a) =
        ∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
          -(sys.density i * ((-1 : ℝ) ^ #S * ∏ a ∈ S, sys.density a)) := by
      apply sum_congr rfl
      intro S hS
      have hiS : i ∉ S := fun hii ↦ hi ((mem_powerset.mp (mem_filter.mp hS).1) hii)
      rw [card_insert_of_notMem hiS, prod_insert hiS, pow_succ]
      ring
    _ = -(sys.density i *
        ∑ S ∈ I.powerset.filter (fun S ↦ #S ≤ J),
          (-1 : ℝ) ^ #S * ∏ a ∈ S, sys.density a) := by
      rw [mul_sum, ← sum_neg_distrib]

lemma avoidanceProduct_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.avoidanceProduct (insert i I) =
      (1 - sys.density i) * sys.avoidanceProduct I := by
  simp [avoidanceProduct, hi]

omit [DecidableEq iota] in
@[simp] lemma avoidanceProduct_empty : sys.avoidanceProduct ∅ = 1 := by
  simp [avoidanceProduct]

omit [DecidableEq iota] in
@[simp] lemma densityTruncation_empty (J : ℕ) : sys.densityTruncation ∅ J = 1 := by
  unfold densityTruncation
  rw [powerset_empty]
  have hfilter : ({∅} : Finset (Finset iota)).filter (fun S ↦ #S ≤ J) = {∅} := by
    ext S
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Nat.zero_le J⟩⟩
  rw [hfilter]
  simp

omit [DecidableEq iota] in
@[simp] lemma elementaryDensity_empty_succ (J : ℕ) :
    sys.elementaryDensity ∅ (J + 1) = 0 := by
  unfold elementaryDensity
  rw [powersetCard_eq_empty.mpr]
  · simp
  · simp

omit [DecidableEq iota] in
lemma avoidanceProduct_nonneg (I : Finset iota) : 0 ≤ sys.avoidanceProduct I := by
  unfold avoidanceProduct
  exact Finset.prod_nonneg fun i _ ↦ sys.one_sub_density_nonneg i

omit [DecidableEq iota] in
lemma avoidanceProduct_le_one (I : Finset iota) : sys.avoidanceProduct I ≤ 1 := by
  unfold avoidanceProduct
  apply Finset.prod_le_one
  · exact fun i _ ↦ sys.one_sub_density_nonneg i
  · intro i hi
    linarith [sys.density_nonneg i]

/-- Signed error between the complementary product and its truncation.  The
sign makes this nonnegative for both parities of `J`. -/
noncomputable def bonferroniRemainder (I : Finset iota) (J : ℕ) : ℝ :=
  (-1 : ℝ) ^ (J + 1) *
    (sys.avoidanceProduct I - sys.densityTruncation I J)

lemma bonferroniRemainder_zero_insert {i : iota} {I : Finset iota} (hi : i ∉ I) :
    sys.bonferroniRemainder (insert i I) 0 =
      sys.bonferroniRemainder I 0 + sys.density i * sys.avoidanceProduct I := by
  rw [bonferroniRemainder, bonferroniRemainder, sys.avoidanceProduct_insert hi]
  simp only [sys.densityTruncation_zero]
  ring

lemma bonferroniRemainder_succ_insert {i : iota} {I : Finset iota} (hi : i ∉ I)
    (J : ℕ) :
    sys.bonferroniRemainder (insert i I) (J + 1) =
      sys.bonferroniRemainder I (J + 1) +
        sys.density i * sys.bonferroniRemainder I J := by
  rw [bonferroniRemainder, bonferroniRemainder, bonferroniRemainder,
    sys.avoidanceProduct_insert hi, sys.densityTruncation_succ_insert hi]
  simp only [pow_succ]
  ring

/-- Algebraic Bonferroni remainder: for every degree, the signed gap between
the product and its truncation lies between zero and the next elementary
symmetric function. -/
lemma bonferroniRemainder_bounds (I : Finset iota) (J : ℕ) :
    0 ≤ sys.bonferroniRemainder I J ∧
      sys.bonferroniRemainder I J ≤ sys.elementaryDensity I (J + 1) := by
  classical
  induction I using Finset.induction_on generalizing J with
  | empty =>
      simp [bonferroniRemainder]
  | @insert i I hi ih =>
      cases J with
      | zero =>
          rw [sys.bonferroniRemainder_zero_insert hi,
            sys.elementaryDensity_succ_insert hi 0]
          have hrem := ih 0
          have hx := sys.density_nonneg i
          have hp0 := sys.avoidanceProduct_nonneg I
          have hp1 := sys.avoidanceProduct_le_one I
          constructor
          · exact add_nonneg hrem.1 (mul_nonneg hx hp0)
          · calc
              sys.bonferroniRemainder I 0 + sys.density i * sys.avoidanceProduct I ≤
                  sys.elementaryDensity I 1 + sys.density i := by
                    exact add_le_add (by simpa using hrem.2)
                      (by simpa using mul_le_mul_of_nonneg_left hp1 hx)
              _ = sys.elementaryDensity I 1 +
                  sys.density i * sys.elementaryDensity I 0 := by simp
      | succ J =>
          rw [sys.bonferroniRemainder_succ_insert hi J,
            sys.elementaryDensity_succ_insert hi (J + 1)]
          have hnext := ih (J + 1)
          have hprev := ih J
          have hx := sys.density_nonneg i
          exact ⟨add_nonneg hnext.1 (mul_nonneg hx hprev.1),
            add_le_add hnext.2 (mul_le_mul_of_nonneg_left hprev.2 hx)⟩

/-- Odd truncations lie below the product, with gap at most `e_(J+1)`. -/
lemma odd_densityTruncation_bounds (I : Finset iota) {J : ℕ} (hJ : Odd J) :
    sys.avoidanceProduct I - sys.elementaryDensity I (J + 1) ≤
        sys.densityTruncation I J ∧
      sys.densityTruncation I J ≤ sys.avoidanceProduct I := by
  have hrem := sys.bonferroniRemainder_bounds I J
  have hsign : (-1 : ℝ) ^ (J + 1) = 1 := by
    rw [Even.neg_one_pow hJ.add_one]
  rw [bonferroniRemainder, hsign, one_mul] at hrem
  constructor <;> linarith

/-- Factorial form of the standard elementary-symmetric bound. -/
lemma factorial_mul_elementaryDensity_le_pow_totalDensity (I : Finset iota) (m : ℕ) :
    (m.factorial : ℝ) * sys.elementaryDensity I m ≤ sys.totalDensity I ^ m := by
  classical
  induction I using Finset.induction_on generalizing m with
  | empty =>
      cases m with
      | zero => simp [totalDensity]
      | succ m => simp [totalDensity]
  | @insert i I hi ih =>
      cases m with
      | zero => simp
      | succ m =>
          rw [sys.elementaryDensity_succ_insert hi m, sys.totalDensity_insert hi]
          have hnext := ih (m + 1)
          have hprev := ih m
          have hx := sys.density_nonneg i
          have hlam := sys.totalDensity_nonneg I
          calc
            ((m + 1).factorial : ℝ) *
                (sys.elementaryDensity I (m + 1) +
                  sys.density i * sys.elementaryDensity I m) =
                ((m + 1).factorial : ℝ) * sys.elementaryDensity I (m + 1) +
                  ((m + 1 : ℕ) : ℝ) * sys.density i *
                    ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m := by
                      rw [Nat.factorial_succ]
                      push_cast
                      ring
            _ ≤ sys.totalDensity I ^ (m + 1) +
                ((m + 1 : ℕ) : ℝ) * sys.density i * sys.totalDensity I ^ m := by
              apply add_le_add hnext
              have hcoef : 0 ≤ ((m + 1 : ℕ) : ℝ) * sys.density i :=
                mul_nonneg (by positivity) hx
              calc
                ((m + 1 : ℕ) : ℝ) * sys.density i *
                    ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m =
                    (((m + 1 : ℕ) : ℝ) * sys.density i) *
                      ((m.factorial : ℕ) : ℝ) * sys.elementaryDensity I m := by ring
                _ ≤ (((m + 1 : ℕ) : ℝ) * sys.density i) *
                    sys.totalDensity I ^ m := by
                      simpa only [mul_assoc] using
                        mul_le_mul_of_nonneg_left hprev hcoef
                _ = ((m + 1 : ℕ) : ℝ) * sys.density i *
                    sys.totalDensity I ^ m := by ring
            _ ≤ (sys.totalDensity I + sys.density i) ^ (m + 1) := by
              have hbern := pow_add_mul_le_add_pow (a := sys.totalDensity I)
                (b := sys.density i) hlam (by positivity) (m + 1)
              simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using hbern
            _ = (sys.density i + sys.totalDensity I) ^ (m + 1) := by
              rw [add_comm]

/-- `e_m(δ) ≤ λ^m / m!`. -/
lemma elementaryDensity_le_pow_div_factorial (I : Finset iota) (m : ℕ) :
    sys.elementaryDensity I m ≤ sys.totalDensity I ^ m / m.factorial := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < m.factorial)]
  simpa [mul_comm] using sys.factorial_mul_elementaryDensity_le_pow_totalDensity I m

lemma sieveError_eq_sum_degrees (I : Finset iota) (J : ℕ) :
    sys.sieveError I J =
      ∑ j ∈ Finset.range (J + 1),
        ∑ S ∈ I.powersetCard j, sys.forbiddenProduct S := by
  classical
  unfold sieveError
  rw [← sum_biUnion]
  · apply sum_congr
    · ext S
      simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, Nat.lt_succ_iff,
        mem_powersetCard]
      constructor
      · rintro ⟨hSI, hcard⟩
        exact ⟨#S, hcard, hSI, rfl⟩
      · rintro ⟨j, hj, hSI, hcard⟩
        exact ⟨hSI, hcard ▸ hj⟩
    · intro S hS
      rfl
  · intro j hj j' hj' hjne
    exact disjoint_left.2 fun S hS hS' ↦ hjne
      ((mem_powersetCard.1 hS).2.symm.trans (mem_powersetCard.1 hS').2)

omit [DecidableEq iota] in
lemma forbiddenProduct_le_pow {I S : Finset iota} {k : ℕ} (hSI : S ⊆ I)
    (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    sys.forbiddenProduct S ≤ k ^ (2 * #S) := by
  classical
  unfold forbiddenProduct
  calc
    (∏ i ∈ S, #(sys.forbidden i)) ≤ ∏ _i ∈ S, k ^ 2 := by
      gcongr with i hi
      exact hcard i (hSI hi)
    _ = (k ^ 2) ^ #S := by simp
    _ = k ^ (2 * #S) := by rw [pow_mul]

omit [DecidableEq iota] in
lemma degreeSieveError_le {I : Finset iota} {k j : ℕ} (hIk : #I ≤ k)
    (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    (∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤ k ^ (3 * j) := by
  classical
  calc
    (∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤
        ∑ _S ∈ I.powersetCard j, k ^ (2 * j) := by
      apply sum_le_sum
      intro S hS
      have hm := mem_powersetCard.mp hS
      simpa [hm.2] using sys.forbiddenProduct_le_pow hm.1 hcard
    _ = #(I.powersetCard j) * k ^ (2 * j) := by simp
    _ ≤ k ^ j * k ^ (2 * j) := by
      gcongr
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hIk j)
    _ = k ^ (3 * j) := by rw [← pow_add]; congr 1; omega

/-- Coarse specialization `E_J ≤ (J+1) k^(3J)` from the manuscript. -/
lemma sieveError_le_coarse {I : Finset iota} {k J : ℕ} (hk : 2 ≤ k)
    (hIk : #I ≤ k) (hcard : ∀ i ∈ I, #(sys.forbidden i) ≤ k ^ 2) :
    sys.sieveError I J ≤ (J + 1) * k ^ (3 * J) := by
  rw [sys.sieveError_eq_sum_degrees]
  calc
    (∑ j ∈ range (J + 1), ∑ S ∈ I.powersetCard j, sys.forbiddenProduct S) ≤
        ∑ _j ∈ range (J + 1), k ^ (3 * J) := by
      apply sum_le_sum
      intro j hj
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact (sys.degreeSieveError_le hIk hcard).trans
        (pow_le_pow_right' (Nat.one_le_iff_ne_zero.mpr (by omega)) (Nat.mul_le_mul_left 3 hjJ))
    _ = (J + 1) * k ^ (3 * J) := by simp

omit [DecidableEq iota] in
lemma hits_singleton_iff (i : iota) (t : ℕ) :
    sys.Hits {i} t ↔
      (⟨t % sys.modulus i, Nat.mod_lt _ (sys.modulus_pos i)⟩ :
        Fin (sys.modulus i)) ∈ sys.forbidden i := by
  simp [Hits]

omit [DecidableEq iota] in
lemma hits_iff_forall_singleton (S : Finset iota) (t : ℕ) :
    sys.Hits S t ↔ ∀ i ∈ S, sys.Hits {i} t := by
  simp only [Hits, mem_singleton, forall_eq]

omit [DecidableEq iota] in
lemma intersectionCount_eq_simultaneous (S : Finset iota) (T : ℕ) :
    intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S =
      sys.simultaneousCount S T := by
  classical
  unfold intersectionCount simultaneousCount
  congr 1
  ext t
  simp only [mem_filter, mem_Icc]
  exact and_congr_right fun _ ↦ (sys.hits_iff_forall_singleton S t).symm

omit [DecidableEq iota] in
lemma avoidanceCount_eq_survivorCount (I : Finset iota) (T : ℕ) :
    avoidanceCount (Finset.Icc 1 T) I (fun i t ↦ sys.Hits {i} t) =
      sys.survivorCount I T := by
  rfl

/-- The elementary logarithmic estimate used in the product lower bound. -/
lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  apply le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  have hid : 1 - (1 - x)⁻¹ = -x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  rw [hid]
  apply (le_div_iff₀ hpos).2
  nlinarith

omit [DecidableEq iota] in
/-- If every forbidden density is at most one half, the complementary product
is at least `exp (-2 λ)`. -/
lemma exp_neg_two_totalDensity_le_avoidanceProduct (I : Finset iota)
    (hhalf : ∀ i ∈ I, sys.density i ≤ 1 / 2) :
    Real.exp (-2 * sys.totalDensity I) ≤ sys.avoidanceProduct I := by
  classical
  have hfactor : ∀ i ∈ I, 0 < 1 - sys.density i := by
    intro i hi
    have := hhalf i hi
    linarith
  have hlog : -2 * sys.totalDensity I ≤
      ∑ i ∈ I, Real.log (1 - sys.density i) := by
    rw [totalDensity, mul_sum]
    exact sum_le_sum fun i hi ↦
      neg_two_mul_le_log_one_sub (sys.density_nonneg i) (hhalf i hi)
  rw [← Real.log_prod (fun i hi ↦ (hfactor i hi).ne'), ← avoidanceProduct] at hlog
  exact (Real.exp_le_exp.mpr hlog).trans_eq
    (Real.exp_log (Finset.prod_pos hfactor))

/-- Bonferroni plus the exact CRT discrepancies, before estimating the
elementary-symmetric tail. -/
lemma densityTruncation_sub_error_le_survivorCount (I : Finset iota)
    (T J : ℕ) (hJ : Odd J) :
    (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J ≤
      sys.survivorCount I T := by
  classical
  let trunc : Finset (Finset iota) := I.powerset.filter fun S ↦ #S ≤ J
  have hbonfZ := odd_bonferroni_lower (Finset.Icc 1 T) I
    (fun i t ↦ sys.Hits {i} t) hJ
  rw [sys.avoidanceCount_eq_survivorCount I T] at hbonfZ
  have hbonfR :
      (∑ S ∈ trunc, (-1 : ℝ) ^ #S *
        (intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ)) ≤
        (sys.survivorCount I T : ℝ) := by
    dsimp [trunc]
    exact_mod_cast hbonfZ
  calc
    (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J =
        ∑ S ∈ trunc, ((-1 : ℝ) ^ #S * (T : ℝ) *
          (∏ i ∈ S, sys.density i) - sys.forbiddenProduct S) := by
            simp only [densityTruncation, sieveError, trunc, Nat.cast_sum, mul_sum,
              sum_sub_distrib]
            ring_nf
    _ ≤ ∑ S ∈ trunc, (-1 : ℝ) ^ #S *
        (intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) := by
      apply sum_le_sum
      intro S hS
      have hd := sys.simultaneousCount_discrepancy S T
      rw [← sys.intersectionCount_eq_simultaneous S T] at hd
      have hd' :
          |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i| ≤ sys.forbiddenProduct S := by
        calc
          |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i| =
              |(intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
                (T : ℝ) * sys.forbiddenProduct S / sys.combinedModulus S| := by
                  rw [sys.densityProduct_eq S, mul_div_assoc]
          _ ≤ sys.forbiddenProduct S := hd
      have habs :
          |(-1 : ℝ) ^ #S *
            ((intersectionCount (Finset.Icc 1 T) (fun i t ↦ sys.Hits {i} t) S : ℝ) -
              (T : ℝ) * ∏ i ∈ S, sys.density i)| ≤ sys.forbiddenProduct S := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hd'
      have hlower := (abs_le.mp habs).1
      nlinarith
    _ ≤ (sys.survivorCount I T : ℝ) := hbonfR

/-- Lemma 1 in reusable finite-index form. -/
theorem finiteSieve_lower (I : Finset iota) (T : ℕ) {J : ℕ} (hJ : Odd J) :
    (T : ℝ) * (sys.avoidanceProduct I -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
      sys.survivorCount I T := by
  have hodd := sys.odd_densityTruncation_bounds I hJ
  have he := sys.elementaryDensity_le_pow_div_factorial I (J + 1)
  have htrunc : sys.avoidanceProduct I -
      sys.totalDensity I ^ (J + 1) / (J + 1).factorial ≤
        sys.densityTruncation I J := by
    linarith
  calc
    (T : ℝ) * (sys.avoidanceProduct I -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
        (T : ℝ) * sys.densityTruncation I J - sys.sieveError I J := by
          gcongr
    _ ≤ (sys.survivorCount I T : ℝ) :=
      sys.densityTruncation_sub_error_le_survivorCount I T J hJ

/-- Convenient specialization using `P ≥ exp (-2λ)`. -/
theorem finiteSieve_exp_lower (I : Finset iota) (T : ℕ) {J : ℕ} (hJ : Odd J)
    (hhalf : ∀ i ∈ I, sys.density i ≤ 1 / 2) :
    (T : ℝ) * (Real.exp (-2 * sys.totalDensity I) -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
      sys.survivorCount I T := by
  calc
    (T : ℝ) * (Real.exp (-2 * sys.totalDensity I) -
        sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J ≤
        (T : ℝ) * (sys.avoidanceProduct I -
          sys.totalDensity I ^ (J + 1) / (J + 1).factorial) - sys.sieveError I J := by
            gcongr
            exact sys.exp_neg_two_totalDensity_le_avoidanceProduct I hhalf
    _ ≤ (sys.survivorCount I T : ℝ) := sys.finiteSieve_lower I T hJ

end ResidueSystem

end Erdos1095.Sieve


/-! Adapted from Ethan Yang, erdos-1095-lean, Erdos1095/Arithmetic.
    Copyright 2026 Ethan Yang under Apache-2.0. Imports consolidated. -/

/-!
# Exact Lucas criteria used by Erdős 1095

This file packages Lucas's theorem in the two forms used by the construction.
The main statement, `prime_not_dvd_choose_of_lt_sq`, says that when the lower
entry has only two base-`p` digits, divisibility is decided by the two
corresponding digits of the upper entry.  There is no bound on the upper entry.
-/

namespace Erdos1095

open Finset

/-- A binomial coefficient whose upper entry is a base-`p` digit is nonzero
modulo `p` exactly when the lower digit is no larger. -/
theorem prime_not_dvd_choose_digit {p a b : ℕ} (hp : p.Prime) (ha : a < p) :
    ¬ p ∣ a.choose b ↔ b ≤ a := by
  constructor
  · contrapose!
    exact fun hab ↦ by simp [Nat.choose_eq_zero_of_lt hab]
  · intro hba hdvd
    have hpos : 0 < a.choose b := Nat.choose_pos hba
    have hfac : 0 < (a.choose b).factorization p :=
      hp.factorization_pos_of_dvd hpos.ne' hdvd
    rw [Nat.factorization_choose_eq_zero_of_lt ha] at hfac
    exact (Nat.not_lt_zero _ hfac)

/-- Full Lucas digit criterion, stated without an artificial upper bound on
`n`.  It is enough to bound `k` by `p ^ a`: all higher digits of `k` vanish,
and the leading binomial coefficient in the iterated Lucas congruence is one. -/
theorem prime_not_dvd_choose_iff_digits {p n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) :
    ¬ p ∣ n.choose k ↔
      ∀ i < a, k / p ^ i % p ≤ n / p ^ i % p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hLucas := Choose.choose_modEq_choose_mul_prod_range_choose
    (n := n) (k := k) (p := p) a
  have hLucasNat :
      n.choose k ≡
        (n / p ^ a).choose (k / p ^ a) *
          ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    exact_mod_cast hLucas
  have hkdiv : k / p ^ a = 0 := Nat.div_eq_of_lt hk
  have hmod :
      n.choose k ≡
        ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    simpa [hkdiv] using hLucasNat
  have hprod :
      ¬ p ∣ ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) ↔
        ∀ i ∈ Finset.range a, ¬ p ∣ (n / p ^ i % p).choose (k / p ^ i % p) := by
    rw [hp.prime.dvd_finset_prod_iff]
    push_neg
    constructor <;> intro h <;> exact h
  rw [not_iff_not.mpr (hmod.dvd_iff dvd_rfl), hprod]
  simp only [Finset.mem_range]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _hi
  exact prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)

/-- Two-digit Lucas criterion.  If `k < p²`, then `p` does not divide
`n.choose k` iff both base-`p` digits of `k` are bounded by the matching
digits of `n`.  Higher digits of `n` are irrelevant. -/
theorem prime_not_dvd_choose_of_lt_sq {p n k : ℕ} (hp : p.Prime) (hk : k < p ^ 2) :
    ¬ p ∣ n.choose k ↔
      k % p ≤ n % p ∧ k / p % p ≤ n / p % p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hLucas := Choose.choose_modEq_choose_mul_prod_range_choose
    (n := n) (k := k) (p := p) 2
  have hLucasNat :
      n.choose k ≡
        (n / p ^ 2).choose (k / p ^ 2) *
          ∏ i ∈ Finset.range 2, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    exact_mod_cast hLucas
  have hmod :
      n.choose k ≡
        (n % p).choose (k % p) * (n / p % p).choose (k / p % p) [MOD p] := by
    have hkdiv : k / (p * p) = 0 := Nat.div_eq_of_lt (by simpa [pow_two] using hk)
    simpa [Finset.prod_range_succ, Nat.div_eq_of_lt hk, pow_two,
      Nat.div_div_eq_div_mul, hkdiv, mul_comm] using hLucasNat
  rw [not_iff_not.mpr (hmod.dvd_iff dvd_rfl)]
  rw [hp.dvd_mul, not_or]
  constructor
  · intro h
    exact ⟨(prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mp h.1,
      (prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mp h.2⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨(prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mpr h₀,
      (prime_not_dvd_choose_digit hp (Nat.mod_lt _ hp.pos)).mpr h₁⟩

/-- The middle-prime specialization.  Its units digit is automatically
maximal, so only the coefficient of `p` matters. -/
theorem prime_not_dvd_choose_middle {p n k u : ℕ} (hp : p.Prime)
    (hk : k < p ^ 2) (hku : k / p = u) (hn₀ : n % p = p - 1) :
    ¬ p ∣ n.choose k ↔ u ≤ n / p % p := by
  have hu : u < p := by
    rw [← hku, Nat.div_lt_iff_lt_mul hp.pos]
    simpa [pow_two] using hk
  rw [prime_not_dvd_choose_of_lt_sq hp hk, hku]
  rw [Nat.mod_eq_of_lt hu]
  have hkmod : k % p < p := Nat.mod_lt _ hp.pos
  have hp0 : 0 < p := hp.pos
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨by simpa [hn₀] using (Nat.le_pred_of_lt hkmod), h⟩

/-- The removed-prime specialization for `k = p + v`, with `v < p`.
The acceptable residues are precisely those whose units digit is at least
`v` and whose next digit is nonzero. -/
theorem prime_not_dvd_choose_removed {p n k v : ℕ} (hp : p.Prime)
    (hv : v < p) (hk : k = p + v) :
    ¬ p ∣ n.choose k ↔ v ≤ n % p ∧ 1 ≤ n / p % p := by
  have hklt : k < p ^ 2 := by
    rw [hk, pow_two]
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  rw [prime_not_dvd_choose_of_lt_sq hp hklt]
  have hp0 : 0 < p := hp.pos
  have hmod : (p + v) % p = v := by
    simp [Nat.mod_eq_of_lt hv]
  have hdiv : (p + v) / p = 1 := by
    rw [Nat.add_div_of_dvd_right (dvd_refl p), Nat.div_self hp.pos,
      Nat.div_eq_of_lt hv, add_zero]
  rw [hk, hmod, hdiv, Nat.mod_eq_of_lt hp.one_lt]

end Erdos1095


/-!
# Exact forbidden-residue counts

The sieve for Erdős 1095 uses one residue space for each relevant prime.
For middle primes there are `u` forbidden classes modulo `p`.  For removed
primes, the acceptable base-`p` digit pairs number `(p-v)(p-1)`, so the
complement has `p² - (p-v)(p-1)` classes modulo `p²`.  The definitions below
also incorporate the invertible linear/affine changes of variable used by the
construction, rather than merely counting an unrelated model set.
-/

namespace Erdos1095

open Finset

/-- The middle-prime forbidden multipliers: multiplication by `c` lands in
the ordinary representatives `1, ..., u` modulo `p`. -/
noncomputable def middleForbidden (p u : ℕ) (c : (ZMod p)ˣ) : Finset (ZMod p) :=
  (Finset.Icc 1 u).image fun (r : ℕ) ↦ (↑(c⁻¹) : ZMod p) * (r : ZMod p)

/-- Multiplication by a unit and reduction modulo `p` do not change the
`u`-element count. -/
theorem card_middleForbidden {p u : ℕ} (hu : u < p)
    (c : (ZMod p)ˣ) : (middleForbidden p u c).card = u := by
  rw [middleForbidden, Finset.card_image_iff.mpr]
  · simp
  intro a ha b hb hab
  have hab' : (a : ZMod p) = (b : ZMod p) := by
    calc
      (a : ZMod p) = (↑c : ZMod p) * ((↑(c⁻¹) : ZMod p) * (a : ZMod p)) := by
        simp
      _ = (↑c : ZMod p) * ((↑(c⁻¹) : ZMod p) * (b : ZMod p)) :=
        congrArg (fun z : ZMod p ↦ (↑c : ZMod p) * z) hab
      _ = (b : ZMod p) := by simp
  have ha_lt : a < p := lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hu
  have hb_lt : b < p := lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 hu
  have hval := congrArg ZMod.val hab'
  simpa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] using hval

/-- Membership form of the middle-prime construction. -/
theorem mem_middleForbidden_iff {p u : ℕ} (hp : p.Prime) (hu : u < p)
    (c : (ZMod p)ˣ) (t : ZMod p) :
    t ∈ middleForbidden p u c ↔ ((↑c : ZMod p) * t).val ∈ Finset.Icc 1 u := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rw [middleForbidden, Finset.mem_image]
    rintro ⟨r, hr, rfl⟩
    have hr_lt : r < p := lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 hu
    simpa [ZMod.val_natCast_of_lt hr_lt] using hr
  · intro ht
    rw [middleForbidden, Finset.mem_image]
    let r := ((↑c : ZMod p) * t).val
    have hr_lt : r < p := ZMod.val_lt ((↑c : ZMod p) * t)
    refine ⟨r, ht, ?_⟩
    have hrCast : (r : ZMod p) = (↑c : ZMod p) * t := by
      exact ZMod.natCast_zmod_val ((↑c : ZMod p) * t)
    rw [hrCast]
    simp

/-- The two independent digit intervals that describe acceptable residues for
a removed prime. -/
def topDigitPairs (p v : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc v (p - 1) ×ˢ Finset.Icc 1 (p - 1)

/-- Encode the units and `p`-digits as a residue modulo `p²`. -/
def topEncode (p : ℕ) (ab : ℕ × ℕ) : ZMod (p ^ 2) :=
  (ab.1 + p * ab.2 : ℕ)

/-- Acceptable residues for the upper binomial entry, before the affine
change from `n` to the multiplier `t`. -/
noncomputable def topAllowedResidues (p v : ℕ) : Finset (ZMod (p ^ 2)) :=
  (topDigitPairs p v).image (topEncode p)

theorem card_topDigitPairs {p v : ℕ} (hp : 0 < p) (hv : v < p) :
    (topDigitPairs p v).card = (p - v) * (p - 1) := by
  simp [topDigitPairs, Finset.card_product, Nat.card_Icc]
  omega

/-- Distinct bounded digit pairs give distinct residues modulo `p²`. -/
theorem topEncode_injOn {p v : ℕ} (hp : 0 < p) :
    Set.InjOn (topEncode p) (topDigitPairs p v) := by
  intro a ha b hb hab
  rcases Finset.mem_product.mp ha with ⟨ha₀mem, ha₁mem⟩
  rcases Finset.mem_product.mp hb with ⟨hb₀mem, hb₁mem⟩
  have hpred : p - 1 < p := Nat.sub_lt hp zero_lt_one
  have ha₀ : a.1 < p := (Finset.mem_Icc.mp ha₀mem).2.trans_lt hpred
  have ha₁ : a.2 < p := (Finset.mem_Icc.mp ha₁mem).2.trans_lt hpred
  have hb₀ : b.1 < p := (Finset.mem_Icc.mp hb₀mem).2.trans_lt hpred
  have hb₁ : b.2 < p := (Finset.mem_Icc.mp hb₁mem).2.trans_lt hpred
  have bound (x y : ℕ) (hx : x < p) (hy : y < p) : x + p * y < p ^ 2 := by
    calc
      x + p * y < p + p * y := Nat.add_lt_add_right hx _
      _ = p * (y + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hy)
      _ = p ^ 2 := by ring
  have haBound : a.1 + p * a.2 < p ^ 2 := bound _ _ ha₀ ha₁
  have hbBound : b.1 + p * b.2 < p ^ 2 := bound _ _ hb₀ hb₁
  have hval := congrArg ZMod.val hab
  simp only [topEncode, ZMod.val_natCast_of_lt haBound,
    ZMod.val_natCast_of_lt hbBound] at hval
  have hfirst := congrArg (fun z : ℕ ↦ z % p) hval
  have hsecond := congrArg (fun z : ℕ ↦ z / p) hval
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₀,
    Nat.mod_eq_of_lt hb₀] at hfirst
  simp [Nat.add_mul_div_left, Nat.div_eq_of_lt ha₀,
    Nat.div_eq_of_lt hb₀, hp] at hsecond
  apply Prod.ext
  · exact hfirst
  · exact hsecond

theorem card_topAllowedResidues {p v : ℕ} (hp : 0 < p) (hv : v < p) :
    (topAllowedResidues p v).card = (p - v) * (p - 1) := by
  rw [topAllowedResidues, Finset.card_image_iff.mpr (topEncode_injOn hp),
    card_topDigitPairs hp hv]

/-- Pull the acceptable residues back through `n = m*t - 1`.  The unit `m`
is the residue class of the construction modulus modulo `p²`. -/
noncomputable def topAllowedMultipliers (p v : ℕ) (m : (ZMod (p ^ 2))ˣ) :
    Finset (ZMod (p ^ 2)) :=
  (topAllowedResidues p v).image fun n ↦ (↑(m⁻¹) : ZMod (p ^ 2)) * (n + 1)

theorem card_topAllowedMultipliers {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topAllowedMultipliers p v m).card = (p - v) * (p - 1) := by
  rw [topAllowedMultipliers, Finset.card_image_iff.mpr, card_topAllowedResidues hp hv]
  intro a _ha b _hb hab
  have habplus : a + 1 = b + 1 := by
    calc
      a + 1 = (↑m : ZMod (p ^ 2)) * ((↑(m⁻¹) : ZMod (p ^ 2)) * (a + 1)) := by
        simp
      _ = (↑m : ZMod (p ^ 2)) * ((↑(m⁻¹) : ZMod (p ^ 2)) * (b + 1)) :=
        congrArg (fun z : ZMod (p ^ 2) ↦ (↑m : ZMod (p ^ 2)) * z) hab
      _ = b + 1 := by simp
  exact add_right_cancel habplus

/-- The actual forbidden multipliers modulo `p²`. -/
noncomputable def topForbidden (p v : ℕ) (hp : 0 < p) (m : (ZMod (p ^ 2))ˣ) :
    Finset (ZMod (p ^ 2)) := by
  letI : NeZero p := ⟨hp.ne'⟩
  exact Finset.univ \ topAllowedMultipliers p v m

/-- Exact removed-prime count from the prose proof. -/
theorem card_topForbidden {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topForbidden p v hp m).card = p ^ 2 - (p - v) * (p - 1) := by
  letI : NeZero p := ⟨hp.ne'⟩
  simp [topForbidden, Finset.card_sdiff, card_topAllowedMultipliers hp hv, ZMod.card]

/-- Algebraic form of the count used in the density calculation. -/
theorem card_topForbidden_eq {p v : ℕ} (hp : 0 < p) (hv : v < p)
    (m : (ZMod (p ^ 2))ˣ) :
    (topForbidden p v hp m).card = p * v + p - v := by
  rw [card_topForbidden hp hv]
  have hprod : (p - v) * (p - 1) ≤ p ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul (Nat.sub_le p v) (Nat.sub_le p 1)
  apply (Nat.sub_eq_iff_eq_add' hprod).2
  symm
  calc
    (p - v) * (p - 1) + (p * v + p - v)
        = (p - v) * (p - 1) + (p * v + (p - v)) := by
            rw [Nat.add_sub_assoc hv.le]
    _ = p * v + ((p - v) * (p - 1) + (p - v)) := by ac_rfl
    _ = p * v + (p - v) * ((p - 1) + 1) := by rw [mul_add, mul_one]
    _ = p * v + (p - v) * p := by rw [Nat.sub_add_cancel hp]
    _ = (p - v) * p + p * v := by ac_rfl
    _ = p * ((p - v) + v) := by ring
    _ = p * p := by rw [Nat.sub_add_cancel hv.le]
    _ = p ^ 2 := by ring

end Erdos1095


/-!
# Adapters from the construction to the forbidden residue sets

The counting lemmas in `ResidueCounts` are useful to the sieve only after the
model residue sets are identified with actual divisibility of
`Nat.choose (M*t-1) k`.  This file supplies those load-bearing iff bridges.
-/

namespace Erdos1095

open Finset

/-- Dividing `p*c*t-1` by `p` removes the maximal units digit. -/
theorem mul_sub_one_div {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) / p = c * t - 1 := by
  have hp1 : 1 ≤ p := hp
  have hdecomp : p * c * t - 1 = p * (c * t - 1) + (p - 1) := by
    calc
      p * c * t - 1 = p * (c * t) - 1 := by simp [mul_assoc]
      _ = p * ((c * t - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hct]
      _ = (p * (c * t - 1) + p) - 1 := by rw [mul_add, mul_one]
      _ = p * (c * t - 1) + (p - 1) := Nat.add_sub_assoc hp1 _
  rw [hdecomp, Nat.add_div_of_dvd_right (dvd_mul_right p (c * t - 1)),
    Nat.mul_div_cancel_left _ hp, Nat.div_eq_of_lt (Nat.sub_lt hp zero_lt_one), add_zero]

/-- The units digit of `p*c*t-1` is maximal. -/
theorem mul_sub_one_mod {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) % p = p - 1 := by
  have hp1 : 1 ≤ p := hp
  have hdecomp : p * c * t - 1 = p * (c * t - 1) + (p - 1) := by
    calc
      p * c * t - 1 = p * (c * t) - 1 := by simp [mul_assoc]
      _ = p * ((c * t - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hct]
      _ = (p * (c * t - 1) + p) - 1 := by rw [mul_add, mul_one]
      _ = p * (c * t - 1) + (p - 1) := Nat.add_sub_assoc hp1 _
  rw [hdecomp, Nat.add_mod]
  simp [Nat.mod_eq_of_lt (Nat.sub_lt hp zero_lt_one)]

/-- If `p^a` divides `M`, all the first `a` base-`p` digits of `M*t-1`
are maximal. -/
theorem max_digits_of_pow_dvd {p M t n a : ℕ} (hp : p.Prime)
    (hpow : p ^ a ∣ M) (hpos : 0 < M * t) (hn : n = M * t - 1) :
    ∀ i < a, n / p ^ i % p = p - 1 := by
  induction a generalizing M n with
  | zero => simp
  | succ a ih =>
      obtain ⟨d, hd⟩ := hpow
      let c := p ^ a * d
      have hM : M = p * c := by
        rw [hd]
        simp only [c, pow_succ]
        ring
      have hct : 0 < c * t := by
        apply Nat.pos_of_mul_pos_left
        simpa [hM, mul_assoc] using hpos
      have hn₀ : n % p = p - 1 := by
        rw [hn, hM]
        exact mul_sub_one_mod hp.pos hct
      have hndiv : n / p = c * t - 1 := by
        rw [hn, hM]
        exact mul_sub_one_div hp.pos hct
      have hcPow : p ^ a ∣ c := dvd_mul_right _ _
      intro i hi
      cases i with
      | zero => simpa using hn₀
      | succ i =>
          have hi' : i < a := Nat.succ_lt_succ_iff.mp hi
          have hrec := ih hcPow hct rfl i hi'
          rw [pow_succ, mul_comm (p ^ i) p, ← Nat.div_div_eq_div_mul, hndiv]
          exact hrec

/-- Concrete small-prime adapter: the extra prime power in the modified
modulus makes `p` automatically absent from the binomial coefficient. -/
theorem prime_not_dvd_choose_mul_sub_one {p M t n k a : ℕ} (hp : p.Prime)
    (hk : k < p ^ a) (hpow : p ^ a ∣ M) (hpos : 0 < M * t)
    (hn : n = M * t - 1) :
    ¬ p ∣ n.choose k := by
  apply (prime_not_dvd_choose_iff_digits hp hk).2
  intro i hi
  rw [max_digits_of_pow_dvd hp hpow hpos hn i hi]
  exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)

/-- Subtracting one modulo `p` turns the strict upper bound on the resulting
representative into the interval `{1,…,u}` for the original representative. -/
theorem val_sub_one_lt_iff_mem_Icc {p u : ℕ} (hp : p.Prime) (hu : u < p)
    (z : ZMod p) :
    (z - 1).val < u ↔ z.val ∈ Finset.Icc 1 u := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  by_cases hz : z = 0
  · subst z
    have hneg : ((0 : ZMod p) - 1).val = p - 1 := by
      rw [zero_sub, ZMod.neg_val]
      simp [ZMod.val_one p]
    rw [hneg]
    simp only [ZMod.val_zero, Finset.mem_Icc]
    omega
  · have hzpos : 0 < z.val := ZMod.val_pos.mpr hz
    have hone : (1 : ZMod p).val ≤ z.val := by
      rw [ZMod.val_one p]
      omega
    rw [ZMod.val_sub hone, ZMod.val_one p]
    simp only [Finset.mem_Icc]
    omega

/-- Abstract middle-prime adapter.  The two hypotheses state the units digit
and next digit of the actual natural upper entry. -/
theorem prime_dvd_choose_iff_middleForbidden {p n k u t : ℕ}
    (hp : p.Prime) (hk : k < p ^ 2) (hku : k / p = u) (hu : u < p)
    (c : (ZMod p)ˣ) (hn₀ : n % p = p - 1)
    (hn₁ : n / p % p = (((↑c : ZMod p) * (t : ZMod p)) - 1).val) :
    p ∣ n.choose k ↔ (t : ZMod p) ∈ middleForbidden p u c := by
  have hLucas := prime_not_dvd_choose_middle hp hk hku hn₀
  have hdvd : p ∣ n.choose k ↔ n / p % p < u := by
    simpa only [not_not, not_le] using not_congr hLucas
  rw [hdvd, hn₁, val_sub_one_lt_iff_mem_Icc hp hu]
  exact (mem_middleForbidden_iff hp hu c (t : ZMod p)).symm

/-- The first two digits of `p*c*t-1`, with no modular abstraction left. -/
theorem mul_sub_one_digits {p c t : ℕ} (hp : 0 < p) (hct : 0 < c * t) :
    (p * c * t - 1) % p = p - 1 ∧
      (p * c * t - 1) / p % p = (c * t - 1) % p := by
  exact ⟨mul_sub_one_mod hp hct, by rw [mul_sub_one_div hp hct]⟩

/-- Fully concrete middle-prime bridge for `n = M*t-1` and `M = p*c₀`.
The supplied unit is exactly the nonzero residue of `c₀` modulo `p`. -/
theorem prime_dvd_choose_iff_middleForbidden_mul {p M c₀ t n k u : ℕ}
    (hp : p.Prime) (hk : k < p ^ 2) (hku : k / p = u) (hu : u < p)
    (c : (ZMod p)ˣ) (hM : M = p * c₀) (hpos : 0 < M * t)
    (hn : n = M * t - 1) (hc : (c₀ : ZMod p) = (c : ZMod p)) :
    p ∣ n.choose k ↔ (t : ZMod p) ∈ middleForbidden p u c := by
  have hct : 0 < c₀ * t := by
    apply Nat.pos_of_mul_pos_left
    simpa [hM, mul_assoc] using hpos
  have hdigits := mul_sub_one_digits hp.pos hct
  have hn₀ : n % p = p - 1 := by
    rw [hn, hM]
    simpa [mul_assoc] using hdigits.1
  have hn₁ : n / p % p = (((↑c : ZMod p) * (t : ZMod p)) - 1).val := by
    rw [hn, hM]
    rw [show (p * c₀ * t - 1) / p % p = (c₀ * t - 1) % p from hdigits.2]
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_sub hct]
    push_cast
    rw [hc]
  exact prime_dvd_choose_iff_middleForbidden hp hk hku hu c hn₀ hn₁

/-- The lowest two base-`p` digits reconstruct reduction modulo `p²`. -/
theorem mod_sq_eq_twoDigits {p n : ℕ} :
    n % p ^ 2 = n % p + p * (n / p % p) := by
  rw [pow_two]
  calc
    n % (p * p) = n % (p * p) % p + p * (n % (p * p) / p) :=
      (Nat.mod_add_div (n % (p * p)) p).symm
    _ = n % p + p * (n / p % p) := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_right p p), Nat.mod_mul_right_div_self]

/-- Equality with an encoded residue is equivalent to equality of both
base-`p` digits. -/
theorem natCast_eq_topEncode_iff {p n a b : ℕ} (hp : 0 < p)
    (ha : a < p) (hb : b < p) :
    (n : ZMod (p ^ 2)) = topEncode p (a, b) ↔
      n % p = a ∧ n / p % p = b := by
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hab : a + p * b < p ^ 2 := by
    calc
      a + p * b < p + p * b := Nat.add_lt_add_right ha _
      _ = p * (b + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hb)
      _ = p ^ 2 := by ring
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    simp only [topEncode, ZMod.val_natCast, ZMod.val_natCast_of_lt hab] at hval
    constructor
    · calc
        n % p = n % p ^ 2 % p := by
          symm
          exact Nat.mod_mod_of_dvd n (dvd_pow_self p (by norm_num))
        _ = (a + p * b) % p := by rw [hval]
        _ = a := by simp [Nat.mod_eq_of_lt ha]
    · calc
        n / p % p = n % (p * p) / p :=
          (Nat.mod_mul_right_div_self n p p).symm
        _ = n % p ^ 2 / p := by rw [pow_two]
        _ = (a + p * b) / p := by rw [hval]
        _ = b := by simp [Nat.add_mul_div_left, Nat.div_eq_of_lt ha, hp]
  · rintro ⟨h₀, h₁⟩
    apply ZMod.val_injective (p ^ 2)
    simp only [topEncode, ZMod.val_natCast, ZMod.val_natCast_of_lt hab]
    rw [mod_sq_eq_twoDigits, h₀, h₁]

/-- Explicit witness form for membership in the affine pullback of the
acceptable top-prime digit pairs. -/
theorem mem_topAllowedMultipliers_iff {p v : ℕ} (m : (ZMod (p ^ 2))ˣ)
    (t : ZMod (p ^ 2)) :
    t ∈ topAllowedMultipliers p v m ↔
      ∃ a ∈ Finset.Icc v (p - 1), ∃ b ∈ Finset.Icc 1 (p - 1),
        t = (↑(m⁻¹) : ZMod (p ^ 2)) * (topEncode p (a, b) + 1) := by
  constructor
  · rw [topAllowedMultipliers, Finset.mem_image]
    rintro ⟨r, hr, rfl⟩
    rw [topAllowedResidues, Finset.mem_image] at hr
    rcases hr with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [topAllowedMultipliers, Finset.mem_image]
    refine ⟨topEncode p (a, b), ?_, rfl⟩
    rw [topAllowedResidues, Finset.mem_image]
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

theorem not_mem_topForbidden_iff {p v : ℕ} (hp : 0 < p)
    (m : (ZMod (p ^ 2))ˣ) (t : ZMod (p ^ 2)) :
    t ∉ topForbidden p v hp m ↔ t ∈ topAllowedMultipliers p v m := by
  simp [topForbidden]

/-- Fully concrete removed-prime bridge.  `m` is the unit represented by the
construction modulus `M` modulo `p²`. -/
theorem prime_dvd_choose_iff_topForbidden_mul {p M t n k v : ℕ}
    (hp : p.Prime) (hv : v < p) (hk : k = p + v)
    (m : (ZMod (p ^ 2))ˣ) (hM : (M : ZMod (p ^ 2)) = (m : ZMod (p ^ 2)))
    (hpos : 0 < M * t) (hn : n = M * t - 1) :
    p ∣ n.choose k ↔ (t : ZMod (p ^ 2)) ∈ topForbidden p v hp.pos m := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hncast : (n : ZMod (p ^ 2)) = (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) - 1 := by
    rw [hn, Nat.cast_sub hpos]
    push_cast
    rw [hM]
  have hnondiv : ¬ p ∣ n.choose k ↔ (t : ZMod (p ^ 2)) ∉ topForbidden p v hp.pos m := by
    rw [prime_not_dvd_choose_removed hp hv hk, not_mem_topForbidden_iff hp.pos]
    constructor
    · rintro ⟨h₀, h₁⟩
      rw [mem_topAllowedMultipliers_iff]
      let a := n % p
      let b := n / p % p
      have ha : a ∈ Finset.Icc v (p - 1) := by
        refine Finset.mem_Icc.mpr ⟨h₀, ?_⟩
        exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
      have hb : b ∈ Finset.Icc 1 (p - 1) := by
        refine Finset.mem_Icc.mpr ⟨h₁, ?_⟩
        exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
      have hencode : (n : ZMod (p ^ 2)) = topEncode p (a, b) :=
        (natCast_eq_topEncode_iff hp.pos (Nat.mod_lt _ hp.pos)
          (Nat.mod_lt _ hp.pos)).mpr ⟨rfl, rfl⟩
      refine ⟨a, ha, b, hb, ?_⟩
      have hplus : (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) =
          topEncode p (a, b) + 1 := by
        rw [← hencode, hncast]
        ring
      calc
        (t : ZMod (p ^ 2)) = (↑(m⁻¹) : ZMod (p ^ 2)) *
            ((m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) := by simp
        _ = (↑(m⁻¹) : ZMod (p ^ 2)) * (topEncode p (a, b) + 1) := by rw [hplus]
    · intro ht
      rw [mem_topAllowedMultipliers_iff] at ht
      rcases ht with ⟨a, ha, b, hb, ht⟩
      have hmt : (m : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) =
          topEncode p (a, b) + 1 := by
        rw [ht]
        simp
      have hnencode : (n : ZMod (p ^ 2)) = topEncode p (a, b) := by
        rw [hncast, hmt]
        ring
      have hdigits := (natCast_eq_topEncode_iff hp.pos
        (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 (Nat.sub_lt hp.pos zero_lt_one))
        (lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 (Nat.sub_lt hp.pos zero_lt_one))).mp hnencode
      exact ⟨hdigits.1.symm ▸ (Finset.mem_Icc.mp ha).1,
        hdigits.2.symm ▸ (Finset.mem_Icc.mp hb).1⟩
  simpa only [not_not] using not_congr hnondiv

end Erdos1095

namespace Erdos1095.Effective

open Finset Sieve

noncomputable section

private def primeProduct (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

private lemma primeProduct_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < primeProduct P :=
  Finset.prod_pos fun p hp => (hP p hp).pos

private lemma primeProduct_dvd_lcm {k : ℕ} {P : Finset ℕ} (hP : P ⊆ k.primesLE) :
    primeProduct P ∣ Nat.lcmUpto k := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    change IsRelPrime p q
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.mem_primesLE.mp (hP hp)).2 (Nat.mem_primesLE.mp (hP hq)).2).mpr hpq)
  · intro p hp
    have hp' := Nat.mem_primesLE.mp (hP hp)
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp'.2.one_le, hp'.1⟩)

private lemma factorization_primeProduct {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (p : ℕ) : (primeProduct P).factorization p = if p ∈ P then 1 else 0 := by
  rw [primeProduct, Nat.factorization_prod_apply (fun q hq => (hP q hq).ne_zero)]
  calc
    _ = ∑ q ∈ P, if q = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hP q hq).factorization]
      simp [Finsupp.single_apply]
    _ = _ := by simp [eq_comm]

private def sievePrimes (k y : ℕ) : Finset ℕ := k.primesLE \ y.primesLE

private structure Ready (k y : ℕ) (P : Finset ℕ) : Prop where
  removed_active : P ⊆ sievePrimes k y
  removed_top : ∀ p ∈ P, k < 2 * p
  active_square : ∀ p ∈ sievePrimes k y, k < p * p

private def modifiedModulus (k y : ℕ) (P : Finset ℕ) : ℕ :=
  (Nat.lcmUpto k * primeProduct y.primesLE) / primeProduct P

variable {k y : ℕ} {P : Finset ℕ}

private lemma removed_prime (h : Ready k y P) {p : ℕ} (hp : p ∈ P) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (h.removed_active hp)).1).2

private lemma removedProduct_dvd (h : Ready k y P) :
    primeProduct P ∣ Nat.lcmUpto k :=
  primeProduct_dvd_lcm (fun _ hp => (Finset.mem_sdiff.mp (h.removed_active hp)).1)

private lemma smallProduct_pos (y : ℕ) : 0 < primeProduct y.primesLE :=
  primeProduct_pos fun _ hp => (Nat.mem_primesLE.mp hp).2

private lemma modifiedModulus_mul (h : Ready k y P) :
    modifiedModulus k y P * primeProduct P = Nat.lcmUpto k * primeProduct y.primesLE :=
  Nat.div_mul_cancel ((removedProduct_dvd h).trans (dvd_mul_right _ _))

private lemma modifiedModulus_pos (h : Ready k y P) : 0 < modifiedModulus k y P := by
  by_contra! he
  have hmul := modifiedModulus_mul h
  rw [Nat.le_zero.mp he, zero_mul] at hmul
  exact (Nat.mul_pos (Nat.lcmUpto_pos k) (smallProduct_pos y)).ne' hmul.symm

private lemma factorization_modifiedModulus (h : Ready k y P) {p : ℕ} (hp : p.Prime) :
    (modifiedModulus k y P).factorization p =
      p.log k + (if p ∈ y.primesLE then 1 else 0) - (if p ∈ P then 1 else 0) := by
  rw [modifiedModulus, Nat.factorization_div ((removedProduct_dvd h).trans (dvd_mul_right _ _)),
    Nat.factorization_mul (Nat.lcmUpto_ne_zero k) (smallProduct_pos y).ne',
    Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Nat.factorization_lcmUpto k hp,
    factorization_primeProduct (fun _ hq => (Nat.mem_primesLE.mp hq).2),
    factorization_primeProduct (fun _ hq => removed_prime h hq)]

private lemma small_pow_dvd_modulus (h : Ready k y P) {p : ℕ} (hp : p ∈ y.primesLE) :
    p ^ (p.log k + 1) ∣ modifiedModulus k y P := by
  have hprime := (Nat.mem_primesLE.mp hp).2
  have hnP : p ∉ P := fun hmem => (Finset.mem_sdiff.mp (h.removed_active hmem)).2 hp
  rw [hprime.pow_dvd_iff_le_factorization (modifiedModulus_pos h).ne',
    factorization_modifiedModulus h hprime, if_pos hp, if_neg hnP, Nat.sub_zero]

private lemma factorization_active (h : Ready k y P) {p : ℕ} (hp : p ∈ sievePrimes k y) :
    (modifiedModulus k y P).factorization p = if p ∈ P then 0 else 1 := by
  have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  rw [factorization_modifiedModulus h hp'.2, if_neg (Finset.mem_sdiff.mp hp).2,
    Nat.log_eq_one_iff'.mpr ⟨hp'.1, h.active_square p hp⟩]
  split <;> decide


/-- Active sieve primes, above the small-prime cutoff. -/
private abbrev SieveIndex (k y : ℕ) := {p : ℕ // p ∈ sievePrimes k y}

private instance (k y : ℕ) : DecidableEq (SieveIndex k y) := Classical.decEq _

private theorem SieveIndex.prime (i : SieveIndex k y) : i.1.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp i.2).1).2

private theorem SieveIndex.le_k (i : SieveIndex k y) : i.1 ≤ k :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp i.2).1).1

private theorem removed_v_lt (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∈ P) :
    k - i.1 < i.1 := by
  have htop := h.removed_top i.1 hi
  omega

/-! The residue construction below generalizes Yang’s Erdos1095/Construction/ForbiddenSystem.lean
    (Copyright 2026 Ethan Yang, Apache-2.0) to arbitrary small and removed prime sets. -/

/-- Translate a set of `ZMod q` residues to the canonical `Fin q`
representation used by the finite sieve. -/
def finResidues {q : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) : Finset (Fin q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  exact s.image fun z ↦ ⟨z.val, z.val_lt⟩

theorem card_finResidues {q : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) :
    #(finResidues hq s) = #s := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [finResidues, Finset.card_image_iff.mpr]
  intro a _ b _ hab
  exact ZMod.val_injective q (Fin.ext_iff.mp hab)

theorem mem_finResidues_mod_iff {q t : ℕ} (hq : 0 < q) (s : Finset (ZMod q)) :
    (⟨t % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ finResidues hq s ↔ (t : ZMod q) ∈ s := by
  letI : NeZero q := ⟨hq.ne'⟩
  constructor
  · rw [finResidues, Finset.mem_image]
    rintro ⟨z, hz, heq⟩
    have hval : z.val = t % q := Fin.ext_iff.mp heq
    have : z = (t : ZMod q) := by
      apply ZMod.val_injective q
      simpa [ZMod.val_natCast] using hval
    simpa [this] using hz
  · intro ht
    rw [finResidues, Finset.mem_image]
    refine ⟨(t : ZMod q), ht, ?_⟩
    apply Fin.ext
    simp [ZMod.val_natCast]

/-- Split a residue modulo `p²` into its high and low base-`p` digits. -/
def finSquareEquiv (p : ℕ) : Fin p × Fin p ≃ Fin (p ^ 2) :=
  (finProdFinEquiv : Fin p × Fin p ≃ Fin (p * p)).trans
    (finCongr (pow_two p).symm)

@[simp] theorem finSquareEquiv_symm_snd_val {p : ℕ} (x : Fin (p ^ 2)) :
    ((finSquareEquiv p).symm x).2.val = x.val % p := by
  simp [finSquareEquiv, finProdFinEquiv]

/-- Lift a set modulo `p` to all of its residue classes modulo `p²`.
The second coordinate is the low digit, so reduction modulo `p` recovers the
original set. -/
def middleLift {p : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    Finset (Fin (p ^ 2)) :=
  ((Finset.univ : Finset (Fin p)) ×ˢ finResidues hp s).map
    (finSquareEquiv p).toEmbedding

theorem card_middleLift {p : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    #(middleLift hp s) = p * #s := by
  rw [middleLift, Finset.card_map, Finset.card_product, card_finResidues]
  simp

theorem mem_middleLift_mod_iff {p t : ℕ} (hp : 0 < p) (s : Finset (ZMod p)) :
    (⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩ : Fin (p ^ 2)) ∈ middleLift hp s ↔
      (t : ZMod p) ∈ s := by
  letI : NeZero p := ⟨hp.ne'⟩
  let x : Fin (p ^ 2) := ⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩
  let ab : Fin p × Fin p := (finSquareEquiv p).symm x
  have hmem : x ∈ middleLift hp s ↔ ab.2 ∈ finResidues hp s := by
    change x ∈ ((Finset.univ : Finset (Fin p)) ×ˢ finResidues hp s).map
      (finSquareEquiv p).toEmbedding ↔ _
    constructor
    · intro hx
      obtain ⟨y, hy, hey⟩ := Finset.mem_map.mp hx
      have hyeq : y = ab := by
        apply (finSquareEquiv p).injective
        simpa [ab] using hey
      rw [hyeq] at hy
      exact (Finset.mem_product.mp hy).2
    · intro hb
      apply Finset.mem_map.mpr
      refine ⟨ab, Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
      simp [ab]
  have hab : ab.2.val = t % p := by
    rw [show ab.2.val = x.val % p from finSquareEquiv_symm_snd_val x]
    dsimp [x]
    exact Nat.mod_mod_of_dvd t (dvd_pow_self p (by norm_num))
  have hbase : ab.2 ∈ finResidues hp s ↔ (ab.2.val : ZMod p) ∈ s := by
    have hm := mem_finResidues_mod_iff (t := ab.2.val) hp s
    simpa [Nat.mod_eq_of_lt ab.2.isLt] using hm
  rw [show (⟨t % p ^ 2, Nat.mod_lt _ (pow_pos hp 2)⟩ : Fin (p ^ 2)) = x from rfl,
    hmem, hbase]
  have hz : (ab.2.val : ZMod p) = (t : ZMod p) := by
    apply ZMod.val_injective p
    simp [ZMod.val_natCast, hab]
  rw [hz]

private theorem middle_factorization (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    (modifiedModulus k y P).factorization i.1 = 1 := by
  rw [factorization_active h i.2, if_neg hrem]

private theorem middle_dvd (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    i.1 ∣ modifiedModulus k y P := by
  rw [i.prime.dvd_iff_one_le_factorization (modifiedModulus_pos h).ne',
    middle_factorization h i hrem]

/-- The natural cofactor `M/p` for a middle prime. -/
def middleCofactor (P : Finset ℕ) (i : SieveIndex k y) : ℕ :=
  modifiedModulus k y P / i.1

theorem modifiedModulus_eq_mul_middleCofactor (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    modifiedModulus k y P = i.1 * middleCofactor P i := by
  exact (Nat.mul_div_cancel' (middle_dvd h i hrem)).symm

private theorem middle_not_dvd_cofactor (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    ¬ i.1 ∣ middleCofactor P i := by
  intro hdvd
  have hp2 : i.1 ^ 2 ∣ modifiedModulus k y P := by
    obtain ⟨d, hd⟩ := hdvd
    refine ⟨d, ?_⟩
    rw [modifiedModulus_eq_mul_middleCofactor h i hrem, hd, pow_two]
    ring
  have := (i.prime.pow_dvd_iff_le_factorization (modifiedModulus_pos h).ne').1 hp2
  rw [middle_factorization h i hrem] at this
  omega

private theorem middleCofactor_coprime (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    Nat.Coprime (middleCofactor P i) i.1 := by
  rw [Nat.coprime_comm, i.prime.coprime_iff_not_dvd]
  exact middle_not_dvd_cofactor h i hrem

/-- The nonzero middle cofactor as a unit modulo `p`. -/
def middleUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∉ P) : (ZMod i.1)ˣ :=
  ZMod.unitOfCoprime (middleCofactor P i) (middleCofactor_coprime h i hrem)

@[simp] theorem coe_middleUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∉ P) :
    ((middleUnit h i hrem : (ZMod i.1)ˣ) : ZMod i.1) = middleCofactor P i :=
  ZMod.coe_unitOfCoprime _ _

private theorem removed_not_dvd (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    ¬ i.1 ∣ modifiedModulus k y P := by
  rw [i.prime.dvd_iff_one_le_factorization (modifiedModulus_pos h).ne',
    factorization_active h i.2, if_pos hrem]
  decide

private theorem modified_coprime_removed_sq (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    Nat.Coprime (modifiedModulus k y P) (i.1 ^ 2) := by
  have hp : Nat.Coprime (modifiedModulus k y P) i.1 := by
    rw [Nat.coprime_comm, i.prime.coprime_iff_not_dvd]
    exact removed_not_dvd h i hrem
  exact hp.pow_right 2

/-- The modified modulus as a unit modulo `p²` for a removed prime. -/
def removedUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∈ P) : (ZMod (i.1 ^ 2))ˣ :=
  ZMod.unitOfCoprime (modifiedModulus k y P) (modified_coprime_removed_sq h i hrem)

@[simp] theorem coe_removedUnit (h : Ready k y P) (i : SieveIndex k y)
    (hrem : i.1 ∈ P) :
    ((removedUnit h i hrem : (ZMod (i.1 ^ 2))ˣ) : ZMod (i.1 ^ 2)) =
      modifiedModulus k y P :=
  ZMod.coe_unitOfCoprime _ _

/-- The modulus attached to an active prime. -/
abbrev sieveModulus (i : SieveIndex k y) : ℕ :=
  i.1 ^ 2

/-- The actual forbidden multiplier classes. -/
def sieveForbidden (h : Ready k y P) (i : SieveIndex k y) :
    Finset (Fin (sieveModulus i)) := by
  classical
  by_cases hrem : i.1 ∈ P
  · simp only [sieveModulus]
    exact finResidues (pow_pos i.prime.pos 2)
      (topForbidden i.1 (k - i.1) i.prime.pos (removedUnit h i hrem))
  · simp only [sieveModulus]
    exact middleLift i.prime.pos
      (middleForbidden i.1 (k / i.1) (middleUnit h i hrem))

/-- The residue system consumed by the unconditional finite sieve. -/
def residueSystem (h : Ready k y P) :
    ResidueSystem (SieveIndex k y) where
  modulus := sieveModulus
  modulus_pos i := pow_pos i.prime.pos 2
  forbidden := sieveForbidden h
  pairwise_coprime := by
    intro i j hij
    have hijv : i.1 ≠ j.1 := fun heq ↦ hij (Subtype.ext heq)
    have hcop := (Nat.coprime_primes i.prime j.prime).2 hijv
    dsimp only [Function.onFun, sieveModulus]
    exact hcop.pow 2 2

/-- All indices are active; `attach` is the finite sieve index set. -/
def sieveIndices (k y : ℕ) : Finset (SieveIndex k y) := (sievePrimes k y).attach

@[simp] theorem mem_sieveIndices (i : SieveIndex k y) :
    i ∈ sieveIndices k y := Finset.mem_attach _ _

@[simp] theorem card_sieveIndices (k y : ℕ) :
    #(sieveIndices k y) = #(sievePrimes k y) := Finset.card_attach

theorem card_sieveIndices_le (k : ℕ) : #(sieveIndices k y) ≤ k := by
  rw [card_sieveIndices]
  apply (Finset.card_le_card ?_).trans_eq
    (show #(Finset.Icc 1 k) = k by simp)
  intro p hp
  have hdata := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  exact Finset.mem_Icc.mpr ⟨hdata.2.one_le, hdata.1⟩

theorem middle_u_lt (h : Ready k y P) (i : SieveIndex k y) :
    k / i.1 < i.1 := by
  rw [Nat.div_lt_iff_lt_mul i.prime.pos]
  exact h.active_square i.1 i.2

theorem card_sieveForbidden_middle (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    #(sieveForbidden h i) = i.1 * (k / i.1) := by
  unfold sieveForbidden
  split
  · contradiction
  · simp only [id_eq]
    rw [card_middleLift, card_middleForbidden (middle_u_lt h i)]

theorem card_sieveForbidden_removed (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    #(sieveForbidden h i) =
      i.1 * (k - i.1) + i.1 - (k - i.1) := by
  unfold sieveForbidden
  split
  · simp only [id_eq]
    rw [card_finResidues,
      card_topForbidden_eq i.prime.pos (removed_v_lt h i hrem)]
  · contradiction

theorem sieveDensity_middle (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∉ P) :
    (residueSystem h).density i = (k / i.1 : ℕ) / (i.1 : ℝ) := by
  rw [ResidueSystem.density]
  change (#(sieveForbidden h i) : ℝ) / sieveModulus i = _
  rw [card_sieveForbidden_middle h i hrem, sieveModulus]
  push_cast
  field_simp

theorem sieveDensity_removed (h : Ready k y P)
    (i : SieveIndex k y) (hrem : i.1 ∈ P) :
    (residueSystem h).density i =
      (i.1 * (k - i.1) + i.1 - (k - i.1) : ℕ) / (i.1 ^ 2 : ℝ) := by
  rw [ResidueSystem.density]
  change (#(sieveForbidden h i) : ℝ) / sieveModulus i = _
  rw [card_sieveForbidden_removed h i hrem, sieveModulus]
  norm_cast

theorem card_sieveForbidden_le_sq (_hk : 1 ≤ k)
    (h : Ready k y P) (i : SieveIndex k y) :
    #(sieveForbidden h i) ≤ k ^ 2 := by
  have hcard := (residueSystem h).card_forbidden_le_modulus i
  change #(sieveForbidden h i) ≤ k ^ 2
  apply hcard.trans
  change sieveModulus i ≤ k ^ 2
  exact Nat.pow_le_pow_left i.le_k 2

/-- A singleton sieve hit is exactly divisibility by its active prime. -/
theorem hits_singleton_iff_dvd_choose {t : ℕ} (h : Ready k y P)
    (ht : 0 < t) (i : SieveIndex k y) :
    (residueSystem h).Hits {i} t ↔
      i.1 ∣ (modifiedModulus k y P * t - 1).choose k := by
  rw [(residueSystem h).hits_singleton_iff]
  change (⟨t % sieveModulus i, Nat.mod_lt _ (by
      exact (residueSystem h).modulus_pos i)⟩ : Fin (sieveModulus i)) ∈
        sieveForbidden h i ↔ _
  have hMt : 0 < modifiedModulus k y P * t := Nat.mul_pos (modifiedModulus_pos h) ht
  by_cases hrem : i.1 ∈ P
  · simp only [sieveModulus, sieveForbidden, hrem, id_eq]
    change (⟨t % (i.1 ^ 2), Nat.mod_lt _ (pow_pos i.prime.pos 2)⟩ : Fin (i.1 ^ 2)) ∈
        finResidues (pow_pos i.prime.pos 2)
          (topForbidden i.1 (k - i.1) i.prime.pos (removedUnit h i hrem)) ↔ _
    rw [mem_finResidues_mod_iff]
    have hipk : i.1 ≤ k := i.le_k
    exact (prime_dvd_choose_iff_topForbidden_mul i.prime (removed_v_lt h i hrem)
      (by omega) (removedUnit h i hrem)
      (by simp) hMt rfl).symm
  · simp only [sieveModulus, sieveForbidden, hrem, id_eq]
    change (⟨t % (i.1 ^ 2), Nat.mod_lt _ (pow_pos i.prime.pos 2)⟩ : Fin (i.1 ^ 2)) ∈
        middleLift i.prime.pos
          (middleForbidden i.1 (k / i.1) (middleUnit h i hrem)) ↔ _
    rw [mem_middleLift_mod_iff]
    exact (prime_dvd_choose_iff_middleForbidden_mul i.prime
      (by simpa [pow_two] using h.active_square i.1 i.2) rfl (middle_u_lt h i)
      (middleUnit h i hrem) (modifiedModulus_eq_mul_middleCofactor h i hrem)
      hMt rfl (by simp)).symm

private lemma small_witness_bound (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k) :
    k + 2 < modifiedModulus k y P := by
  have hp2 : 2 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hp3 : 3 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_three⟩
  have hd2 := small_pow_dvd_modulus h hp2
  have hd3 := small_pow_dvd_modulus h hp3
  have hcop := ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow
    ((2 : ℕ).log k + 1) ((3 : ℕ).log k + 1)
  have hsize := Nat.le_of_dvd (modifiedModulus_pos h) (hcop.mul_dvd_of_dvd_of_dvd hd2 hd3)
  have hpow2 : k < 2 ^ ((2 : ℕ).log k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hpow3 : 3 ≤ 3 ^ ((3 : ℕ).log k + 1) := by
    rw [pow_succ]; have : 0 < 3 ^ (3 : ℕ).log k := by positivity
    omega
  have htimes := Nat.mul_le_mul_left (2 ^ ((2 : ℕ).log k + 1)) hpow3
  omega

private lemma witness_of_survivor {T : ℕ} (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P)
    (hs : 0 < (residueSystem h).survivorCount (sieveIndices k y) T) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  classical
  rw [ResidueSystem.survivorCount] at hs
  have hnonempty := Finset.card_pos.mp hs
  obtain ⟨t, ht⟩ := hnonempty
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  let B := modifiedModulus k y P
  have htpos : 0 < t := ht.1.1
  have hBpos : 0 < B := modifiedModulus_pos h
  have hBtpos : 0 < B * t := Nat.mul_pos hBpos htpos
  refine ⟨B * t - 1, ?_, ?_, ?_⟩
  · have hB := small_witness_bound h hy hk
    have hmul : B ≤ B * t := by simpa using Nat.mul_le_mul_left B htpos
    change k + 2 < B at hB
    omega
  · have hprod : B * (t * primeProduct y.primesLE) ≤ B * primeProduct P :=
      Nat.mul_le_mul_left B ((Nat.mul_le_mul_right _ ht.1.2).trans hT)
    rw [← Nat.mul_assoc, show B * primeProduct P = _ from modifiedModulus_mul h] at hprod
    have hsize : B * t ≤ Nat.lcmUpto k := Nat.le_of_mul_le_mul_right hprod (smallProduct_pos y)
    omega
  · intro p hp hpd
    by_contra! hpk
    by_cases hsmall : p ∈ y.primesLE
    · exact prime_not_dvd_choose_mul_sub_one hp (Nat.lt_pow_succ_log_self hp.one_lt k)
        (small_pow_dvd_modulus h hsmall) hBtpos rfl hpd
    · let i : SieveIndex k y := ⟨p, Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpk, hp⟩, hsmall⟩⟩
      exact ht.2 i (mem_sieveIndices i) ((hits_singleton_iff_dvd_choose h htpos i).mpr hpd)

/-- A numerical sieve inequality suffices for a witness below the original lcm. -/

private lemma sieveError_le_exp_density {ι : Type*} [DecidableEq ι]
    (sys : ResidueSystem ι) (I : Finset ι) (J : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hmod : ∀ i ∈ I, (sys.modulus i : ℝ) ≤ B) :
    (sys.sieveError I J : ℝ) ≤ B ^ J * Real.exp (sys.totalDensity I) := by
  classical
  rw [sys.sieveError_eq_sum_degrees]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (sys.totalDensity_nonneg I) (J + 1)) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hdegreeJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsum : (∑ S ∈ I.powersetCard j, (sys.forbiddenProduct S : ℝ)) ≤
      B ^ J * sys.elementaryDensity I j := by
    rw [ResidueSystem.elementaryDensity, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hprod : (sys.combinedModulus S : ℝ) ≤ B ^ J := by
      rw [ResidueSystem.combinedModulus, Nat.cast_prod]
      calc
        (∏ i ∈ S, (sys.modulus i : ℝ)) ≤ ∏ _i ∈ S, B := by
          apply Finset.prod_le_prod
          · intro i _; positivity
          · intro i hi; exact hmod i (hsub hi)
        _ = B ^ j := by simp [hcard]
        _ ≤ B ^ J := pow_le_pow_right₀ hB hdegreeJ
    have hmodpos : (0 : ℝ) < sys.combinedModulus S := by
      exact_mod_cast sys.combinedModulus_pos S
    rw [sys.densityProduct_eq, ← mul_div_assoc, le_div_iff₀ hmodpos, mul_comm (B ^ J)]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (sys.elementaryDensity_le_pow_div_factorial I j) (by positivity))
private lemma witness_of_sieve_bound {T J : ℕ} {M : ℝ}
    (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P) (hJ : Odd J)
    (hhalf : ∀ i ∈ sieveIndices k y, (residueSystem h).density i ≤ 1 / 2)
    (hM : (residueSystem h).totalDensity (sieveIndices k y) ≤ M)
    (hnum : (k : ℝ) ^ (2 * J) * Real.exp M +
      (T : ℝ) * (M ^ (J + 1) / (J + 1).factorial) < (T : ℝ) * Real.exp (-2 * M)) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let sys := residueSystem h
  let I := sieveIndices k y
  have hMnonneg : 0 ≤ M := (sys.totalDensity_nonneg I).trans hM
  have hpow : sys.totalDensity I ^ (J + 1) / (J + 1).factorial ≤
      M ^ (J + 1) / (J + 1).factorial := by
    gcongr
    exact sys.totalDensity_nonneg I
  have hexp : Real.exp (-2 * M) ≤ Real.exp (-2 * sys.totalDensity I) := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hs := sys.finiteSieve_exp_lower I T hJ hhalf
  have herrR := sieveError_le_exp_density sys I J
    (B := (k : ℝ) ^ 2) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k)))
    (fun i _ => by exact_mod_cast Nat.pow_le_pow_left i.le_k 2)
  rw [← pow_mul] at herrR
  have herrM := herrR.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hM) (by positivity : 0 ≤ (k : ℝ) ^ (2 * J)))
  have hpos : (0 : ℝ) < sys.survivorCount I T := by
    have hTnonneg : (0 : ℝ) ≤ T := by positivity
    have hcomp := mul_le_mul_of_nonneg_left (sub_le_sub hexp hpow) hTnonneg
    nlinarith only [hnum, hs, herrM, hcomp]
  exact witness_of_survivor h hy hk hT (by exact_mod_cast hpos)

private lemma factorial_tail_six (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (6 * m) / (6 * m).factorial ≤ (2 : ℝ)⁻¹ ^ (6 * m) := by
  let N := 6 * m
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (0 : ℝ) ≤ m := by positivity
  have hpi : (1 : ℝ) ≤ 2 * Real.pi * N := by nlinarith [Real.pi_gt_three]
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * N) := by simpa using Real.sqrt_le_sqrt hpi
  have hbase : (2 : ℝ) * m ≤ (N : ℝ) / Real.exp 1 := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hmr]
  have hpnonneg : 0 ≤ ((N : ℝ) / Real.exp 1) ^ N := by positivity
  have hlow : ((2 : ℝ) * m) ^ N ≤ N.factorial := by
    calc
      _ ≤ ((N : ℝ) / Real.exp 1) ^ N := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt hpnonneg
      _ ≤ _ := Stirling.le_factorial_stirling N
  change (m : ℝ) ^ N / N.factorial ≤ (2 : ℝ)⁻¹ ^ N
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) * m) ^ N := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

private lemma exp_mul_nat_le_pow_two (a b : ℝ) (m n : ℕ)
    (hb : a ≤ b * Real.log 2) (hn : (n : ℝ) = b * m) :
    Real.exp (a * (m : ℝ)) ≤ (2 : ℝ) ^ n := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [hn]
  nlinarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) m)]

private lemma numeric_sieve_bound {k m H J : ℕ} (hm : 1 ≤ m)
    (hJ : J + 1 = 6 * m) (hH : 2 * J * ((2 : ℕ).log k + 1) + 5 * m + 2 ≤ H) :
    (k : ℝ) ^ (2 * J) * Real.exp m +
      (2 : ℝ) ^ H * ((m : ℝ) ^ (J + 1) / (J + 1).factorial) <
      (2 : ℝ) ^ H * Real.exp (-2 * (m : ℝ)) := by
  let L := (2 : ℕ).log k + 1
  have hk : (k : ℝ) ≤ 2 ^ L := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) k).le
  have hkpow : (k : ℝ) ^ (2 * J) ≤ (2 : ℝ) ^ (2 * J * L) := by
    calc
      _ ≤ ((2 : ℝ) ^ L) ^ (2 * J) := pow_le_pow_left₀ (Nat.cast_nonneg k) hk _
      _ = _ := by rw [← pow_mul, mul_comm L]
  have e3 : Real.exp (3 * (m : ℝ)) ≤ (2 : ℝ) ^ (5 * m) :=
    exp_mul_nat_le_pow_two 3 5 m _ (by linarith [Real.log_two_gt_d9]) (by push_cast; rfl)
  have e2 : Real.exp (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (3 * m) :=
    exp_mul_nat_le_pow_two 2 3 m _ (by linarith [Real.log_two_gt_d9]) (by push_cast; rfl)
  have tail := factorial_tail_six m hm
  have hdisc : (k : ℝ) ^ (2 * J) * Real.exp (3 * (m : ℝ)) ≤ (2 : ℝ) ^ H / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ (2 : ℝ) ^ (2 * J * L) * 2 ^ (5 * m) * 2 ^ 2 := by
        norm_num; gcongr
      _ = (2 : ℝ) ^ (2 * J * L + 5 * m + 2) := by simp only [pow_add]
      _ ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) hH
  have htail : ((m : ℝ) ^ (J + 1) / (J + 1).factorial) * Real.exp (2 * (m : ℝ)) ≤ 1 / 4 := by
    rw [hJ]
    calc
      _ ≤ (2 : ℝ)⁻¹ ^ (6 * m) * 2 ^ (3 * m) := by gcongr
      _ = (2 : ℝ)⁻¹ ^ (3 * m) := by
        rw [show 6 * m = 3 * m + 3 * m by omega, pow_add, mul_assoc, inv_pow,
          inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ)⁻¹ ^ 2 := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by norm_num
  refine lt_of_mul_lt_mul_right (a := Real.exp (2 * (m : ℝ))) ?_ (Real.exp_nonneg _)
  rw [add_mul, mul_assoc, ← Real.exp_add, show (m : ℝ) + 2 * m = 3 * m by ring,
    mul_assoc, mul_assoc, ← Real.exp_add, show (-2 : ℝ) * m + 2 * m = 0 by ring,
    Real.exp_zero, mul_one]
  have ht := mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 2 ^ H by positivity)
  linarith [show (0 : ℝ) < 2 ^ H by positivity]

private lemma middle_density_le (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∉ P) :
    (residueSystem h).density i ≤ (k : ℝ) / (i.1 : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  rw [sieveDensity_middle h i hi, div_le_div_iff₀ hp (sq_pos_of_pos hp)]
  have hdiv : (↑(k / i.1) : ℝ) * (i.1 : ℝ) ≤ k := by exact_mod_cast Nat.div_mul_le_self k i.1
  nlinarith [mul_le_mul_of_nonneg_right hdiv hp.le]

private lemma removed_density_le (h : Ready k y P) (i : SieveIndex k y) (hi : i.1 ∈ P) :
    (residueSystem h).density i ≤ ((k : ℝ) + 1) / i.1 - 1 := by
  rw [sieveDensity_removed h i hi]
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  have hnum : (↑(i.1 * (k - i.1) + i.1 - (k - i.1)) : ℝ) ≤
      (i.1 : ℝ) * ((k : ℝ) - i.1 + 1) := by
    have hsub := Nat.sub_le (i.1 * (k - i.1) + i.1) (k - i.1)
    calc
      _ ≤ (↑(i.1 * (k - i.1) + i.1) : ℝ) := by exact_mod_cast hsub
      _ = _ := by push_cast [Nat.cast_sub i.le_k]; ring
  calc
    _ ≤ (i.1 : ℝ) * ((k : ℝ) - i.1 + 1) / (i.1 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp; ring

private lemma sieve_density_half (h : Ready k y P)
    (hsq : ∀ p ∈ sievePrimes k y, 2 * k ≤ p * p)
    (htop : ∀ p ∈ P, 2 * (k + 1) ≤ 3 * p) (i : SieveIndex k y) :
    (residueSystem h).density i ≤ 1 / 2 := by
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast i.prime.pos
  by_cases hi : i.1 ∈ P
  · apply (removed_density_le h i hi).trans
    have hineq : (2 : ℝ) * ((k : ℝ) + 1) ≤ 3 * i.1 := by exact_mod_cast htop i.1 hi
    have hdiv : ((k : ℝ) + 1) / (i.1 : ℝ) ≤ 3 / 2 := by
      exact (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · apply (middle_density_le h i hi).trans
    have hineq : (2 : ℝ) * k ≤ i.1 * (i.1 : ℝ) := by exact_mod_cast hsq i.1 i.2
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by linarith [sq (i.1 : ℝ)])

private def removedIn (a z : ℕ) : Finset ℕ := a.primesLE \ z.primesLE

private lemma block_ready {a b y z k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) (hyz : y ≤ z)
    (hsq : 2 * b < (y + 1) * (y + 1)) (htop : b ≤ 2 * z) :
    Ready k y (removedIn a z) := by
  have data (p : ℕ) (hp : p ∈ removedIn a z) : p.Prime ∧ z < p ∧ p ≤ a := by
    rw [removedIn, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, lt_of_not_ge fun h => hp.2 ⟨h, hp.1.2⟩, hp.1.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hprime, hzp, hpa⟩ := data p hp
    rw [sievePrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    exact ⟨⟨hpa.trans hak, hprime⟩, fun hpy => (hyz.trans_lt hzp).not_ge hpy.1⟩
  · intro p hp
    have hzp := (data p hp).2.1
    omega
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : y < p := lt_of_not_ge fun hle =>
      (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    have hpstep : y + 1 ≤ p := hlt
    have hmul := Nat.mul_le_mul hpstep hpstep
    omega

private lemma block_local_density_le_half {a b y z k : ℕ} (hk : k ≤ b)
    (hsq : 2 * b < (y + 1) * (y + 1)) (hz : 2 * (b + 1) ≤ 3 * (z + 1))
    (h : Ready k y (removedIn a z)) (i : SieveIndex k y) :
    (residueSystem h).density i ≤ 1 / 2 := by
  apply sieve_density_half h _ _ i
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : y < p := lt_of_not_ge fun hle =>
      (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    have hpstep : y + 1 ≤ p := hlt
    have hmul := Nat.mul_le_mul hpstep hpstep
    omega
  · intro p hp
    have hpdata := Finset.mem_sdiff.mp hp
    have hprime := (Nat.mem_primesLE.mp hpdata.1).2
    have hlt : z < p := lt_of_not_ge fun hle =>
      hpdata.2 (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
    omega

private def densityMajorant (b : ℕ) (P : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ P then ((b : ℝ) + 1) / p - 1 else (b : ℝ) / (p : ℝ) ^ 2

private lemma block_total_density_le {b : ℕ} (h : Ready k y P) (hk : k ≤ b)
    (hP : P ⊆ b.primesLE) : (residueSystem h).totalDensity (sieveIndices k y) ≤
      ∑ p ∈ sievePrimes b y, densityMajorant b P p := by
  classical
  unfold ResidueSystem.totalDensity sieveIndices
  calc
    (∑ i ∈ (sievePrimes k y).attach, (residueSystem h).density i) ≤
        ∑ i ∈ (sievePrimes k y).attach, densityMajorant b P (i : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.1 ∈ P
      · rw [densityMajorant, if_pos hi]
        apply (removed_density_le h i hi).trans
        gcongr
      · rw [densityMajorant, if_neg hi]
        apply (middle_density_le h i hi).trans
        gcongr
    _ = ∑ p ∈ sievePrimes k y, densityMajorant b P p := Finset.sum_attach _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpk, hpy⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpk
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hk, hprime⟩, hpy⟩
      · intro p hp _
        by_cases hmem : p ∈ P
        · rw [densityMajorant, if_pos hmem]
          have hpdata := Nat.mem_primesLE.mp (hP hmem)
          have hpos : (0 : ℝ) < p := by exact_mod_cast hpdata.2.pos
          have hp_le : (p : ℝ) ≤ b := by exact_mod_cast hpdata.1
          apply sub_nonneg.mpr
          apply (le_div_iff₀ hpos).mpr
          linarith
        · rw [densityMajorant, if_neg hmem]
          positivity

private lemma pow_log_product_le {S : Finset ℕ} (hpos : ∀ p ∈ S, 0 < p) :
    2 ^ (∑ p ∈ S, (2 : ℕ).log p) ≤ primeProduct S := by
  rw [← Finset.prod_pow_eq_pow_sum, primeProduct]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
    Nat.pow_log_le_self _ (Nat.ne_of_gt (hpos p hp)))

private lemma product_le_pow_clog (S : Finset ℕ) :
    primeProduct S ≤ 2 ^ (∑ p ∈ S, (2 : ℕ).clog p) := by
  rw [← Finset.prod_pow_eq_pow_sum, primeProduct]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ =>
    Nat.le_pow_clog (by decide) p)

private lemma multiplier_fits {P : Finset ℕ} {y H : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hH : H + (∑ p ∈ y.primesLE, (2 : ℕ).clog p) ≤ ∑ p ∈ P, (2 : ℕ).log p) :
    2 ^ H * primeProduct y.primesLE ≤ primeProduct P := by
  calc
    _ ≤ 2 ^ H * 2 ^ (∑ p ∈ y.primesLE, (2 : ℕ).clog p) :=
      Nat.mul_le_mul_left _ (product_le_pow_clog _)
    _ ≤ 2 ^ (∑ p ∈ P, (2 : ℕ).log p) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hH
    _ ≤ _ := pow_log_product_le fun p hp => (hP p hp).pos

private def roundedQuotient (a d : ℕ) : ℕ := (a + d - 1) / d

private lemma le_roundedQuotient {a d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (roundedQuotient a d : ℕ) := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdecomp := Nat.div_add_mod (a + d - 1) d
  have hmul : a ≤ d * roundedQuotient a d := by
    unfold roundedQuotient
    omega
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  simpa only [Nat.cast_mul, mul_comm] using (Nat.cast_le.mpr hmul : (a : ℝ) ≤ ↑(d * roundedQuotient a d))

private def densityWeight (Q b : ℕ) (P : Finset ℕ) (p : ℕ) : ℕ :=
  if p ∈ P then roundedQuotient (Q * (b + 1)) p - Q
  else roundedQuotient (Q * b) (p * p)

private lemma densityMajorant_le_weight {Q b : ℕ} {P : Finset ℕ} {p : ℕ}
    (hQ : 0 < Q) (hp : p ∈ b.primesLE) :
    (Q : ℝ) * densityMajorant b P p ≤ (densityWeight Q b P p : ℕ) := by
  have hpdata := Nat.mem_primesLE.mp hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpdata.2.pos
  by_cases hmem : p ∈ P
  · rw [densityMajorant, densityWeight, if_pos hmem, if_pos hmem]
    have hround := le_roundedQuotient (a := Q * (b + 1)) hpdata.2.pos
    push_cast at hround
    have hle : (Q : ℝ) ≤ (↑(Q * (b + 1)) : ℝ) / p := by
      apply (le_div_iff₀ hpR).mpr
      push_cast
      gcongr
      exact_mod_cast (hpdata.1.trans (Nat.le_succ b))
    have hQround : Q ≤ roundedQuotient (Q * (b + 1)) p := by
      exact_mod_cast (hle.trans (le_roundedQuotient hpdata.2.pos))
    rw [Nat.cast_sub hQround]
    rw [mul_sub, ← mul_div_assoc, mul_one]
    linarith
  · rw [densityMajorant, densityWeight, if_neg hmem, if_neg hmem, ← mul_div_assoc]
    simpa only [Nat.cast_mul, pow_two] using
      (le_roundedQuotient (a := Q * b) (Nat.mul_pos hpdata.2.pos hpdata.2.pos))

private lemma block_density_budget {a b y z k m Q : ℕ} (hQ : 0 < Q)
    (hab : a ≤ b) (hk : k ≤ b) (h : Ready k y (removedIn a z))
    (hweight : ∑ p ∈ sievePrimes b y, densityWeight Q b (removedIn a z) p ≤ m * Q) :
    (residueSystem h).totalDensity (sieveIndices k y) ≤ m := by
  have hP : removedIn a z ⊆ b.primesLE := by
    intro p hp
    obtain ⟨hpa, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hpa.trans hab, hprime⟩
  apply (block_total_density_le h hk hP).trans
  have hscale : (0 : ℝ) < Q := by exact_mod_cast hQ
  apply le_of_mul_le_mul_left _ hscale
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ sievePrimes b y, (densityWeight Q b (removedIn a z) p : ℝ) :=
      Finset.sum_le_sum fun p hp => densityMajorant_le_weight hQ (Finset.mem_sdiff.mp hp).1
    _ ≤ (Q : ℝ) * m := by exact_mod_cast (hweight.trans_eq (Nat.mul_comm m Q))

/-- All assumptions on a block are finite integer inequalities. -/
private lemma witnesses_in_block {a b y z m H k Q : ℕ} (hQ : 0 < Q)
    (hak : a ≤ k) (hkb : k ≤ b) (hk : 3 ≤ k) (hy : 3 ≤ y) (hyz : y ≤ z)
    (hsq : 2 * b < (y + 1) * (y + 1)) (htop : b ≤ 2 * z)
    (hhalf : 2 * (b + 1) ≤ 3 * (z + 1)) (hm : 1 ≤ m)
    (hweight : ∑ p ∈ sievePrimes b y, densityWeight Q b (removedIn a z) p ≤ m * Q)
    (hfit : H + (∑ p ∈ y.primesLE, (2 : ℕ).clog p) ≤
      ∑ p ∈ removedIn a z, (2 : ℕ).log p)
    (hbits : 2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let h := block_ready hak hkb hyz hsq htop
  let J := 6 * m - 1
  have hJ : J + 1 = 6 * m := by dsimp [J]; omega
  have hodd : Odd J := by
    refine ⟨3 * m - 1, ?_⟩
    dsimp [J]
    omega
  have hlog : (2 : ℕ).log k ≤ (2 : ℕ).log b := Nat.log_mono_right hkb
  have hbudget : 2 * J * ((2 : ℕ).log k + 1) + 5 * m + 2 ≤ H := by
    apply le_trans _ hbits
    dsimp [J]
    gcongr
  have hnum := numeric_sieve_bound hm hJ hbudget
  exact witness_of_sieve_bound h hy hk
    (multiplier_fits (fun _ hp => removed_prime h hp) hfit) hodd
    (fun i _ => block_local_density_le_half hkb hsq hhalf h i)
    (block_density_budget hQ (hak.trans hkb) hkb h hweight)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnum)

private def primesAbove (a z : ℕ) : List ℕ :=
  (certificatePrimes a).filter (fun p => z < p)

private lemma primesAbove_eq (a z : ℕ) : (primesAbove a z).toFinset = a.primesLE \ z.primesLE := by
  ext p
  simp only [primesAbove, List.mem_toFinset, List.mem_filter, certificatePrimes_mem,
    decide_eq_true_eq, Finset.mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp] <;> omega

private lemma sum_primesAbove (a z : ℕ) (f : ℕ → ℕ) :
    ((primesAbove a z).map f).sum = ∑ p ∈ a.primesLE \ z.primesLE, f p := by
  have hn : (primesAbove a z).Nodup := (certificatePrimes_nodup a).filter _
  rw [← List.sum_toFinset f hn, primesAbove_eq]

private lemma sum_certificatePrimes (a : ℕ) (f : ℕ → ℕ) :
    ((certificatePrimes a).map f).sum = ∑ p ∈ a.primesLE, f p := by
  rw [← List.sum_toFinset f (certificatePrimes_nodup a)]
  congr 1
  ext p
  simp [certificatePrimes_mem]

private structure BlockCertificate where
  lo : ℕ
  hi : ℕ
  smallCutoff : ℕ
  removedCutoff : ℕ
  densityBound : ℕ
  multiplierBits : ℕ

private def blockPrecision : ℕ := 2 ^ 48

private def blockWeight (row : BlockCertificate) (p : ℕ) : ℕ :=
  if row.removedCutoff < p ∧ p ≤ row.lo then
    roundedQuotient (blockPrecision * (row.hi + 1)) p - blockPrecision
  else roundedQuotient (blockPrecision * row.hi) (p * p)

private def checkBlock (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (((primesAbove b y).map (blockWeight row)).sum ≤ m * blockPrecision) &&
  decide (H + ((certificatePrimes y).map ((2 : ℕ).clog)).sum ≤
    ((primesAbove a z).map ((2 : ℕ).log)).sum)

private lemma checkBlock_sound {row : BlockCertificate} {k : ℕ}
    (hc : checkBlock row = true) (ha : row.lo ≤ k) (hb : k ≤ row.hi) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, sum_primesAbove,
    sum_certificatePrimes] at hc
  obtain ⟨⟨⟨h3, hab, hy, hyz, hsq, htop, hhalf, hm, hbits⟩, hw⟩, hfit⟩ := hc
  change a ≤ k at ha
  change k ≤ b at hb
  apply witnesses_in_block (show 0 < blockPrecision by decide) ha hb (h3.trans ha)
    hy hyz hsq htop hhalf hm _ hfit hbits
  refine le_trans ?_ hw
  unfold sievePrimes
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hmem : p ∈ removedIn a z ↔ z < p ∧ p ≤ a := by
    simp only [removedIn, Finset.mem_sdiff, Nat.mem_primesLE, hprime, and_true]
    omega
  simpa [densityWeight, blockWeight, hmem] 

private lemma certificatePrimes_filter {a B : ℕ} (ha : a ≤ B) :
    (certificatePrimes B).filter (fun p => p ≤ a) = certificatePrimes a := by
  simp only [certificatePrimes, List.filter_filter]
  have hr : List.range (B + 1) = List.range (a + 1) ++
      List.range' (a + 1) (B - a) := by
    simp only [List.range_eq_range']
    have h := List.range'_append (s := 0) (m := a + 1) (n := B - a) (step := 1)
    simpa [show a + 1 + (B - a) = B + 1 by omega] using h.symm
  rw [hr, List.filter_append]
  have hleft : (List.range (a + 1)).filter (fun p => decide (p ≤ a) && decide p.Prime) =
      (List.range (a + 1)).filter (fun p => decide p.Prime) := by
    apply List.filter_congr
    intro p hp
    have hle : p ≤ a := Nat.le_of_lt_succ (List.mem_range.mp hp)
    simp [hle]
  rw [hleft]
  suffices hnil : (List.range' (a + 1) (B - a)).filter
      (fun p => decide (p ≤ a) && decide p.Prime) = [] by simp [hnil]
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp hp
  have hnot : ¬p ≤ a := by omega
  simp [hnot]

private def sumFilteredNat (xs : List ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ :=
  xs.foldl (fun total p => if keep p then total + f p else total) 0

private lemma sumFilteredNat_eq (xs : List ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) :
    sumFilteredNat xs keep f = ((xs.filter keep).map f).sum := by
  rw [List.sum_eq_foldl_nat, List.foldl_map, List.foldl_filter]
  rfl

private def sumPrimeInterval (lo hi : ℕ) (f : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, p :: rest =>
    if hi < p then acc
    else sumPrimeInterval lo hi f (if lo ≤ p then acc + f p else acc) rest

private lemma sumPrimeInterval_eq {xs : List ℕ} (hsorted : xs.Pairwise (· ≤ ·))
    (lo hi : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    sumPrimeInterval lo hi f acc xs =
      xs.foldl (fun total p => if lo ≤ p ∧ p ≤ hi then total + f p else total) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp hsorted
    by_cases hp : hi < p
    · rw [sumPrimeInterval, if_pos hp]
      simp only [List.foldl_cons, not_le.mpr hp, and_false, if_false]
      have hfilter : rest.filter (fun q => decide (lo ≤ q ∧ q ≤ hi)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have hqnot : ¬q ≤ hi := not_le.mpr (hp.trans_le (hall q hq))
        simp [hqnot]
      have heq : (fun total q => if lo ≤ q ∧ q ≤ hi then total + f q else total) =
          (fun total q => if decide (lo ≤ q ∧ q ≤ hi) then total + f q else total) := by
        funext total q
        simp
      rw [heq, ← List.foldl_filter, hfilter]
      rfl
    · rw [sumPrimeInterval, if_neg hp, ih hrest]
      simp [not_lt.mp hp]

private def checkBlockWithPrimes (primes : List ℕ) (B : ℕ) (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (sumFilteredNat primes (fun p => decide (y < p) && decide (p ≤ b)) (blockWeight row) ≤ m * blockPrecision) &&
  decide (H + sumFilteredNat primes (fun p => decide (p ≤ y)) ((2 : ℕ).clog) ≤ sumFilteredNat primes (fun p => decide (z < p) && decide (p ≤ a)) ((2 : ℕ).log))

private lemma sumPrimeInterval_eq_filtered (xs : List ℕ) (hsorted : xs.Pairwise (· ≤ ·))
    (lo hi : ℕ) (f : ℕ → ℕ) :
    sumPrimeInterval lo hi f 0 xs =
      sumFilteredNat xs (fun p => decide (lo ≤ p) && decide (p ≤ hi)) f := by
  rw [sumPrimeInterval_eq hsorted]
  unfold sumFilteredNat
  congr 1
  funext n p
  by_cases hp : lo ≤ p <;> by_cases hq : p ≤ hi <;> simp [hp, hq]

private def checkBlockWithSortedPrimes (primes : List ℕ) (B : ℕ)
    (row : BlockCertificate) : Bool :=
  let ⟨a, b, y, z, m, H⟩ := row
  decide (a ≤ B ∧ b ≤ B ∧ y ≤ B) &&
  decide (3 ≤ a ∧ a ≤ b ∧ 3 ≤ y ∧ y ≤ z ∧ 2 * b < (y + 1) * (y + 1) ∧
    b ≤ 2 * z ∧ 2 * (b + 1) ≤ 3 * (z + 1) ∧ 1 ≤ m ∧
    2 * (6 * m - 1) * ((2 : ℕ).log b + 1) + 5 * m + 2 ≤ H) &&
  decide (sumPrimeInterval (y + 1) b (blockWeight row) 0 primes ≤ m * blockPrecision) &&
  decide (H + sumPrimeInterval 0 y ((2 : ℕ).clog) 0 primes ≤
    sumPrimeInterval (z + 1) a ((2 : ℕ).log) 0 primes)

private lemma checkBlockWithSortedPrimes_eq (primes : List ℕ) (B : ℕ)
    (hsorted : primes.Pairwise (· ≤ ·)) (row : BlockCertificate) :
    checkBlockWithSortedPrimes primes B row = checkBlockWithPrimes primes B row := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlockWithSortedPrimes, checkBlockWithPrimes, sumPrimeInterval_eq_filtered _ hsorted,
    Nat.succ_le_iff, Nat.zero_le, decide_true, Bool.true_and]

private lemma certificatePrimes_sorted (B : ℕ) :
    (certificatePrimes B).Pairwise (· ≤ ·) := List.pairwise_le_range.filter _

private lemma checkBlockWithPrimes_sound {B : ℕ} {row : BlockCertificate}
    (h : checkBlockWithPrimes (certificatePrimes B) B row = true) : checkBlock row = true := by
  obtain ⟨a, b, y, z, m, H⟩ := row
  simp only [checkBlockWithPrimes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hb, hy⟩, hs⟩, hw⟩, hf⟩ := h
  rw [sumFilteredNat_eq, ← List.filter_filter, certificatePrimes_filter hb, ← primesAbove] at hw
  rw [sumFilteredNat_eq, sumFilteredNat_eq, ← List.filter_filter,
    certificatePrimes_filter hy, certificatePrimes_filter ha, ← primesAbove] at hf
  simpa only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro hs hw) hf

private def checkBlocks (primes : List ℕ) (B finish : ℕ) : ℕ → List BlockCertificate → Bool
  | start, [] => decide (finish ≤ start)
  | start, row :: tail => decide (row.lo = start) && decide (start ≤ row.hi) &&
      checkBlockWithPrimes primes B row && checkBlocks primes B finish (row.hi + 1) tail

private lemma checkBlocks_sound {B finish start k : ℕ} {rows : List BlockCertificate}
    (h : checkBlocks (certificatePrimes B) B finish start rows = true)
    (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkBlocks] at h; omega
  | cons row rows ih =>
      simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hrow : k ≤ row.hi
      · exact checkBlock_sound (checkBlockWithPrimes_sound h.1.2) (h.1.1.1 ▸ hstart) hrow
      · exact ih h.2 (by omega)

private lemma exp_one_div_five_le_exp_neg_three_fifths :
    Real.exp 1 / 5 ≤ Real.exp (-(3 / 5 : ℝ)) := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity : 0 ≤ Real.exp (-(3 / 5 : ℝ)))
  rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  norm_num
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3125)).mpr
  have heq : (5 : ℝ) = -3 + 8 := by norm_num
  rw [heq, Real.exp_add]
  have hexp8 : Real.exp 8 ≤ (3125 : ℝ) := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc
      _ ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  exact mul_le_mul_of_nonneg_left hexp8 (Real.exp_nonneg _)

private lemma factorial_tail_five {M : ℝ} (hM : 0 ≤ M) {N : ℕ} (hN : 1 ≤ N)
    (hdeg : 5 * M ≤ N) : M ^ N / (N.factorial : ℝ) ≤ Real.exp (-3 * M) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbasepos : (0 : ℝ) < (N : ℝ) / Real.exp 1 := by positivity
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * N) := by
    have hp : 1 ≤ 2 * Real.pi * N := by nlinarith [Real.pi_gt_three]
    simpa using Real.sqrt_le_sqrt hp
  have hfact : ((N : ℝ) / Real.exp 1) ^ N ≤ N.factorial := by
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hbasepos.le N) :
      ((N : ℝ) / Real.exp 1) ^ N ≤ Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N).trans
      (Stirling.le_factorial_stirling N)
  have hr : M / ((N : ℝ) / Real.exp 1) ≤ Real.exp 1 / 5 := by
    apply (div_le_iff₀ hbasepos).mpr
    calc
      _ ≤ (N : ℝ) / 5 := by linarith
      _ = _ := by field_simp
  calc
    _ ≤ M ^ N / ((N : ℝ) / Real.exp 1) ^ N :=
      div_le_div_of_nonneg_left (pow_nonneg hM _) (pow_pos hbasepos _) hfact
    _ = (M / ((N : ℝ) / Real.exp 1)) ^ N := (div_pow ..).symm
    _ ≤ Real.exp (-(3 / 5 : ℝ)) ^ N := pow_le_pow_left₀ (div_nonneg hM hbasepos.le)
      (hr.trans exp_one_div_five_le_exp_neg_three_fifths) _
    _ ≤ Real.exp (-3 * M) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)

private lemma witness_of_log_budget {T J : ℕ} {M : ℝ}
    (h : Ready k y P) (hy : 3 ≤ y) (hk : 3 ≤ k)
    (hT : T * primeProduct y.primesLE ≤ primeProduct P) (hTpos : 0 < T)
    (hJ : Odd J) (hdegree : 5 * M ≤ ((J + 1 : ℕ) : ℝ)) (hM1 : 1 ≤ M)
    (hhalf : ∀ i ∈ sieveIndices k y, (residueSystem h).density i ≤ 1 / 2)
    (hM : (residueSystem h).totalDensity (sieveIndices k y) ≤ M)
    (hlog : ((2 * J : ℕ) : ℝ) * Real.log k + 3 * M + Real.log 2 ≤ Real.log T) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  apply witness_of_sieve_bound h hy hk hT hJ hhalf hM
  have hr := factorial_tail_five (show 0 ≤ M by linarith) (show 1 ≤ J + 1 by omega) hdegree
  have hE : Real.exp (3 * M) * ((k : ℝ) ^ (2 * J) * 2) ≤ T := by
    have h := (Real.le_log_iff_exp_le hTR).mp hlog
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hkR,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hsmall : Real.exp (2 * M) * Real.exp (-3 * M) < 1 / 2 := by
    rw [← Real.exp_add, show 2 * M + -3 * M = -M by ring, Real.exp_neg]
    have he : (2 : ℝ) < Real.exp M := Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr hM1)
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
    simpa using he
  refine lt_of_mul_lt_mul_right (a := Real.exp (2 * M)) ?_ (Real.exp_nonneg _)
  rw [add_mul, mul_assoc, ← Real.exp_add, show M + 2 * M = 3 * M by ring,
    mul_assoc, mul_assoc, ← Real.exp_add, show -2 * M + 2 * M = 0 by ring,
    Real.exp_zero, mul_one]
  have htail : M ^ (J + 1) / ↑(J + 1).factorial * Real.exp (2 * M) < 1 / 2 := by
    calc
      _ ≤ Real.exp (-3 * M) * Real.exp (2 * M) := mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)
      _ < _ := by simpa only [mul_comm] using hsmall
  have htailT := mul_lt_mul_of_pos_left htail hTR
  linarith only [hE, htailT]

private lemma log_primeProduct {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    Real.log (primeProduct S : ℝ) = ∑ p ∈ S, Real.log p := by
  rw [primeProduct, Nat.cast_prod, Real.log_prod]
  intro p hmem
  exact Nat.cast_ne_zero.mpr (hp p hmem).ne_zero

private lemma log_removedIn {a z : ℕ} (hz : z ≤ a) :
    Real.log (primeProduct (removedIn a z) : ℝ) = Chebyshev.theta a - Chebyshev.theta z := by
  have hsub : z.primesLE ⊆ a.primesLE := by
    intro p hp
    obtain ⟨hple, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hple.trans hz, hprime⟩
  unfold removedIn
  rw [log_primeProduct (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2),
    Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hsub

private lemma inv_sq_sum_le {y b : ℕ} (hy : 0 < y) (hb : y ≤ b) :
    (∑ n ∈ Finset.Ioc y b, ((n : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ := by
  have htel : (∑ n ∈ Finset.Ioc y b, ((n : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Finset.sum_Ioc_succ_top hb]
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hy.trans_le hb
      have hstep : (((b + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (b : ℝ)⁻¹ - ((b + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp
        nlinarith
      push_cast at hstep ⊢
      linarith
  exact htel.trans (sub_le_self _ (by positivity))

private lemma retained_mass_le {b y : ℕ} (hy : 0 < y) (hby : y ≤ b) (P : Finset ℕ) :
    (∑ p ∈ (sievePrimes b y \ P), (b : ℝ) / (p : ℝ) ^ 2) ≤ (b : ℝ) / y := by
  have hsubset : sievePrimes b y \ P ⊆ Finset.Ioc y b := by
    intro p hp
    obtain ⟨hpb, hpy⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1
    obtain ⟨hpb, hprime⟩ := Nat.mem_primesLE.mp hpb
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hpy (Nat.mem_primesLE.mpr ⟨h, hprime⟩)), hpb⟩
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans
    (inv_sq_sum_le hy hby)

private lemma card_removed_log_le {a z : ℕ} (hz : z ≤ a) (hzpos : 0 < z) :
    (#(removedIn a z) : ℝ) * Real.log z ≤ Chebyshev.theta a - Chebyshev.theta z := by
  rw [← log_removedIn hz]
  unfold removedIn
  rw [log_primeProduct (fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  have hdata := Finset.mem_sdiff.mp hp
  have hprime := (Nat.mem_primesLE.mp hdata.1).2
  have hzp : z ≤ p := by
    by_contra! h
    exact hdata.2 (Nat.mem_primesLE.mpr ⟨h.le, hprime⟩)
  exact Real.log_le_log (by exact_mod_cast hzpos) (by exact_mod_cast hzp)

private lemma block_total_density_le_separated {b : ℕ} (h : Ready k y P) (hk : k ≤ b)
    (hy : 0 < y) (hyb : y ≤ b) {U : ℝ}
    (hU : ∀ p ∈ P, ((b : ℝ) + 1) / p - 1 ≤ U) :
    (residueSystem h).totalDensity (sieveIndices k y) ≤ (b : ℝ) / y + (#P : ℝ) * U := by
  have hsub : P ⊆ sievePrimes b y := by
    intro p hp
    obtain ⟨hpk, hpy⟩ := Finset.mem_sdiff.mp (h.removed_active hp)
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpk
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hk, hprime⟩, hpy⟩
  apply (block_total_density_le h hk (fun _ hp => (Finset.mem_sdiff.mp (hsub hp)).1)).trans
  have hsplit := Finset.sum_sdiff (f := densityMajorant b P) hsub
  rw [← hsplit]
  apply add_le_add
  · refine le_trans ?_ (retained_mass_le hy hyb P)
    apply Finset.sum_le_sum
    intro p hp
    rw [densityMajorant, if_neg (Finset.mem_sdiff.mp hp).2]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    rw [densityMajorant, if_pos hp]
    exact hU p hp

private lemma log_multiplier_budget {a z y T : ℕ} (hz : z ≤ a)
    (hT : 0 < T)
    (hlog : Real.log T + Chebyshev.theta y ≤ Chebyshev.theta a - Chebyshev.theta z) :
    T * primeProduct y.primesLE ≤ primeProduct (removedIn a z) := by
  have hy := smallProduct_pos y
  have hd := primeProduct_pos (P := removedIn a z) fun _ hp =>
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hyR : (0 : ℝ) < primeProduct y.primesLE := by exact_mod_cast hy
  have hdR : (0 : ℝ) < primeProduct (removedIn a z) := by exact_mod_cast hd
  have hC := log_primeProduct (S := y.primesLE) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at hC
  rw [← log_removedIn hz, ← hC, ← Real.log_mul hTp.ne' hyR.ne'] at hlog
  have hfit := (Real.log_le_log_iff (mul_pos hTp hyR) hdR).mp hlog
  exact_mod_cast hfit

private lemma large_parameters {k : ℕ} (hk : 4000000 ≤ k) :
    let y := k / 192
    let z := 31 * k / 32
    3 ≤ y ∧ y ≤ z ∧ z ≤ k ∧ 2 * k < (y + 1) * (y + 1) ∧
      k ≤ 2 * z ∧ 2 * (k + 1) ≤ 3 * (z + 1) := by
  let y := k / 192
  let z := 31 * k / 32
  have hylo : 192 * (y + 1) > k := by dsimp [y]; omega
  have hybig : 2 * 192 ≤ y + 1 := by dsimp [y]; omega
  have hmul : 2 * 192 * (y + 1) ≤ (y + 1) * (y + 1) :=
    Nat.mul_le_mul_right _ hybig
  change 3 ≤ y ∧ y ≤ z ∧ z ≤ k ∧ 2 * k < (y + 1) * (y + 1) ∧
    k ≤ 2 * z ∧ 2 * (k + 1) ≤ 3 * (z + 1)
  exact ⟨by dsimp [y]; omega, by dsimp [y, z]; omega, by dsimp [z]; omega,
    (show 2 * k < 2 * 192 * (y + 1) by omega).trans_le hmul,
    by dsimp [z]; omega, by dsimp [z]; omega⟩

private lemma odd_degree_from_density {M : ℝ} (hM : 0 ≤ M) :
    ∃ J : ℕ, Odd J ∧ 5 * M ≤ ((J + 1 : ℕ) : ℝ) ∧ (J : ℝ) ≤ 5 * M + 2 := by
  let d : ℕ := ⌈(5 * M - 1) / 2⌉₊
  refine ⟨2 * d + 1, ⟨d, rfl⟩, ?_, ?_⟩
  · have hceil := Nat.le_ceil ((5 * M - 1) / 2)
    push_cast
    linarith
  · by_cases h : 0 ≤ (5 * M - 1) / 2
    · have hceil := Nat.ceil_lt_add_one h
      push_cast
      linarith
    · have hd : d = 0 := by
        apply Nat.le_zero.mp
        apply Nat.ceil_le.mpr
        simpa only [Nat.cast_zero] using le_of_not_ge h
      simp [hd]
      linarith

private lemma lower_cutoff_log {k : ℕ} (hk : 4000000 ≤ k) :
    (15 : ℝ) < Real.log (31 * k / 32 : ℕ) := by
  have hN : (3875000 : ℕ) ≤ 31 * k / 32 := by omega
  apply (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < 31 * k / 32 by omega))).2
  calc
    Real.exp 15 = (Real.exp 1) ^ (15 : ℕ) := by
      simpa using Real.exp_nat_mul 1 15
    _ ≤ (2.72 : ℝ) ^ (15 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
    _ < 3875000 := by norm_num
    _ ≤ (31 * k / 32 : ℕ) := by exact_mod_cast hN

private lemma theta_window_from_explicit
    (hθ : ∀ x : ℝ, 3594641 ≤ x → |Chebyshev.theta x - x| ≤ (1 / 5) * x / Real.log x ^ 2)
    {k : ℕ} (hk : 4000000 ≤ k) :
    let z := 31 * k / 32
    (0.0294 : ℝ) * k ≤ Chebyshev.theta k - Chebyshev.theta z ∧
      Chebyshev.theta k - Chebyshev.theta z ≤ (0.0331 : ℝ) * k := by
  let z := 31 * k / 32
  change 0.0294 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z ∧
    Chebyshev.theta k - Chebyshev.theta z ≤ 0.0331 * (k : ℝ)
  have hzN : 3875000 ≤ z := by dsimp [z]; omega
  have hzkN : z ≤ k := by dsimp [z]; omega
  have hlogZ : 15 < Real.log (z : ℝ) := lower_cutoff_log hk
  have hlogK : 15 < Real.log (k : ℝ) := hlogZ.trans_le
    (Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast hzkN))
  have hθbound (x : ℝ) (hx : 3594641 ≤ x) (hl : 15 < Real.log x) :
      |Chebyshev.theta x - x| ≤ x / 1125 := by
    apply (hθ x hx).trans
    calc
      _ ≤ (1 / 5) * x / 225 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
      _ = _ := by ring
  have hθz := abs_le.mp (hθbound z (by exact_mod_cast (show 3594641 ≤ z by omega)) hlogZ)
  have hθk := abs_le.mp (hθbound k (by exact_mod_cast (show 3594641 ≤ k by omega)) hlogK)
  have hzlowerN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzupperN : 32 * z ≤ 31 * k := by dsimp [z]; omega
  have hzlower : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzlowerN
  have hzupper : 32 * (z : ℝ) ≤ 31 * (k : ℝ) := by exact_mod_cast hzupperN
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  constructor <;> linarith

private lemma log_ratio_bounds {k : ℕ} (hk : 4000000 ≤ k) :
    (15 : ℝ) < Real.log k ∧ Real.log (k : ℝ) / k ≤ 1 / 250000 := by
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 15 < Real.log (k : ℝ) := by
    have hz : 31 * k / 32 ≤ k := by omega
    exact (lower_cutoff_log hk).trans_le
      (Real.log_le_log (by exact_mod_cast (show 0 < 31 * k / 32 by omega)) (by exact_mod_cast hz))
  refine ⟨hlog, ?_⟩
  have hbase : Real.log (4000000 : ℝ) ≤ 16 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4000000)).2
    rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc
      _ ≤ (2.7 : ℝ) ^ (16 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hm : Real.log (k : ℝ) / k ≤ Real.log (4000000 : ℝ) / 4000000 :=
    Real.log_div_self_antitoneOn (show Real.exp 1 ≤ 4000000 by linarith [Real.exp_one_lt_three])
      (show Real.exp 1 ≤ k by linarith [Real.exp_one_lt_three]) hkR
  exact hm.trans (by linarith)

private lemma cutoff_log_ratio {k : ℕ} (hk : 4000000 ≤ k) :
    (0.997 : ℝ) * Real.log k ≤ Real.log (31 * k / 32 : ℕ) := by
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  let z := 31 * k / 32
  change _ ≤ Real.log (z : ℝ)
  have hzN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzR : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzN
  have hcut : (0.966 : ℝ) * k ≤ z := by linarith
  have hconst : -(0.04 : ℝ) ≤ Real.log 0.966 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
    nlinarith only [Real.add_one_le_exp (0.04 : ℝ)]
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 0.966) hkpos) hcut
  rw [Real.log_mul (by norm_num) hkpos.ne'] at hlog
  have hl := (log_ratio_bounds hk).1
  linarith

private lemma infinite_density_budget {k : ℕ} (hk : 4000000 ≤ k)
    (hw : Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ) ≤ (0.0349 : ℝ) * k)
    (h : Ready k (k / 192) (removedIn k (31 * k / 32))) :
    (residueSystem h).totalDensity (sieveIndices k (k / 192)) ≤
      (0.00191 : ℝ) * k / Real.log k := by
  let y := k / 192
  let z := 31 * k / 32
  let P := removedIn k z
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨hlog, hratio⟩ := log_ratio_bounds hk
  have hlogpos : 0 < Real.log (k : ℝ) := by linarith
  have hzpos : 0 < z := by dsimp [z]; omega
  have hzy : z ≤ k := by dsimp [z]; omega
  have hypos : 0 < y := by dsimp [y]; omega
  have hyk : y ≤ k := by dsimp [y]; omega
  have hyR : (0 : ℝ) < y := by exact_mod_cast hypos
  have hzN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzR : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzN
  have hyN : k ≤ 192 * y + 191 := by dsimp [y]; omega
  have hyRN : (k : ℝ) ≤ 192 * (y : ℝ) + 191 := by exact_mod_cast hyN
  have hym : (191 : ℝ) ≤ y := by exact_mod_cast (show 191 ≤ y by dsimp [y]; omega)
  have hret : (k : ℝ) / y ≤ 193 := (div_le_iff₀ hyR).mpr (by linarith)
  have htop : ∀ p ∈ P, ((k : ℝ) + 1) / p - 1 ≤ 0.0323 := by
    intro p hp
    have hpdata := Finset.mem_sdiff.mp hp
    have hprime := (Nat.mem_primesLE.mp hpdata.1).2
    have hzp : z < p := lt_of_not_ge fun hle =>
      hpdata.2 (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hzpR : (z : ℝ) ≤ p := by exact_mod_cast hzp.le
    have hdiv : ((k : ℝ) + 1) / p ≤ 1.0323 := (div_le_iff₀ hpR).mpr (by linarith)
    linarith
  have hcardlog := (card_removed_log_le hzy hzpos).trans hw
  have hcomparison : 0.997 * Real.log (k : ℝ) ≤ Real.log (z : ℝ) := cutoff_log_ratio hk
  have hun : (0 : ℝ) ≤ #P := by positivity
  have hcard : (#P : ℝ) ≤ 0.0351 * k / Real.log k := by
    apply (le_div_iff₀ hlogpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hcomparison hun
    nlinarith only [hmul, hcardlog, show 0 ≤ (k : ℝ) by positivity]
  have hsum := block_total_density_le_separated h (le_refl k) hypos hyk htop
  have hratio' : Real.log (k : ℝ) ≤ k / 250000 := by
    have hmul := (div_le_iff₀ hkpos).mp hratio
    linarith
  have h193 : (193 : ℝ) ≤ 0.000772 * k / Real.log k := by
    apply (le_div_iff₀ hlogpos).mpr
    linarith
  have hremoved := mul_le_mul_of_nonneg_right hcard (by norm_num : (0 : ℝ) ≤ 0.0323)
  have hpositive : (0 : ℝ) ≤ (k : ℝ) / Real.log k := div_nonneg hkpos.le hlogpos.le
  calc
    _ ≤ (k : ℝ) / y + (#P : ℝ) * 0.0323 := hsum
    _ ≤ _ := by
      have hret' := hret.trans h193
      have hretNorm : (k : ℝ) / y ≤ 0.000772 * ((k : ℝ) / Real.log k) := by
        simpa only [mul_div_assoc] using hret'
      have hremovedNorm : (#P : ℝ) * 0.0323 ≤ 0.00113373 * ((k : ℝ) / Real.log k) := by
        convert hremoved using 1 <;> first | rfl | ring
      rw [mul_div_assoc]
      linarith only [hretNorm, hremovedNorm, hpositive]

/-- Effective infinite-range step using the prime weight in a single short interval. -/
private lemma witness_infinite_of_theta_window
    (k : ℕ) (hk : 4000000 ≤ k)
    (hwindow : (0.0276 : ℝ) * k ≤ Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ))
    (hwindowUpper : Chebyshev.theta k - Chebyshev.theta (31 * k / 32 : ℕ) ≤ (0.0349 : ℝ) * k) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let y := k / 192
  let z := 31 * k / 32
  let M : ℝ := 0.00191 * k / Real.log k
  let q : ℝ := Real.exp (0.0202 * k)
  let T : ℕ := ⌊q⌋₊
  have hkR : (4000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨hlog, hratio⟩ := log_ratio_bounds hk
  have hlogpos : (0 : ℝ) < Real.log k := by linarith
  have hlogub : Real.log (k : ℝ) ≤ k / 250000 := by
    have hm := (div_le_iff₀ hkpos).mp hratio
    linarith
  have hmone : 1 ≤ M := by
    dsimp [M]
    apply (le_div_iff₀ hlogpos).mpr
    linarith
  have hmub : M ≤ (0.00191 / 15 : ℝ) * k := by
    dsimp [M]
    calc
      _ ≤ 0.00191 * (k : ℝ) / 15 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  obtain ⟨hy, hyz, hz, hsq, htop, hhalf⟩ := large_parameters hk
  let h : Ready k y (removedIn k z) :=
    block_ready (le_refl k) (le_refl k) hyz hsq htop
  have hyN : 192 * y ≤ k := by dsimp [y]; omega
  have hyR : 192 * (y : ℝ) ≤ k := by exact_mod_cast hyN
  have hlogFour : Real.log (4 : ℝ) ≤ 1.387 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hsmall : Chebyshev.theta y ≤ 0.00723 * (k : ℝ) := by
    calc
      _ ≤ Real.log 4 * (y : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ 1.387 * (y : ℝ) := mul_le_mul_of_nonneg_right hlogFour (by positivity)
      _ ≤ _ := by linarith
  have hq2 : (2 : ℝ) ≤ q := by
    have hn : (1 : ℝ) ≤ 0.0202 * (k : ℝ) := by linarith
    exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hn)
  have hTpos : 0 < T := Nat.floor_pos.mpr (by linarith)
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  have hTupper : (T : ℝ) ≤ q := Nat.floor_le (by linarith)
  have hTlower : q / 2 ≤ (T : ℝ) := by
    have hl := Nat.lt_floor_add_one q
    change q < (T : ℝ) + 1 at hl
    linarith
  have hlogUpper : Real.log (T : ℝ) ≤ 0.0202 * k := by
    have hn := Real.log_le_log hTR hTupper
    simpa [q, Real.log_exp] using hn
  have hlogTwo : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogLower : 0.0201 * (k : ℝ) ≤ Real.log T := by
    have hn := Real.log_le_log (by dsimp [q]; positivity : 0 < q / 2) hTlower
    rw [Real.log_div (by dsimp [q]; positivity) (by norm_num)] at hn
    simp only [q, Real.log_exp] at hn
    linarith
  have hTfit := log_multiplier_budget hz hTpos
    (show Real.log (T : ℝ) + Chebyshev.theta y ≤ Chebyshev.theta k - Chebyshev.theta z by
      change 0.0276 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z at hwindow
      linarith)
  obtain ⟨J, hodd, hdegree, hJ⟩ := odd_degree_from_density (show 0 ≤ M by linarith)
  apply witness_of_log_budget h hy (by omega) hTfit hTpos hodd hdegree hmone
    (fun i _ => block_local_density_le_half (le_refl k) hsq hhalf h i)
    (infinite_density_budget hk hwindowUpper h)
  have hMlog : M * Real.log (k : ℝ) = 0.00191 * k :=
    div_mul_cancel₀ _ hlogpos.ne'
  have hmul := mul_le_mul_of_nonneg_right hJ hlogpos.le
  have hdiscrepancy : ((2 * J : ℕ) : ℝ) * Real.log k ≤ 0.0191 * k + 4 * Real.log k := by
    push_cast
    nlinarith only [hmul, hMlog]
  linarith only [hdiscrepancy, hlogub, hlogTwo, hmub, hlogLower, hkR]

private lemma prime_power_correction {x : ℝ} (hx : 100000000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 0.004 * x := by
  have hxpos : 0 < x := by linarith
  have hExp2 : Real.exp 2 ≤ (100000000 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 2
    norm_num at h ⊢
    linarith
  have hlog8 : Real.log (100000000 : ℝ) ≤ 20 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (show (100000000 : ℝ) ≤ (2.7 : ℝ) ^ (20 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hs8 : Real.sqrt (100000000 : ℝ) = 10000 := by norm_num
  have hratio := Real.log_div_sqrt_antitoneOn
    (show Real.exp 2 ≤ 100000000 from hExp2) (show Real.exp 2 ≤ x from hExp2.trans hx) hx
  change Real.log x / Real.sqrt x ≤ Real.log 100000000 / Real.sqrt 100000000 at hratio
  rw [hs8] at hratio
  have hlog : Real.log x ≤ 0.002 * Real.sqrt x := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hxpos)).mp
    linarith
  have hsquare := Real.sq_sqrt hxpos.le
  exact (Chebyshev.psi_sub_theta_le (by linarith)).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x), hsquare])

private lemma theta_from_psi_uniform
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    {x : ℝ} (hx : 100000000 ≤ x) :
    x * (1 - 0.0055) ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ x * (1 + 0.0015) := by
  have hl : 17 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact ((pow_le_pow_left₀ (Real.exp_nonneg 1) (show Real.exp 1 ≤ 2.72 by
      linarith [Real.exp_one_lt_d9]) 17).trans (by norm_num : (2.72 : ℝ) ^ (17 : ℕ) ≤ 100000000)).trans hx
  have hs : x / (40 * Real.log x) ≤ 0.0015 * x := by
    calc
      _ ≤ x / (40 * 17) := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := by linarith
  have hpsi := abs_le.mp ((hψ x hx).trans hs)
  have hcorr := prime_power_correction hx
  have htp := Chebyshev.theta_le_psi x
  constructor <;> linarith

private lemma theta_from_psi_large
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    {x : ℝ} (hx : 100000000 ≤ x) :
    x * (1 - 0.0021) ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ x * (1 + 0.0015) := by
  have hp := theta_from_psi_uniform hψ hx
  have hxp : 0 < x := by linarith
  have hs10 : Real.sqrt (100000000 : ℝ) = 10000 := by norm_num
  have hC := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hr2 : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have hbound {v : ℝ} (hv : 0 ≤ v) : Chebyshev.psi v ≤ (Real.log 4 + 4) * v :=
    Chebyshev.psi_le_const_mul_self hv
  have hbound2 : Chebyshev.psi (Real.sqrt x) ≤ 5.4 * Real.sqrt x := by
    have hl : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    exact (hbound (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hr3 : x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x / 20 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr
    have hbase : (20 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have ht := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 20 ^ (6 : ℝ))
        (show (20 : ℝ) ^ (6 : ℝ) ≤ x by
          rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]; norm_num; linarith)
        (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20),
        show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at ht
      exact ht
    calc
      _ ≤ x ^ (3 : ℝ)⁻¹ * x ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hxp.le _)
      _ = _ := by rw [← Real.rpow_add hxp, Real.sqrt_eq_rpow]; norm_num
  have hr5 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ 5.4 * (Real.sqrt x / 20) := by
    have hbound3 := hbound (Real.rpow_nonneg hxp.le (3 : ℝ)⁻¹)
    have hl : Real.log (4 : ℝ) ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    calc
      _ ≤ (Real.log 4 + 4) * x ^ (3 : ℝ)⁻¹ := hbound3
      _ ≤ 5.4 * (Real.sqrt x / 20) := by
        gcongr
        linarith
  have hCsmall : Chebyshev.psi x - Chebyshev.theta x ≤ 6 * Real.sqrt x := by
    rw [hr2] at hC
    have h5 := (Chebyshev.psi_mono hr5).trans h3
    have hs0 := Real.sqrt_nonneg x
    have hh : 5.4 * (Real.sqrt x / 20) = 0.27 * Real.sqrt x := by ring
    rw [hh] at h3 h5
    linarith
  have hs : (10000 : ℝ) ≤ Real.sqrt x := by
    rw [← hs10]; exact Real.sqrt_le_sqrt hx
  have hfactor : Chebyshev.psi x - Chebyshev.theta x ≤ 0.0006 * x := by
    have hp := Real.sq_sqrt hxp.le
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
    nlinarith only [hCsmall, hp, hm]
  have hl : 17 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact ((pow_le_pow_left₀ (Real.exp_nonneg 1) (show Real.exp 1 ≤ 2.72 by
      linarith [Real.exp_one_lt_d9]) 17).trans (by norm_num : (2.72 : ℝ) ^ (17 : ℕ) ≤ 100000000)).trans hx
  have he : x / (40 * Real.log x) ≤ 0.0015 * x := by
    calc
      _ ≤ x / (40 * 17) := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := by linarith
  exact ⟨by linarith only [(abs_le.mp ((hψ x hx).trans he)).1, hfactor], hp.2⟩

private lemma witness_of_schoenfeld
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    (k : ℕ) (hk : 104000000 ≤ k) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  let z : ℕ := 31 * k / 32
  have hz : 100000000 ≤ z := by dsimp [z]; omega
  have hk0 : 100000000 ≤ k := by omega
  have hkZ := theta_from_psi_large hψ (show (100000000 : ℝ) ≤ z by exact_mod_cast hz)
  have hkK := theta_from_psi_large hψ (show (100000000 : ℝ) ≤ k by exact_mod_cast hk0)
  have hzloN : 31 * k ≤ 32 * z + 31 := by dsimp [z]; omega
  have hzhiN : 32 * z ≤ 31 * k := by dsimp [z]; omega
  have hzlo : 31 * (k : ℝ) ≤ 32 * (z : ℝ) + 31 := by exact_mod_cast hzloN
  have hzhi : 32 * (z : ℝ) ≤ 31 * (k : ℝ) := by exact_mod_cast hzhiN
  have hkR : (104000000 : ℝ) ≤ k := by exact_mod_cast hk
  apply witness_infinite_of_theta_window k (by omega)
  · change 0.0276 * (k : ℝ) ≤ Chebyshev.theta k - Chebyshev.theta z
    linarith only [hkK.1, hkZ.2, hzhi, hkR]
  · change Chebyshev.theta k - Chebyshev.theta z ≤ 0.0349 * (k : ℝ)
    linarith only [hkK.2, hkZ.1, hzlo, hkR]

end

end Erdos1095.Effective

/-- The exact exceptions to the uniform least-common-multiple bound. -/
theorem solution (k : ℕ) (hk : 2 ≤ k) :
    (∃ n : ℕ, k + 1 < n ∧ n < (Finset.Icc 1 k).lcm id ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  apply classification_of_large_witnesses _ k hk
  intro j hj
  by_cases h0 : j < 42513
  · exact Prove2MeErdos1095.finite_witness_7_42513 j hj h0
  by_cases h1 : j < 66887
  · exact Prove2MeErdos1095.finite_witness_42513_66887 j (by omega) h1
  by_cases h2 : j < 88044
  · exact Prove2MeErdos1095.finite_witness_66887_88044 j (by omega) h2
  by_cases h3 : j < 100001
  · exact Prove2MeErdos1095.finite_witness_88044_100001 j (by omega) h3
  by_cases h4 : j < 104000000
  · exact Prove2MeErdos1095.finite_witness_100001_104000000 j (by omega) h4
  · exact Erdos1095.Effective.witness_of_schoenfeld
      (fun x hx => TaoFivePrimes.schoenfeld_psi_error_large x (by norm_num at hx ⊢; exact hx)) j (by omega)

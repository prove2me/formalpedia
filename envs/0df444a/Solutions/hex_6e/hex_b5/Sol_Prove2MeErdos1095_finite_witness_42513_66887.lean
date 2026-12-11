-- Prove2me | solution 1 for Prove2MeErdos1095.finite_witness_42513_66887
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T19:47:43.104049+00:00
-- url     : https://prove2.me/submissions/63882b84-c9e6-4f72-9f33-e33152d533df

import Mathlib

set_option linter.all false
set_option Elab.async false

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



namespace Erdos1095.Effective
private lemma takeWhile_eq_filter_sorted {xs : List ℕ} (hxs : xs.Pairwise (· ≤ ·)) (b : ℕ) :
    xs.takeWhile (fun p => decide (p ≤ b)) = xs.filter (fun p => decide (p ≤ b)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hall, hs⟩ := List.pairwise_cons.1 hxs
    by_cases hp : p ≤ b
    · simp [hp, ih hs]
    · have he : xs.filter (fun p => decide (p ≤ b)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        simpa using fun h : q ≤ b => hp ((hall q hq).trans h)
      simp [hp, he]


end Erdos1095.Effective

private def progressionBits (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, count =>
    let half := count / 2
    let low := progressionBits step fuel half
    let even := low ||| (low <<< (step * half))
    if count % 2 = 0 then even else even ||| (1 <<< (step * (count - 1)))

private lemma shift_mem (lo : ℕ) (a : ℕ → Prop) (i : ℕ) :
    (lo ≤ i ∧ a (i - lo)) ↔ ∃ j, a j ∧ i = lo + j := by
  constructor
  · rintro ⟨hle, ha⟩
    exact ⟨i - lo, ha, by omega⟩
  · rintro ⟨j, ha, rfl⟩
    exact ⟨by omega, by simpa using ha⟩

private lemma progressionBits_get (step fuel count i : ℕ) (hc : count < 2 ^ fuel) :
    (progressionBits step fuel count).testBit i = true ↔ ∃ j < count, i = step * j := by
  induction fuel generalizing count i with
  | zero =>
    have hn : count = 0 := by simpa using hc
    simp [progressionBits, hn]
  | succ fuel ih =>
    have hhalf : count / 2 < 2 ^ fuel := by rw [pow_succ] at hc; omega
    have hlow : (progressionBits step fuel (count / 2)).testBit i = true ↔
        ∃ j < count / 2, i = step * j := ih _ _ hhalf
    have hhigh : ((progressionBits step fuel (count / 2)) <<< (step * (count / 2))).testBit i = true ↔
        ∃ j < count / 2, i = step * (count / 2 + j) := by
      rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih _ _ hhalf]
      constructor
      · rintro ⟨hl, j, hj, he⟩
        exact ⟨j, hj, by rw [Nat.mul_add]; omega⟩
      · rintro ⟨j, hj, he⟩
        rw [Nat.mul_add] at he
        exact ⟨by omega, j, hj, by omega⟩
    have heven : ((progressionBits step fuel (count / 2)) |||
        ((progressionBits step fuel (count / 2)) <<< (step * (count / 2)))).testBit i = true ↔
        ∃ j < 2 * (count / 2), i = step * j := by
      rw [Nat.testBit_lor, Bool.or_eq_true, hlow, hhigh]
      constructor
      · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
        · exact ⟨j, by omega, he⟩
        · exact ⟨count / 2 + j, by omega, he⟩
      · rintro ⟨j, hj, he⟩
        by_cases hl : j < count / 2
        · exact Or.inl ⟨j, hl, he⟩
        · exact Or.inr ⟨j - count / 2, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
    by_cases hz : count % 2 = 0
    · rw [progressionBits, if_pos hz, heven]
      rw [show 2 * (count / 2) = count by omega]
    · have hs : count % 2 = 1 := by omega
      have hon : ((1 : ℕ) <<< (step * (count - 1))).testBit i = true ↔ i = step * (count - 1) := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp [eq_comm]
      rw [progressionBits, if_neg hz, Nat.testBit_lor, Bool.or_eq_true, hon, heven]
      have hlast : 2 * (count / 2) = count - 1 := by omega
      rw [hlast]
      constructor
      · rintro (⟨j, hj, he⟩ | h)
        · exact ⟨j, by omega, he⟩
        · exact ⟨count - 1, by omega, h⟩
      · rintro ⟨j, hj, he⟩
        by_cases h : j < count - 1
        · exact Or.inl ⟨j, h, he⟩
        · have hj' : j = count - 1 := by omega
          exact Or.inr (hj' ▸ he)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : (progressionBits 3 24 1000000 >>> 2999988) = 585 := by decide +kernel

private def columnDigits (f : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (if f 0 then 1 else 0) :: columnDigits (fun j => f (j + 1)) n

private lemma columnDigits_length (f : ℕ → Bool) (n : ℕ) : (columnDigits f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [columnDigits, ih]

private lemma columnDigits_sum (f : ℕ → Bool) (n : ℕ) :
    (columnDigits f n).sum = ∑ j ∈ Finset.range n, if f j then 1 else 0 := by
  induction n generalizing f with
  | zero => simp [columnDigits]
  | succ n ih =>
    rw [columnDigits, List.sum_cons, ih, Finset.sum_range_succ', Nat.add_comm]

private lemma columnDigits_sum_le (f : ℕ → Bool) (n : ℕ) : (columnDigits f n).sum ≤ n := by
  rw [columnDigits_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum (fun j _ => by split <;> omega)
    _ = n := by simp

private lemma columnDigits_testBit (w n i : ℕ) (hw : 0 < w) (f : ℕ → Bool) :
    (Nat.ofDigits (2 ^ w : ℕ) (columnDigits f n)).testBit i = true ↔
      ∃ j < n, i = w * j ∧ f j = true := by
  induction n generalizing f i with
  | zero => simp [columnDigits, Nat.ofDigits]
  | succ n ih =>
    have hbase : 1 < (2 : ℕ) ^ w := one_lt_pow₀ (by decide) (by omega)
    have hbottom : (if f 0 then 1 else 0) < (2 : ℕ) ^ w := by split <;> omega
    rw [columnDigits, Nat.ofDigits_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hbottom]
    by_cases hi : i < w
    · rw [if_pos hi]
      have hb : (if f 0 then 1 else 0 : ℕ).testBit i = true ↔ (i = 0 ∧ f 0 = true) := by
        cases hf : f 0
        · simp [hf]
        · rw [if_pos (by simp [hf]), ← Nat.pow_zero 2, Nat.testBit_two_pow]
          simp [hf, eq_comm]
      rw [hb]
      constructor
      · rintro ⟨rfl, hf⟩
        exact ⟨0, by omega, by simp, hf⟩
      · rintro ⟨j, _, he, hj⟩
        have hz : j = 0 := by
          by_contra hn
          have hge := Nat.mul_le_mul_left w (show 1 ≤ j by omega)
          rw [Nat.mul_one, ← he] at hge
          omega
        subst j
        simpa using And.intro he hj
    · rw [if_neg hi, ih]
      constructor
      · rintro ⟨j, hj, he, hb⟩
        refine ⟨j + 1, by omega, ?_, hb⟩
        rw [Nat.mul_succ]
        omega
      · rintro ⟨j, hj, he, hb⟩
        cases j with
        | zero => simp at he; omega
        | succ j =>
          rw [Nat.mul_succ] at he
          exact ⟨j, by omega, by omega, hb⟩

private def laneCount (x w n lane fuel : ℕ) : ℕ :=
  (((x >>> lane) &&& progressionBits w fuel n) % ((2 : ℕ) ^ w - 1))

private lemma laneCount_spec (x w n lane fuel : ℕ) (hw : 0 < w)
    (hn : n < 2 ^ fuel) (hwcount : n < 2 ^ w - 1) :
    laneCount x w n lane fuel = ∑ j ∈ Finset.range n, if x.testBit (lane + w * j) then 1 else 0 := by
  have hmask : ((x >>> lane) &&& progressionBits w fuel n) =
      Nat.ofDigits (2 ^ w : ℕ) (columnDigits (fun j => x.testBit (lane + w * j)) n) := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_land, Bool.and_eq_true, progressionBits_get _ _ _ _ hn,
      columnDigits_testBit _ _ _ hw, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨hx, j, hj, rfl⟩
      exact ⟨j, hj, rfl, hx⟩
    · rintro ⟨j, hj, rfl, hx⟩
      exact ⟨hx, j, hj, rfl⟩
  rw [laneCount, hmask]
  have hbase : (2 : ℕ) ^ w - 1 > 0 := by omega
  have hmod : (2 : ℕ) ^ w % (2 ^ w - 1) = 1 % (2 ^ w - 1) := by
    conv_lhs => rw [show (2 : ℕ) ^ w = 1 + (2 ^ w - 1) by omega]
    simp
  rw [← columnDigits_sum]
  let ds := columnDigits (fun j => x.testBit (lane + w * j)) n
  change Nat.ofDigits (2 ^ w : ℕ) ds % (2 ^ w - 1) = ds.sum
  have hm := Nat.ofDigits_modEq' (2 ^ w) 1 (2 ^ w - 1) hmod ds
  rwa [Nat.ModEq, Nat.ofDigits_one, Nat.mod_eq_of_lt ((columnDigits_sum_le _ _).trans_lt hwcount)] at hm

private lemma sum_bitGrid (f : ℕ → ℕ) (w n : ℕ) :
    (∑ lane ∈ Finset.range w, ∑ j ∈ Finset.range n, f (lane + w * j)) =
      ∑ i ∈ Finset.range (w * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ (n := n), Finset.sum_add_distrib, ih, Nat.mul_succ]
    rw [Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl (by intro i _; rw [Nat.add_comm])

private def bitCount (x len width fuel : ℕ) : ℕ :=
  let count := (len + width - 1) / width
  let masked := x &&& (2 ^ len - 1)
  ((List.range width).map fun lane => laneCount masked width count lane fuel).sum

private lemma bitCount_spec (x len width fuel : ℕ) (hw : 0 < width)
    (hfuel : (len + width - 1) / width < 2 ^ fuel)
    (hwidth : (len + width - 1) / width < 2 ^ width - 1) :
    bitCount x len width fuel = ∑ i ∈ Finset.range len, if x.testBit i then 1 else 0 := by
  let masked := x &&& (2 ^ len - 1)
  let count := (len + width - 1) / width
  have hc : len ≤ width * count := by
    change len ≤ _ * ((len + width - 1) / width)
    have hle := (Nat.mod_lt (len + width - 1) hw)
    have he := Nat.mod_add_div (len + width - 1) width
    omega
  unfold bitCount
  change ((List.range width).map fun lane => laneCount masked width count lane fuel).sum = _
  rw [← List.sum_toFinset _ (List.nodup_range (n := width)), List.toFinset_range]
  simp_rw [laneCount_spec masked width count _ fuel hw hfuel hwidth]
  rw [sum_bitGrid (fun i => if masked.testBit i then 1 else 0) width count]
  have ht (i : ℕ) : masked.testBit i = (x.testBit i && decide (i < len)) := by
    simp only [masked, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  simp only [ht]
  trans ∑ i ∈ Finset.range len, if (x.testBit i && decide (i < len)) = true then 1 else 0
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hc)
    intro i _ hi
    have hni : ¬i < len := fun h => hi (Finset.mem_range.mpr h)
    simp [hni]
  · exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : bitCount (progressionBits 3 24 1000000) 3000000 22 24 = 1000000 := by decide +kernel

private def geometricBits (step count : ℕ) : ℕ :=
  (2 ^ (step * count) - 1) / (2 ^ step - 1)

private lemma geometricBits_get (step count i : ℕ) (hstep : 0 < step) :
    (geometricBits step count).testBit i = true ↔ ∃ j < count, i = step * j := by
  have hbase : 2 ≤ (2 : ℕ) ^ step := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hstep.ne'
  have hd (n : ℕ) : Nat.ofDigits (2 ^ step : ℕ) (columnDigits (fun _ => true) n) =
      ∑ j ∈ Finset.range n, (2 ^ step : ℕ) ^ j := by
    induction n with
    | zero => simp [columnDigits]
    | succ n ih =>
      rw [columnDigits, Nat.ofDigits_cons, ih, Finset.sum_range_succ']
      simp only [if_true, pow_zero, pow_succ', ← Finset.mul_sum, Nat.add_comm]
  rw [geometricBits, pow_mul, ← Nat.geomSum_eq hbase, ← hd, columnDigits_testBit _ _ _ hstep]
  simp

private def ceilDiv (a d : ℕ) : ℕ := (a + (d - 1)) / d

private lemma lt_ceilDiv_iff {a d j : ℕ} (hd : 0 < d) :
    j < ceilDiv a d ↔ d * j < a := by
  unfold ceilDiv
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, Nat.succ_mul, Nat.mul_comm j d]
  omega

private lemma ceilDiv_le_iff {a d j : ℕ} (hd : 0 < d) :
    ceilDiv a d ≤ j ↔ a ≤ d * j := by
  rw [← not_lt, lt_ceilDiv_iff hd, not_lt]

private def markKernel (lo len d : ℕ) : ℕ :=
  let base := d * d / 2
  let start := base + d * ceilDiv (lo - base) d - lo
  let count := ceilDiv (len - start) d
  geometricBits d count <<< start

private lemma markKernel_spec (lo len d i : ℕ) (hd : 0 < d) (hi : i < len)
    (hlen : len < 2 ^ 27) :
    (markKernel lo len d).testBit i = true ↔ ∃ j, lo + i = d * d / 2 + d * j := by
  let base := d * d / 2
  let shift := ceilDiv (lo - base) d
  let first := base + d * shift
  let start := first - lo
  let count := ceilDiv (len - start) d
  have hfirst : lo ≤ first := by
    have hneed := (ceilDiv_le_iff (a := lo - base) hd).1 (le_refl shift)
    dsimp [first]
    omega
  have hlen' : count ≤ len := by
    apply (ceilDiv_le_iff hd).2
    have hm := Nat.mul_le_mul_right len (show 1 ≤ d by omega)
    simp at hm
    omega
  change (geometricBits d count <<< start).testBit i = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    geometricBits_get _ _ _ hd]
  change (_ ↔ ∃ j, lo + i = base + d * j)
  constructor
  · rintro ⟨hsi, j, _, he⟩
    exact ⟨shift + j, by rw [Nat.mul_add]; dsimp [start, first] at *; omega⟩
  · rintro ⟨j, he⟩
    have hshift : shift ≤ j := (ceilDiv_le_iff hd).2 (by omega)
    have hdj : d * shift ≤ d * j := Nat.mul_le_mul_left d hshift
    have he' : d * (j - shift) = d * j - d * shift := Nat.mul_sub_left_distrib _ _ _
    refine ⟨by dsimp [start, first]; omega, j - shift, ?_, ?_⟩
    · apply (lt_ceilDiv_iff hd).2
      rw [he']
      dsimp [start, first]
      omega
    · rw [he']
      dsimp [start, first]
      omega

private def compositeKernel (lo len : ℕ) (trial : List ℕ) : ℕ :=
  trial.foldl (fun mask d => mask ||| markKernel lo len d) 0

private lemma compositeKernel_spec (lo len : ℕ) (trial : List ℕ) (i : ℕ)
    (hd : ∀ d ∈ trial, 0 < d) (hi : i < len) (hlen : len < 2 ^ 27) :
    (compositeKernel lo len trial).testBit i = true ↔ ∃ d ∈ trial, ∃ j, lo + i = d * d / 2 + d * j := by
  have go (mask : ℕ) (xs : List ℕ) (hp : ∀ d ∈ xs, 0 < d) :
      (xs.foldl (fun mask d => mask ||| markKernel lo len d) mask).testBit i = true ↔
        mask.testBit i = true ∨ ∃ d ∈ xs, ∃ j, lo + i = d * d / 2 + d * j := by
    induction xs generalizing mask with
    | nil => simp
    | cons d xs ih =>
      simp only [List.foldl_cons, ih _ (fun p hp' => hp p (by simp [hp'])), Nat.testBit_lor,
        Bool.or_eq_true, markKernel_spec _ _ _ _ (hp d (by simp)) hi hlen, List.mem_cons,
        or_and_right, exists_or, exists_eq_left, or_assoc]
  simp [compositeKernel, go _ _ hd]

private def sieveKernel (lo len : ℕ) (trial : List ℕ) : ℕ :=
  let candidates := (2 ^ len - 1) ^^^ (if lo = 0 then 1 else 0)
  candidates ^^^ compositeKernel lo len trial

private lemma oddIndexFactor (d t : ℕ) (hd : 0 < d) (ho : d % 2 = 1) :
    (∃ j, t = d * d / 2 + d * j) ↔ d * d ≤ 2 * t + 1 ∧ d ∣ 2 * t + 1 := by
  have hindex (j : ℕ) : d * d / 2 + d * j = (d * (d + 2 * j)) / 2 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    omega
  constructor
  · rintro ⟨j, hj⟩
    rw [hindex] at hj
    have he : d * (d + 2 * j) % 2 = 1 := Nat.odd_mul_odd ho (by omega)
    have heq : d * (d + 2 * j) = 2 * t + 1 := by omega
    rw [← heq]
    exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), dvd_mul_right _ _⟩
  · rintro ⟨hle, v, hv⟩
    rw [hv] at hle
    have hvd : d ≤ v := Nat.le_of_mul_le_mul_left hle hd
    have hpodd : d * v % 2 = 1 := by omega
    rw [Nat.mul_mod, ho, Nat.one_mul, Nat.mod_mod] at hpodd
    have hj : v = d + 2 * ((v - d) / 2) := by omega
    refine ⟨(v - d) / 2, ?_⟩
    rw [hindex, ← hj, ← hv]
    omega

private lemma sieveKernel_spec (lo len : ℕ) (trial : List ℕ) (i : ℕ)
    (htrial : ∀ d ∈ trial, 3 ≤ d ∧ d % 2 = 1)
    (hcover : ∀ d, d.Prime → d ≠ 2 → d * d ≤ 2 * (lo + i) + 1 → d ∈ trial)
    (hi : i < len) (hlen : len < 2 ^ 27) :
    (sieveKernel lo len trial).testBit i = true ↔ (2 * (lo + i) + 1).Prime := by
  have hcomp : (compositeKernel lo len trial).testBit i = true ↔
      ∃ d ∈ trial, d * d ≤ 2 * (lo + i) + 1 ∧ d ∣ 2 * (lo + i) + 1 := by
    rw [compositeKernel_spec _ _ _ _ (fun d hm => by have := (htrial d hm).1; omega) hi hlen]
    exact exists_congr fun d => and_congr_right fun hm =>
      oddIndexFactor d (lo + i) (by have := (htrial d hm).1; omega) (htrial d hm).2
  have hprime_iff : (2 * (lo + i) + 1).Prime ↔
      0 < lo + i ∧ (compositeKernel lo len trial).testBit i = false := by
    rw [← Bool.not_eq_true, hcomp]
    constructor
    · intro hp
      refine ⟨by have := hp.two_le; omega, ?_⟩
      rintro ⟨d, hm, hsq, hdiv⟩
      have hd := (htrial d hm).1
      rcases (Nat.dvd_prime hp).1 hdiv with he | he
      · omega
      · rw [← he] at hsq
        have := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
        omega
    · rintro ⟨hp, hnone⟩
      by_contra hn
      let d := (2 * (lo + i) + 1).minFac
      have hdp : d.Prime := Nat.minFac_prime (by omega)
      have hdvd : d ∣ 2 * (lo + i) + 1 := Nat.minFac_dvd _
      have hd2 : d ≠ 2 := by
        intro he
        rw [he, Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      have hsq : d * d ≤ 2 * (lo + i) + 1 :=
        (Nat.le_div_iff_mul_le hdp.pos).mp (Nat.minFac_le_div (by omega) hn)
      exact hnone ⟨d, hcover d hdp hd2 hsq, hsq, hdvd⟩
  rw [hprime_iff, sieveKernel, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi]
  have hspecial : (if lo = 0 then 1 else 0 : ℕ).testBit i = decide (lo + i = 0) := by
    by_cases hl : lo = 0
    · subst lo
      simp only [if_true, Nat.zero_add]
      rw [← Nat.pow_zero 2, Nat.testBit_two_pow]
      congr 1
      exact propext eq_comm
    · have hh : lo + i ≠ 0 := by omega
      simp [hl, hh]
  rw [hspecial]
  by_cases hz : lo + i = 0
  · have hno : (compositeKernel lo len trial).testBit i = false := by
      rw [← Bool.not_eq_true, hcomp]
      rintro ⟨d, hd, hs, _⟩
      have hp := (htrial d hd).1
      have hm := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
      simp at hm
      omega
    simp [hi, hz, hno]
  · have hz' : 0 < lo + i := by omega
    rw [decide_eq_false hz]
    cases h : (compositeKernel lo len trial).testBit i <;> simp [hz']

private def indexBits (xs : List ℕ) : ℕ :=
  xs.foldl (fun bits i => bits ||| (1 <<< (i + 1))) 0

private lemma indexBits_get (xs : List ℕ) (i : ℕ) :
    (indexBits xs).testBit i = true ↔ ∃ j ∈ xs, i = j + 1 := by
  have go (xs : List ℕ) (bits : ℕ) :
      (xs.foldl (fun bits j => bits ||| (1 <<< (j + 1))) bits).testBit i = true ↔
        bits.testBit i = true ∨ ∃ j ∈ xs, i = j + 1 := by
    induction xs generalizing bits with
    | nil => simp
    | cons j xs ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_lor, Bool.or_eq_true, Nat.one_shiftLeft,
        Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_and_right, exists_or, exists_eq_left,
        or_assoc, eq_comm (a := j + 1)]
  simp [indexBits, go]

private def trialSmall : List ℕ :=
  (List.range 102).filter (fun d => decide (3 ≤ d ∧ d % 2 = 1 ∧ d.Prime))

private lemma trialSmall_sound (d : ℕ) (hd : d ∈ trialSmall) : 3 ≤ d ∧ d % 2 = 1 := by
  simp [trialSmall] at hd
  omega

private lemma trialSmall_cover (i d : ℕ) (hi : i < 5100) (hp : d.Prime) (hn : d ≠ 2)
    (hs : d * d ≤ 2 * i + 1) : d ∈ trialSmall := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  have hlt : d < 102 := by
    by_contra! h
    have hk := Nat.mul_le_mul h h
    omega
  simp [trialSmall, hp, hlt, hodd, show 3 ≤ d by have := hp.two_le; omega]

-- Larger trial primes are represented by the index j for the odd number 2*(j+1)+1.
-- The list is checked against the small sieve by the kernel.
private def trialIndexPart0 : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 13, 14, 17, 19, 20, 22, 25, 28, 29, 32, 34, 35, 38, 40, 43, 47, 49, 50, 52, 53, 55, 62, 64, 67, 68, 73, 74, 77, 80, 82, 85, 88, 89, 94, 95, 97, 98, 104, 110, 112, 113, 115, 118, 119, 124, 127, 130, 133, 134, 137, 139, 140, 145, 152, 154, 155, 157, 164, 167, 172, 173, 175, 178, 182, 185, 188, 190, 193, 197, 199, 203, 208, 209, 214, 215, 218, 220, 223, 227, 229, 230, 232, 238, 242, 244, 248, 250, 253, 259, 260, 269, 272, 277, 280, 283, 284, 287, 292, 295, 298, 299, 302, 305, 307, 308, 314, 319, 320, 322, 325, 328, 329]
private def trialIndexPart120 : List ℕ := [335, 337, 340, 344, 349, 353, 358, 362, 365, 368, 370, 374, 377, 379, 383, 385, 392, 397, 403, 404, 409, 410, 412, 413, 418, 425, 427, 428, 430, 437, 439, 440, 442, 452, 454, 458, 463, 467, 469, 472, 475, 482, 484, 487, 490, 494, 497, 503, 505, 508, 509, 514, 515, 518, 523, 524, 529, 530, 533, 542, 544, 545, 547, 550, 553, 557, 560, 563, 574, 575, 580, 584, 589, 592, 595, 599, 605, 607, 610, 613, 614, 617, 623, 628, 637, 638, 640, 643, 644, 647, 649, 650, 652, 658, 659, 662, 679, 682, 685, 689, 698, 703, 710, 712, 713, 715, 718, 722, 724, 725, 728, 734, 739, 740, 742, 743, 745, 748, 754, 760]
private def trialIndexPart240 : List ℕ := [764, 770, 773, 775, 778, 782, 784, 788, 790, 797, 799, 802, 803, 805, 808, 809, 812, 817, 827, 830, 832, 833, 845, 847, 848, 853, 859, 860, 865, 869, 872, 875, 878, 887, 890, 892, 893, 899, 904, 910, 914, 922, 929, 932, 934, 935, 937, 938, 943, 949, 952, 955, 964, 965, 973, 974, 985, 988, 992, 995, 997, 998, 1000, 1004, 1007, 1012, 1013, 1018, 1025, 1030, 1033, 1039, 1040, 1042, 1043, 1048, 1054, 1055, 1063, 1064, 1067, 1069, 1070, 1075, 1079, 1088, 1100, 1102, 1105, 1109, 1117, 1118, 1120, 1124, 1132, 1133, 1135, 1139, 1142, 1145, 1147, 1153, 1154, 1165, 1168, 1169, 1172, 1174, 1177, 1184, 1187, 1189, 1190, 1193, 1195, 1198, 1204, 1207, 1210, 1217]
private def trialIndexPart360 : List ℕ := [1219, 1222, 1228, 1232, 1235, 1237, 1250, 1259, 1264, 1268, 1270, 1273, 1274, 1277, 1288, 1294, 1295, 1303, 1307, 1309, 1315, 1322, 1327, 1328, 1330, 1334, 1337, 1340, 1342, 1343, 1345, 1348, 1352, 1354, 1355, 1358, 1363, 1364, 1369, 1373, 1375, 1382, 1387, 1393, 1394, 1397, 1399, 1400, 1408, 1415, 1417, 1420, 1424, 1427, 1429, 1438, 1442, 1447, 1450, 1453, 1457, 1462, 1468, 1475, 1477, 1480, 1483, 1484, 1498, 1499, 1504, 1508, 1510, 1517, 1519, 1523, 1529, 1532, 1538, 1540, 1543, 1553, 1558, 1559, 1567, 1580, 1582, 1583, 1589, 1592, 1594, 1600, 1603, 1607, 1609, 1613, 1624, 1625, 1627, 1628, 1634, 1648, 1649, 1652, 1655, 1658, 1660, 1663, 1664, 1670, 1672, 1678, 1679, 1684, 1685, 1693, 1694, 1702, 1705, 1715]
private def trialIndexPart480 : List ℕ := [1723, 1727, 1729, 1730, 1732, 1733, 1744, 1748, 1754, 1757, 1762, 1763, 1765, 1768, 1769, 1772, 1777, 1778, 1784, 1789, 1790, 1795, 1802, 1805, 1807, 1810, 1814, 1817, 1820, 1828, 1834, 1835, 1837, 1844, 1847, 1849, 1853, 1858, 1862, 1865, 1868, 1879, 1882, 1883, 1888, 1895, 1897, 1900, 1909, 1910, 1915, 1922, 1924, 1925, 1930, 1937, 1939, 1943, 1952, 1954, 1957, 1958, 1960, 1963, 1964, 1970, 1972, 1982, 1993, 1999, 2000, 2002, 2005, 2008, 2009, 2012, 2023, 2024, 2027, 2035, 2038, 2044, 2045, 2048, 2054, 2062, 2063, 2065, 2068, 2075, 2077, 2078, 2087, 2099, 2104, 2107, 2108, 2113, 2114, 2119, 2120, 2125, 2128, 2129, 2134, 2135, 2140, 2143, 2147, 2162, 2167, 2168, 2173, 2177, 2180, 2185, 2194, 2197, 2203, 2209]
private def trialIndexPart600 : List ℕ := [2210, 2219, 2222, 2224, 2227, 2230, 2239, 2240, 2245, 2252, 2255, 2257, 2258, 2260, 2272, 2273, 2279, 2282, 2290, 2294, 2297, 2300, 2309, 2317, 2318, 2320, 2323, 2324, 2327, 2330, 2335, 2338, 2344, 2350, 2359, 2360, 2363, 2365, 2374, 2378, 2390, 2392, 2393, 2395, 2398, 2399, 2405, 2407, 2414, 2429, 2434, 2437, 2443, 2450, 2453, 2458, 2464, 2465, 2467, 2470, 2474, 2477, 2482, 2483, 2485, 2492, 2495, 2498, 2500, 2503, 2504, 2509, 2510, 2518, 2524, 2528, 2537, 2539, 2542, 2548, 2549, 2552, 2555, 2558, 2572, 2575, 2582, 2584, 2588, 2593, 2597, 2603, 2612, 2614, 2615, 2617, 2629, 2635, 2638, 2639, 2647, 2650, 2653, 2660, 2665, 2672, 2674, 2689, 2692, 2695, 2698, 2702, 2705, 2707, 2708, 2714, 2717, 2719, 2720, 2723]
private def trialIndexPart720 : List ℕ := [2734, 2737, 2738, 2740, 2749, 2750, 2752, 2758, 2759, 2762, 2764, 2777, 2780, 2783, 2785, 2789, 2794, 2810, 2818, 2819, 2822, 2824, 2825, 2827, 2828, 2833, 2840, 2843, 2845, 2849, 2854, 2857, 2867, 2869, 2870, 2873, 2888, 2890, 2894, 2899, 2902, 2905, 2909, 2912, 2918, 2920, 2923, 2924, 2927, 2929, 2932, 2933, 2938, 2939, 2947, 2950, 2960, 2962, 2968, 2975, 2989, 2992, 3002, 3004, 3013, 3017, 3020, 3022, 3025, 3032, 3035, 3038, 3043, 3044, 3049, 3055, 3059, 3064, 3065, 3070, 3074, 3080, 3085, 3097, 3098, 3100, 3104, 3107, 3109, 3113, 3122, 3127, 3130, 3133, 3134, 3137, 3142, 3148, 3149, 3154, 3157, 3160, 3163, 3167, 3170, 3175, 3178, 3179, 3182, 3185, 3188, 3193, 3197, 3209, 3212, 3223, 3224, 3233, 3235, 3239]
private def trialIndexPart840 : List ℕ := [3244, 3259, 3263, 3272, 3274, 3275, 3280, 3283, 3284, 3287, 3289, 3298, 3302, 3308, 3317, 3325, 3328, 3329, 3335, 3338, 3343, 3344, 3349, 3350, 3353, 3358, 3365, 3367, 3379, 3380, 3388, 3389, 3394, 3395, 3400, 3410, 3412, 3413, 3415, 3419, 3427, 3430, 3433, 3434, 3440, 3448, 3452, 3454, 3457, 3472, 3473, 3478, 3479, 3482, 3484, 3487, 3490, 3494, 3497, 3499, 3505, 3508, 3512, 3518, 3520, 3527, 3533, 3538, 3550, 3553, 3559, 3562, 3563, 3574, 3578, 3587, 3592, 3595, 3602, 3604, 3605, 3608, 3613, 3617, 3620, 3622, 3625, 3640, 3647, 3652, 3653, 3659, 3664, 3665, 3673, 3674, 3683, 3695, 3704, 3707, 3715, 3724, 3727, 3728, 3737, 3739, 3742, 3743, 3748, 3752, 3757, 3760, 3763, 3767, 3769, 3772, 3773, 3778, 3779, 3785]
private def trialIndexPart960 : List ℕ := [3787, 3790, 3793, 3794, 3800, 3802, 3809, 3818, 3820, 3823, 3833, 3835, 3839, 3842, 3844, 3848, 3850, 3857, 3860, 3862, 3869, 3875, 3877, 3878, 3893, 3895, 3907, 3910, 3913, 3919, 3925, 3932, 3935, 3937, 3938, 3940, 3949, 3952, 3958, 3962, 3965, 3967, 3973, 3974, 3980, 3995, 4003, 4004, 4007, 4018, 4025, 4028, 4033, 4039, 4042, 4043, 4045, 4049, 4054, 4057, 4060, 4072, 4079, 4082, 4084, 4088, 4094, 4103, 4108, 4109, 4114, 4115, 4117, 4120, 4130, 4133, 4135, 4142, 4144, 4145, 4147, 4154, 4157, 4163, 4175, 4180, 4183, 4187, 4192, 4193, 4208, 4210, 4213, 4214, 4220, 4222, 4229, 4232, 4249, 4255, 4259, 4262, 4267, 4268, 4270, 4280, 4285, 4289, 4297, 4298, 4303, 4310, 4312, 4313, 4319, 4322, 4330, 4333, 4337, 4339]
private def trialIndexPart1080 : List ℕ := [4343, 4345, 4348, 4352, 4355, 4358, 4364, 4367, 4369, 4372, 4375, 4379, 4388, 4390, 4400, 4402, 4408, 4409, 4414, 4417, 4418, 4423, 4429, 4430, 4432, 4442, 4445, 4460, 4463, 4465, 4469, 4474, 4480, 4483, 4484, 4498, 4499, 4502, 4504, 4505, 4513, 4519, 4520, 4523, 4528, 4532, 4544, 4550, 4553, 4562, 4565, 4567, 4574, 4577, 4579, 4585, 4589, 4592, 4598, 4600, 4603, 4609, 4612, 4618, 4619, 4627, 4637, 4639, 4640, 4645, 4654, 4658, 4660, 4667, 4669, 4670, 4673, 4684, 4687, 4694, 4697, 4700, 4705, 4708, 4709, 4714, 4715, 4717, 4718, 4729, 4730, 4732, 4735, 4738, 4744, 4747, 4754, 4759, 4765, 4768, 4772, 4774, 4792, 4799, 4805, 4808, 4810, 4813, 4814, 4820, 4823, 4829, 4837, 4838, 4843, 4847, 4858, 4859, 4865, 4868]
private def trialIndexPart1200 : List ℕ := [4870, 4873, 4882, 4883, 4889, 4892, 4894, 4900, 4904, 4907, 4913, 4915, 4918, 4924, 4927, 4928, 4934, 4940, 4942, 4949, 4952, 4960, 4963, 4964, 4969, 4973, 4982, 4985, 5002, 5003, 5017, 5018, 5029, 5032, 5033, 5038, 5044, 5045, 5048, 5050, 5054, 5065, 5068, 5069, 5074, 5078, 5080, 5083, 5087, 5089, 5095]
private def trialIndices : List ℕ := trialIndexPart0 ++ trialIndexPart120 ++ trialIndexPart240 ++ trialIndexPart360 ++ trialIndexPart480 ++ trialIndexPart600 ++ trialIndexPart720 ++ trialIndexPart840 ++ trialIndexPart960 ++ trialIndexPart1080 ++ trialIndexPart1200

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem trialIndices_verified :
    indexBits trialIndices = sieveKernel 0 5100 trialSmall := by decide +kernel

private def trialLarge : List ℕ := trialIndices.map (fun i => 2 * (i + 1) + 1)

private lemma trialLarge_sound (d : ℕ) (hd : d ∈ trialLarge) : 3 ≤ d ∧ d % 2 = 1 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
  omega

private lemma trialLarge_cover (d : ℕ) (hp : d.Prime) (hn : d ≠ 2) (h : d ≤ 10199) : d ∈ trialLarge := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  let i := d / 2
  have hi : i < 5100 := by dsimp [i]; omega
  have he : 2 * (0 + i) + 1 = d := by dsimp [i]; omega
  have hp' := (sieveKernel_spec 0 5100 trialSmall i trialSmall_sound
    (fun p hp hn hs => trialSmall_cover i p hi hp hn (by simpa using hs)) hi (by decide)).2 (he ▸ hp)
  rw [← trialIndices_verified, indexBits_get] at hp'
  obtain ⟨j, hj, he'⟩ := hp'
  exact List.mem_map.mpr ⟨j, hj, by rw [← he']; simpa using he⟩

private def primesWithin (a b : ℕ) : Finset ℕ := b.primesLE \ a.primesLE

private lemma mem_primesWithin {a b p : ℕ} : p ∈ primesWithin a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp only [primesWithin, Finset.mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp, Nat.not_le, and_comm]

private structure PrimeBin where
  lo : ℕ
  hi : ℕ
  count : ℕ

private def PrimeBin.Valid (bin : PrimeBin) : Prop :=
  bin.lo ≤ bin.hi ∧ bin.count = (primesWithin bin.lo bin.hi).card

private def countPrimeBin (base bits : ℕ) (bin : PrimeBin) : ℕ :=
  let start := (bin.lo + 1) / 2
  let stop := (bin.hi + 1) / 2
  bitCount (bits >>> (start - base)) (stop - start) 20 27 +
    if bin.lo < 2 ∧ 2 ≤ bin.hi then 1 else 0

private lemma countPrimeBin_spec (base len : ℕ) (bin : PrimeBin) (hab : bin.lo ≤ bin.hi)
    (hbase : base ≤ (bin.lo + 1) / 2) (hstop : (bin.hi + 1) / 2 ≤ base + len)
    (hcap : base + len ≤ 52000000) (hlen : len ≤ 4000000) :
    countPrimeBin base (sieveKernel base len trialLarge) bin = (primesWithin bin.lo bin.hi).card := by
  let start := (bin.lo + 1) / 2
  let stop := (bin.hi + 1) / 2
  have hab' : start ≤ stop := by dsimp [start, stop]; omega
  have hn : stop - start ≤ len := by omega
  unfold countPrimeBin
  change bitCount (sieveKernel base len trialLarge >>> (start - base)) (stop - start) 20 27 +
    (if bin.lo < 2 ∧ 2 ≤ bin.hi then 1 else 0) = _
  rw [bitCount_spec _ _ _ _ (by decide) (by omega) (by omega)]
  let f (i : ℕ) := 2 * (start + i) + 1
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hprime (i : ℕ) (hi : i < stop - start) :
      (sieveKernel base len trialLarge >>> (start - base)).testBit i = true ↔ (f i).Prime := by
    rw [Nat.testBit_shiftRight,
      sieveKernel_spec base len trialLarge (start - base + i) trialLarge_sound ?_ (by omega) (by omega)]
    · suffices base + (start - base + i) = start + i by simpa [f, this]
      omega
    · intro d hp htwo hsq
      apply trialLarge_cover d hp htwo
      by_contra! hh
      have hm := Nat.mul_le_mul hh hh
      omega
  have hsum (i : ℕ) (hi : i ∈ Finset.range (stop - start)) :
      (if (sieveKernel base len trialLarge >>> (start - base)).testBit i then 1 else 0) =
        if (f i).Prime then 1 else 0 := by
    exact if_congr (hprime i (Finset.mem_range.mp hi)) rfl rfl
  rw [Finset.sum_congr rfl hsum, Finset.sum_boole]
  let iset := (Finset.range (stop - start)).filter (fun i => (f i).Prime)
  have hset : iset.image f = (primesWithin bin.lo bin.hi).erase 2 := by
    ext p
    simp only [iset, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, mem_primesWithin]
    constructor
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      dsimp [f, start, stop] at *
      exact ⟨by omega, by omega, by omega, hp⟩
    · rintro ⟨h2, ha, hb, hp⟩
      have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
      let i := p / 2 - start
      have he : f i = p := by dsimp [i, f, start]; omega
      exact ⟨i, ⟨by dsimp [i, start, stop]; omega, he ▸ hp⟩, he⟩
  change iset.card + _ = _
  rw [← Finset.card_image_of_injective iset hf, hset]
  by_cases h : bin.lo < 2 ∧ 2 ≤ bin.hi
  · have hm : 2 ∈ primesWithin bin.lo bin.hi := mem_primesWithin.mpr ⟨h.1, h.2, Nat.prime_two⟩
    rw [if_pos h, Finset.card_erase_of_mem hm, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨2, hm⟩)]
  · have hm : 2 ∉ primesWithin bin.lo bin.hi := fun hm => h ⟨(mem_primesWithin.mp hm).1, (mem_primesWithin.mp hm).2.1⟩
    rw [if_neg h, Finset.erase_eq_of_notMem hm, Nat.add_zero]

private def checkPrimeBins (base len : ℕ) (bins : List PrimeBin) : Bool :=
  let bits := sieveKernel base len trialLarge
  decide (base + len ≤ 52000000 ∧ len ≤ 4000000) &&
  bins.all (fun bin => decide (bin.lo ≤ bin.hi ∧ base ≤ (bin.lo + 1) / 2 ∧
    (bin.hi + 1) / 2 ≤ base + len) && (countPrimeBin base bits bin == bin.count))

private lemma checkPrimeBins_sound {base len : ℕ} {bins : List PrimeBin}
    (h : checkPrimeBins base len bins = true) (bin : PrimeBin) (hm : bin ∈ bins) : bin.Valid := by
  simp only [checkPrimeBins, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlo, hbase, hstop⟩, hcount⟩ := h.2 bin hm
  exact ⟨hlo, hcount.symm.trans (countPrimeBin_spec base len bin hlo hbase hstop h.1.1 h.1.2)⟩

private def witnessIndices0 : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 13, 14, 17, 19, 20, 22, 25, 28, 29, 32, 34, 35, 38, 40, 43, 47, 49, 50, 52, 53, 55, 62, 64, 67, 68, 73, 74, 77, 80, 82, 85, 88, 89, 94, 95, 97, 98, 104, 110, 112, 113, 115, 118, 119, 124, 127, 130, 133, 134, 137, 139, 140, 145, 152, 154, 155, 157, 164, 167, 172, 173, 175, 178, 182, 185, 188, 190, 193, 197, 199, 203, 208, 209, 214, 215, 218, 220, 223, 227, 229, 230, 232, 238, 242, 244, 248, 250, 253, 259, 260, 269, 272, 277, 280, 283, 284, 287, 292, 295, 298, 299, 302, 305, 307, 308, 314, 319, 320, 322, 325, 328, 329, 335, 337, 340, 344, 349, 353, 358, 362, 365, 368, 370, 374, 377, 379, 383, 385, 392, 397, 403, 404, 409, 410, 412, 413, 418, 425, 427, 428, 430, 437]
private def witnessIndices150 : List ℕ := [439, 440, 442, 452, 454, 458, 463, 467, 469, 472, 475, 482, 484, 487, 490, 494, 497, 503, 505, 508, 509, 514, 515, 518, 523, 524, 529, 530, 533, 542, 544, 545, 547, 550, 553, 557, 560, 563, 574, 575, 580, 584, 589, 592, 595, 599, 605, 607, 610, 613, 614, 617, 623, 628, 637, 638, 640, 643, 644, 647, 649, 650, 652, 658, 659, 662, 679, 682, 685, 689, 698, 703, 710, 712, 713, 715, 718, 722, 724, 725, 728, 734, 739, 740, 742, 743, 745, 748, 754, 760, 764, 770, 773, 775, 778, 782, 784, 788, 790, 797, 799, 802, 803, 805, 808, 809, 812, 817, 827, 830, 832, 833, 845, 847, 848, 853, 859, 860, 865, 869, 872, 875, 878, 887, 890, 892, 893, 899, 904, 910, 914, 922, 929, 932, 934, 935, 937, 938, 943, 949, 952, 955, 964, 965, 973, 974, 985, 988, 992, 995]
private def witnessIndices300 : List ℕ := [997, 998, 1000, 1004, 1007, 1012, 1013, 1018, 1025, 1030, 1033, 1039, 1040, 1042, 1043, 1048, 1054, 1055, 1063, 1064, 1067, 1069, 1070, 1075, 1079, 1088, 1100, 1102, 1105, 1109, 1117, 1118, 1120, 1124, 1132, 1133, 1135, 1139, 1142, 1145, 1147, 1153, 1154, 1165, 1168, 1169, 1172, 1174, 1177, 1184, 1187, 1189, 1190, 1193, 1195, 1198, 1204, 1207, 1210, 1217, 1219, 1222, 1228, 1232, 1235, 1237, 1250, 1259, 1264, 1268, 1270, 1273, 1274, 1277, 1288, 1294, 1295, 1303, 1307, 1309, 1315, 1322, 1327, 1328, 1330, 1334, 1337, 1340, 1342, 1343, 1345, 1348, 1352, 1354, 1355, 1358, 1363, 1364, 1369, 1373, 1375, 1382, 1387, 1393, 1394, 1397, 1399, 1400, 1408, 1415, 1417, 1420, 1424, 1427, 1429, 1438, 1442, 1447, 1450, 1453, 1457, 1462, 1468, 1475, 1477, 1480, 1483, 1484, 1498, 1499, 1504, 1508, 1510, 1517, 1519, 1523, 1529, 1532, 1538, 1540, 1543, 1553, 1558, 1559, 1567, 1580, 1582, 1583, 1589, 1592]
private def witnessIndices450 : List ℕ := [1594, 1600, 1603, 1607, 1609, 1613, 1624, 1625, 1627, 1628, 1634, 1648, 1649, 1652, 1655, 1658, 1660, 1663, 1664, 1670, 1672, 1678, 1679, 1684, 1685, 1693, 1694, 1702, 1705, 1715, 1723, 1727, 1729, 1730, 1732, 1733, 1744, 1748, 1754, 1757, 1762, 1763, 1765, 1768, 1769, 1772, 1777, 1778, 1784, 1789, 1790, 1795, 1802, 1805, 1807, 1810, 1814, 1817, 1820, 1828, 1834, 1835, 1837, 1844, 1847, 1849, 1853, 1858, 1862, 1865, 1868, 1879, 1882, 1883, 1888, 1895, 1897, 1900, 1909, 1910, 1915, 1922, 1924, 1925, 1930, 1937, 1939, 1943, 1952, 1954, 1957, 1958, 1960, 1963, 1964, 1970, 1972, 1982, 1993, 1999, 2000, 2002, 2005, 2008, 2009, 2012, 2023, 2024, 2027, 2035, 2038, 2044, 2045, 2048, 2054, 2062, 2063, 2065, 2068, 2075, 2077, 2078, 2087, 2099, 2104, 2107, 2108, 2113, 2114, 2119, 2120, 2125, 2128, 2129, 2134, 2135, 2140, 2143, 2147, 2162, 2167, 2168, 2173, 2177, 2180, 2185, 2194, 2197, 2203, 2209]
private def witnessIndices600 : List ℕ := [2210, 2219, 2222, 2224, 2227, 2230, 2239, 2240, 2245, 2252, 2255, 2257, 2258, 2260, 2272, 2273, 2279, 2282, 2290, 2294, 2297, 2300, 2309, 2317, 2318, 2320, 2323, 2324, 2327, 2330, 2335, 2338, 2344, 2350, 2359, 2360, 2363, 2365, 2374, 2378, 2390, 2392, 2393, 2395, 2398, 2399, 2405, 2407, 2414, 2429, 2434, 2437, 2443, 2450, 2453, 2458, 2464, 2465, 2467, 2470, 2474, 2477, 2482, 2483, 2485, 2492, 2495, 2498, 2500, 2503, 2504, 2509, 2510, 2518, 2524, 2528, 2537, 2539, 2542, 2548, 2549, 2552, 2555, 2558, 2572, 2575, 2582, 2584, 2588, 2593, 2597, 2603, 2612, 2614, 2615, 2617, 2629, 2635, 2638, 2639, 2647, 2650, 2653, 2660, 2665, 2672, 2674, 2689, 2692, 2695, 2698, 2702, 2705, 2707, 2708, 2714, 2717, 2719, 2720, 2723, 2734, 2737, 2738, 2740, 2749, 2750, 2752, 2758, 2759, 2762, 2764, 2777, 2780, 2783, 2785, 2789, 2794, 2810, 2818, 2819, 2822, 2824, 2825, 2827, 2828, 2833, 2840, 2843, 2845, 2849]
private def witnessIndices750 : List ℕ := [2854, 2857, 2867, 2869, 2870, 2873, 2888, 2890, 2894, 2899, 2902, 2905, 2909, 2912, 2918, 2920, 2923, 2924, 2927, 2929, 2932, 2933, 2938, 2939, 2947, 2950, 2960, 2962, 2968, 2975, 2989, 2992, 3002, 3004, 3013, 3017, 3020, 3022, 3025, 3032, 3035, 3038, 3043, 3044, 3049, 3055, 3059, 3064, 3065, 3070, 3074, 3080, 3085, 3097, 3098, 3100, 3104, 3107, 3109, 3113, 3122, 3127, 3130, 3133, 3134, 3137, 3142, 3148, 3149, 3154, 3157, 3160, 3163, 3167, 3170, 3175, 3178, 3179, 3182, 3185, 3188, 3193, 3197, 3209, 3212, 3223, 3224, 3233, 3235, 3239, 3244, 3259, 3263, 3272, 3274, 3275, 3280, 3283, 3284, 3287, 3289, 3298, 3302, 3308, 3317, 3325, 3328, 3329, 3335, 3338, 3343, 3344, 3349, 3350, 3353, 3358, 3365, 3367, 3379, 3380, 3388, 3389, 3394, 3395, 3400, 3410, 3412, 3413, 3415, 3419, 3427, 3430, 3433, 3434, 3440, 3448, 3452, 3454, 3457, 3472, 3473, 3478, 3479, 3482, 3484, 3487, 3490, 3494, 3497, 3499]
private def witnessIndices900 : List ℕ := [3505, 3508, 3512, 3518, 3520, 3527, 3533, 3538, 3550, 3553, 3559, 3562, 3563, 3574, 3578, 3587, 3592, 3595, 3602, 3604, 3605, 3608, 3613, 3617, 3620, 3622, 3625, 3640, 3647, 3652, 3653, 3659, 3664, 3665, 3673, 3674, 3683, 3695, 3704, 3707, 3715, 3724, 3727, 3728, 3737, 3739, 3742, 3743, 3748, 3752, 3757, 3760, 3763, 3767, 3769, 3772, 3773, 3778, 3779, 3785, 3787, 3790, 3793, 3794, 3800, 3802, 3809, 3818, 3820, 3823, 3833, 3835, 3839, 3842, 3844, 3848, 3850, 3857, 3860, 3862, 3869, 3875, 3877, 3878, 3893, 3895, 3907, 3910, 3913, 3919, 3925, 3932, 3935, 3937, 3938, 3940, 3949, 3952, 3958, 3962, 3965, 3967, 3973, 3974, 3980, 3995, 4003, 4004, 4007, 4018, 4025, 4028, 4033, 4039, 4042, 4043, 4045, 4049, 4054, 4057, 4060, 4072, 4079, 4082, 4084, 4088, 4094, 4103, 4108, 4109, 4114, 4115, 4117, 4120, 4130, 4133, 4135, 4142, 4144, 4145, 4147, 4154, 4157, 4163, 4175, 4180, 4183, 4187, 4192, 4193]
private def witnessIndices1050 : List ℕ := [4208, 4210, 4213, 4214, 4220, 4222, 4229, 4232, 4249, 4255, 4259, 4262, 4267, 4268, 4270, 4280, 4285, 4289, 4297, 4298, 4303, 4310, 4312, 4313, 4319, 4322, 4330, 4333, 4337, 4339, 4343, 4345, 4348, 4352, 4355, 4358, 4364, 4367, 4369, 4372, 4375, 4379, 4388, 4390, 4400, 4402, 4408, 4409, 4414, 4417, 4418, 4423, 4429, 4430, 4432, 4442, 4445, 4460, 4463, 4465, 4469, 4474, 4480, 4483, 4484, 4498, 4499, 4502, 4504, 4505, 4513, 4519, 4520, 4523, 4528, 4532, 4544, 4550, 4553, 4562, 4565, 4567, 4574, 4577, 4579, 4585, 4589, 4592, 4598, 4600, 4603, 4609, 4612, 4618, 4619, 4627, 4637, 4639, 4640, 4645, 4654, 4658, 4660, 4667, 4669, 4670, 4673, 4684, 4687, 4694, 4697, 4700, 4705, 4708, 4709, 4714, 4715, 4717, 4718, 4729, 4730, 4732, 4735, 4738, 4744, 4747, 4754, 4759, 4765, 4768, 4772, 4774, 4792, 4799, 4805, 4808, 4810, 4813, 4814, 4820, 4823, 4829, 4837, 4838, 4843, 4847, 4858, 4859, 4865, 4868]
private def witnessIndices1200 : List ℕ := [4870, 4873, 4882, 4883, 4889, 4892, 4894, 4900, 4904, 4907, 4913, 4915, 4918, 4924, 4927, 4928, 4934, 4940, 4942, 4949, 4952, 4960, 4963, 4964, 4969, 4973, 4982, 4985, 5002, 5003, 5017, 5018, 5029, 5032, 5033, 5038, 5044, 5045, 5048, 5050, 5054, 5065, 5068, 5069, 5074, 5078, 5080, 5083, 5087, 5089, 5095, 5104, 5110, 5120, 5122, 5125, 5128, 5132, 5134, 5135, 5143, 5149, 5150, 5155, 5159, 5164, 5165, 5167, 5170, 5177, 5183, 5194, 5198, 5212, 5213, 5215, 5225, 5227, 5228, 5230, 5237, 5242, 5248, 5249, 5255, 5263, 5264, 5278, 5282, 5293, 5297, 5299, 5302, 5305, 5312, 5314, 5318, 5324, 5327, 5330, 5332, 5342, 5344, 5353, 5354, 5360, 5363, 5365, 5368, 5375, 5384, 5389, 5393, 5398, 5414, 5417, 5422, 5425, 5428, 5429, 5432, 5440, 5443, 5444, 5450, 5453, 5467, 5468, 5473, 5477, 5485, 5488, 5492, 5495, 5500, 5512, 5522, 5527, 5528, 5533, 5534, 5540, 5542, 5545, 5555, 5557, 5558, 5564, 5573, 5578]
private def witnessIndices1350 : List ℕ := [5579, 5584, 5585, 5587, 5597, 5605, 5618, 5620, 5624, 5627, 5629, 5635, 5638, 5642, 5648, 5654, 5657, 5659, 5663, 5674, 5675, 5683, 5690, 5695, 5698, 5704, 5710, 5717, 5720, 5722, 5732, 5734, 5740, 5743, 5744, 5747, 5750, 5758, 5762, 5773, 5774, 5788, 5792, 5795, 5797, 5807, 5809, 5815, 5827, 5837, 5839, 5843, 5848, 5849, 5857, 5858, 5864, 5870, 5887, 5888, 5890, 5893, 5899, 5902, 5905, 5909, 5912, 5914, 5915, 5918, 5930, 5932, 5942, 5947, 5950, 5953, 5960, 5962, 5965, 5968, 5969, 5975, 5978, 5983, 5984, 5989, 5992, 6002, 6004, 6017, 6019, 6020, 6023, 6034, 6035, 6047, 6049, 6052, 6053, 6055, 6058, 6070, 6073, 6077, 6079, 6080, 6097, 6100, 6104, 6112, 6118, 6119, 6124, 6125, 6130, 6133, 6137, 6139, 6143, 6149, 6160, 6163, 6170, 6172, 6185, 6187, 6188, 6194, 6199, 6203, 6205, 6209, 6215, 6217, 6224, 6227, 6235, 6238, 6242, 6244, 6247, 6250, 6254, 6257, 6262, 6268, 6269, 6272, 6275, 6283]
private def witnessIndices1500 : List ℕ := [6287, 6290, 6293, 6299, 6304, 6305, 6308, 6317, 6319, 6322, 6325, 6328, 6334, 6343, 6347, 6350, 6355, 6359, 6368, 6370, 6377, 6380, 6389, 6394, 6398, 6403, 6409, 6410, 6413, 6419, 6425, 6443, 6445, 6448, 6452, 6454, 6457, 6458, 6460, 6469, 6475, 6478, 6482, 6485, 6488, 6490, 6499, 6500, 6502, 6503, 6515, 6517, 6520, 6523, 6530, 6545, 6548, 6550, 6553, 6559, 6562, 6572, 6574, 6578, 6580, 6584, 6587, 6590, 6592, 6607, 6608, 6613, 6619, 6623, 6628, 6632, 6644, 6647, 6653, 6655, 6662, 6664, 6667, 6668, 6682, 6689, 6697, 6698, 6704, 6707, 6709, 6719, 6724, 6727, 6730, 6733, 6737, 6742, 6748, 6755, 6760, 6767, 6775, 6782, 6787, 6794, 6797, 6805, 6808, 6812, 6815, 6823, 6833, 6838, 6839, 6842, 6844, 6845, 6847, 6853, 6854, 6859, 6860, 6863, 6874, 6877, 6878, 6880, 6889, 6893, 6898, 6902, 6913, 6914, 6919, 6928, 6935, 6937, 6938, 6940, 6949, 6950, 6952, 6955, 6959, 6964, 6965, 6980, 6982, 6997]
private def witnessIndices1650 : List ℕ := [6998, 7003, 7004, 7013, 7015, 7024, 7027, 7034, 7039, 7040, 7042, 7052, 7070, 7073, 7075, 7078, 7085, 7087, 7097, 7102, 7109, 7120, 7123, 7124, 7139, 7145, 7150, 7159, 7160, 7162, 7169, 7172, 7183, 7192, 7193, 7199, 7202, 7204, 7208, 7210, 7214, 7217, 7222, 7223, 7229, 7238, 7243, 7250, 7258, 7265, 7267, 7270, 7273, 7274, 7277, 7279, 7280, 7294, 7295, 7309, 7312, 7313, 7315, 7318, 7325, 7327, 7333, 7340, 7348, 7355, 7357, 7360, 7364, 7367, 7369, 7372, 7375, 7378, 7382, 7384, 7388, 7390, 7397, 7405, 7409, 7412, 7414, 7420, 7424, 7432, 7433, 7438, 7442, 7444, 7447, 7460, 7463, 7468, 7472, 7474, 7477, 7483, 7490, 7505, 7507, 7514, 7525, 7529, 7535, 7537, 7540, 7544, 7549, 7552, 7559, 7564, 7567, 7568, 7573, 7579, 7585, 7592, 7595, 7598, 7607, 7612, 7615, 7619, 7628, 7630, 7633, 7634, 7637, 7642, 7643, 7648, 7652, 7655, 7658, 7663, 7664, 7673, 7678, 7679, 7685, 7687, 7690, 7694, 7699, 7705]
private def witnessIndices1800 : List ℕ := [7712, 7718, 7720, 7724, 7729, 7732, 7735, 7745, 7747, 7754, 7762, 7769, 7774, 7778, 7783, 7789, 7790, 7799, 7802, 7808, 7813, 7819, 7820, 7822, 7823, 7829, 7832, 7834, 7838, 7840, 7862, 7864, 7865, 7867, 7868, 7873, 7879, 7882, 7885, 7892, 7894, 7897, 7900, 7903, 7907, 7910, 7928, 7937, 7939, 7942, 7943, 7949, 7952, 7955, 7958, 7960, 7967, 7978, 7984, 7985, 7994, 7999, 8002, 8015, 8027, 8029, 8030, 8032, 8033, 8035, 8042, 8044, 8047, 8050, 8054, 8062, 8068, 8069, 8090, 8092, 8093, 8095, 8107, 8110, 8113, 8114, 8123, 8125, 8132, 8135, 8149, 8158, 8165, 8168, 8173, 8179, 8180, 8183, 8189, 8204, 8207, 8209, 8212, 8215, 8222, 8224, 8225, 8237, 8239, 8242, 8245, 8258, 8263, 8272, 8275, 8279, 8282, 8285, 8300, 8302, 8308, 8314, 8315, 8323, 8324, 8327, 8329, 8335, 8344, 8345, 8348, 8350, 8363, 8369, 8372, 8378, 8380, 8392, 8404, 8410, 8413, 8414, 8420, 8434, 8438, 8440, 8443, 8449, 8450, 8459]
private def witnessIndices1950 : List ℕ := [8462, 8464, 8467, 8470, 8480, 8488, 8489, 8492, 8495, 8504, 8509, 8512, 8513, 8515, 8519, 8522, 8525, 8537, 8545, 8548, 8552, 8557, 8560, 8567, 8578, 8582, 8590, 8593, 8594, 8600, 8602, 8603, 8614, 8618, 8627, 8644, 8645, 8648, 8657, 8659, 8662, 8665, 8669, 8674, 8678, 8687, 8690, 8692, 8693, 8695, 8699, 8707, 8708, 8714, 8720, 8723, 8732, 8734, 8737, 8740, 8743, 8744, 8747, 8753, 8758, 8768, 8774, 8783, 8785, 8788, 8789, 8797, 8798, 8803, 8810, 8812, 8827, 8828, 8833, 8839, 8840, 8852, 8855, 8863, 8867, 8872, 8873, 8879, 8890, 8893, 8894, 8902, 8912, 8917, 8918, 8924, 8930, 8939, 8944, 8950, 8953, 8954, 8959, 8960, 8963, 8968, 8977, 8978, 8984, 8987, 8989, 8992, 8993, 9005, 9019, 9020, 9022, 9023, 9028, 9029, 9037, 9043, 9047, 9058, 9059, 9062, 9064, 9065, 9070, 9073, 9083, 9089, 9094, 9098, 9104, 9107, 9110, 9113, 9115, 9124, 9125, 9127, 9133, 9142, 9143, 9149, 9152, 9154, 9155, 9163]
private def witnessIndices2100 : List ℕ := [9169, 9175, 9182, 9184, 9188, 9197, 9199, 9205, 9212, 9215, 9218, 9220, 9224, 9227, 9229, 9239, 9245, 9250, 9257, 9259, 9260, 9268, 9269, 9275, 9290, 9292, 9295, 9307, 9317, 9329, 9334, 9338, 9344, 9349, 9355, 9358, 9364, 9370, 9373, 9377, 9385, 9392, 9395, 9397, 9400, 9418, 9428, 9433, 9448, 9454, 9455, 9457, 9458, 9472, 9478, 9485, 9488, 9499, 9503, 9505, 9514, 9517, 9524, 9533, 9535, 9538, 9539, 9542, 9559, 9568, 9569, 9577, 9580, 9589, 9590, 9602, 9604, 9605, 9608, 9614, 9617, 9623, 9628, 9632, 9635, 9643, 9649, 9653, 9658, 9665, 9685, 9688, 9689, 9692, 9694, 9700, 9707, 9709, 9710, 9712, 9713, 9715, 9719, 9722, 9727, 9730, 9733, 9734, 9737, 9740, 9743, 9749, 9752, 9764, 9769, 9770, 9775, 9778, 9784, 9787, 9790, 9797, 9800, 9803, 9829, 9839, 9842, 9847, 9848, 9853, 9857, 9862, 9868, 9874, 9875, 9878, 9880, 9887, 9895, 9899, 9905, 9908, 9919, 9920, 9925, 9929, 9932, 9943, 9944, 9955]
private def witnessIndices2250 : List ℕ := [9958, 9962, 9967, 9973, 9979, 9980, 9985, 9988, 9994, 9995, 9997, 10004, 10009, 10010, 10013, 10022, 10024, 10030, 10034, 10043, 10049, 10052, 10055, 10057, 10060, 10063, 10070, 10072, 10073, 10079, 10085, 10087, 10090, 10099, 10108, 10114, 10115, 10123, 10129, 10133, 10142, 10147, 10160, 10162, 10165, 10169, 10172, 10175, 10177, 10178, 10183, 10193, 10195, 10198, 10202, 10204, 10214, 10219, 10220, 10237, 10238, 10240, 10252, 10253, 10259, 10265, 10270, 10273, 10274, 10280, 10295, 10298, 10304, 10312, 10318, 10319, 10330, 10339, 10345, 10352, 10357, 10358, 10364, 10370, 10372, 10373, 10375, 10378, 10384, 10385, 10393, 10402, 10403, 10423, 10427, 10435, 10438, 10442, 10447, 10448, 10450, 10459, 10463, 10468, 10472, 10478, 10480, 10489, 10490, 10499, 10504, 10505, 10507, 10508, 10510, 10514, 10528, 10529, 10532, 10543, 10549, 10552, 10559, 10568, 10570, 10573, 10577, 10580, 10583, 10588, 10592, 10594, 10595, 10604, 10609, 10612, 10622, 10633, 10637, 10640, 10655, 10657, 10658, 10660, 10669, 10672, 10687, 10688, 10690, 10694]
private def witnessIndices2400 : List ℕ := [10697, 10699, 10702, 10708, 10715, 10732, 10739, 10742, 10744, 10745, 10748, 10750, 10757, 10759, 10760, 10763, 10777, 10778, 10780, 10783, 10787, 10792, 10793, 10798, 10799, 10804, 10805, 10807, 10822, 10823, 10829, 10835, 10840, 10849, 10855, 10862, 10867, 10868, 10874, 10877, 10882, 10885, 10892, 10898, 10900, 10907, 10909, 10918, 10919, 10924, 10928, 10930, 10934, 10939, 10945, 10954, 10963, 10967, 10970, 10979, 10987, 10994, 10997, 11000, 11005, 11012, 11014, 11017, 11018, 11024, 11030, 11032, 11035, 11038, 11044, 11045, 11053, 11054, 11060, 11063, 11065, 11072, 11075, 11077, 11078, 11084, 11093, 11095, 11113, 11122, 11128, 11134, 11135, 11137, 11138, 11140, 11144, 11150, 11152, 11170, 11173, 11182, 11183, 11189, 11194, 11197, 11203, 11215, 11219, 11222, 11225, 11233, 11239, 11240, 11249, 11254, 11264, 11269, 11270, 11273, 11282, 11284, 11285, 11305, 11308, 11309, 11317, 11318, 11320, 11324, 11333, 11338, 11344, 11347, 11348, 11353, 11357, 11359, 11362, 11368, 11369, 11374, 11383, 11387, 11390, 11392, 11402, 11404, 11407, 11425]
private def witnessIndices2550 : List ℕ := [11428, 11429, 11434, 11437, 11449, 11452, 11459, 11467, 11470, 11479, 11480, 11485, 11495, 11500, 11504, 11507, 11509, 11512, 11513, 11518, 11519, 11525, 11527, 11528, 11530, 11534, 11539, 11542, 11548, 11557, 11564, 11570, 11578, 11582, 11585, 11593, 11597, 11599, 11600, 11603, 11612, 11624, 11633, 11638, 11644, 11645, 11647, 11654, 11659, 11662, 11665, 11668, 11677, 11683, 11684, 11698, 11707, 11714, 11722, 11728, 11735, 11747, 11753, 11764, 11767, 11768, 11773, 11777, 11779, 11780, 11782, 11789, 11795, 11798, 11800, 11803, 11810, 11812, 11813, 11815, 11830, 11833, 11834, 11837, 11842, 11843, 11858, 11869, 11870, 11872, 11875, 11879, 11882, 11885, 11893, 11899, 11905, 11908, 11912, 11914, 11915, 11927, 11933, 11935, 11938, 11942, 11945, 11948, 11953, 11954, 11957, 11963, 11977, 11984, 11987, 11989, 11995, 11999, 12002, 12008, 12010, 12013, 12020, 12023, 12029, 12034, 12037, 12040, 12044, 12047, 12050, 12052, 12053, 12055, 12059, 12065, 12067, 12074, 12083, 12088, 12089, 12097, 12100, 12110, 12113, 12118, 12122, 12124, 12139, 12157]
private def witnessIndices2700 : List ℕ := [12163, 12167, 12178, 12184, 12185, 12188, 12194, 12202, 12205, 12208, 12209, 12218, 12220, 12233, 12235, 12239, 12248, 12253, 12257, 12262, 12265, 12272, 12274, 12284, 12295, 12304, 12310, 12314, 12328, 12334, 12337, 12340, 12344, 12347, 12353, 12365, 12373, 12380, 12382, 12389, 12395, 12398, 12403, 12409, 12419, 12422, 12424, 12428, 12437, 12443, 12452, 12457, 12458, 12460, 12470, 12475, 12482, 12484, 12487, 12488, 12493, 12505, 12514, 12515, 12517, 12527, 12535, 12542, 12547, 12554, 12557, 12559, 12562, 12572, 12575, 12580, 12583, 12584, 12590, 12593, 12608, 12613, 12617, 12620, 12622, 12625, 12629, 12649, 12650, 12652, 12653, 12659, 12668, 12670, 12673, 12677, 12682, 12685, 12694, 12703, 12704, 12710, 12718, 12722, 12725, 12727, 12730, 12733, 12734, 12760, 12767, 12769, 12779, 12787, 12788, 12790, 12793, 12799, 12800, 12803, 12809, 12815, 12818, 12820, 12827, 12832, 12835, 12838, 12845, 12850, 12857, 12865, 12869, 12872, 12878, 12880, 12884, 12895, 12898, 12899, 12908, 12919, 12922, 12923, 12932, 12935, 12943, 12950, 12955, 12958]
private def witnessIndices2850 : List ℕ := [12964, 12965, 12968, 12970, 12974, 12983, 12989, 12997, 12998, 13000, 13007, 13009, 13013, 13019, 13025, 13040, 13048, 13052, 13054, 13055, 13058, 13069, 13075, 13079, 13084, 13087, 13090, 13093, 13100, 13103, 13112, 13117, 13123, 13124, 13129, 13130, 13132, 13145, 13147, 13153, 13157, 13159, 13168, 13172, 13177, 13184, 13192, 13195, 13198, 13202, 13207, 13210, 13214, 13217, 13223, 13228, 13238, 13243, 13247, 13249, 13255, 13268, 13277, 13279, 13285, 13294, 13297, 13312, 13315, 13319, 13322, 13333, 13339, 13340, 13342, 13345, 13348, 13349, 13354, 13355, 13357, 13360, 13363, 13364, 13367, 13378, 13387, 13390, 13399, 13405, 13409, 13415, 13418, 13423, 13429, 13430, 13438, 13439, 13444, 13445, 13450, 13459, 13462, 13472, 13474, 13475, 13478, 13489, 13492, 13495, 13504, 13507, 13514, 13520, 13528, 13529, 13532, 13535, 13537, 13544, 13550, 13552, 13553, 13562, 13570, 13588, 13594, 13597, 13604, 13618, 13619, 13625, 13628, 13634, 13637, 13639, 13640, 13648, 13663, 13667, 13679, 13682, 13697, 13702, 13703, 13712, 13714, 13717, 13723, 13727]
private def witnessIndices3000 : List ℕ := [13738, 13739, 13742, 13753, 13762, 13763, 13768, 13769, 13774, 13789, 13790, 13804, 13807, 13814, 13822, 13825, 13835, 13843, 13844, 13847, 13849, 13865, 13867, 13868, 13870, 13873, 13874, 13880, 13882, 13885, 13888, 13894, 13895, 13898, 13900, 13903, 13907, 13910, 13912, 13922, 13924, 13940, 13945, 13949, 13957, 13958, 13969, 13970, 13972, 13975, 13979, 13982, 13990, 13997, 13999, 14008, 14012, 14014, 14024, 14027, 14033, 14039, 14042, 14047, 14048, 14053, 14054, 14060, 14074, 14080, 14089, 14090, 14099, 14104, 14108, 14113, 14137, 14138, 14140, 14143, 14147, 14152, 14153, 14158, 14173, 14174, 14192, 14195, 14200, 14203, 14204, 14213, 14215, 14218, 14222, 14230, 14237, 14245, 14248, 14255, 14257, 14267, 14269, 14272, 14273, 14278, 14284, 14285, 14288, 14294, 14297, 14300, 14302, 14308, 14309, 14312, 14314, 14320, 14323, 14327, 14329, 14330, 14333, 14342, 14347, 14350, 14354, 14360, 14363, 14374, 14375, 14378, 14384, 14393, 14395, 14402, 14405, 14407, 14417, 14420, 14428, 14432, 14434, 14438, 14449, 14453, 14459, 14462, 14465, 14473]
private def witnessIndices3150 : List ℕ := [14479, 14488, 14503, 14507, 14509, 14510, 14512, 14515, 14528, 14530, 14537, 14549, 14560, 14563, 14564, 14567, 14572, 14575, 14582, 14585, 14588, 14594, 14599, 14602, 14603, 14609, 14614, 14620, 14624, 14633, 14642, 14647, 14650, 14654, 14662, 14665, 14668, 14672, 14680, 14690, 14692, 14693, 14698, 14699, 14704, 14710, 14713, 14717, 14720, 14725, 14735, 14740, 14749, 14762, 14764, 14767, 14782, 14783, 14785, 14789, 14792, 14798, 14804, 14813, 14815, 14819, 14830, 14833, 14834, 14840, 14857, 14860, 14869, 14875, 14878, 14879, 14893, 14900, 14908, 14915, 14917, 14924, 14930, 14932, 14935, 14938, 14939, 14957, 14959, 14962, 14972, 14978, 14990, 14993, 15004, 15005, 15013, 15022, 15028, 15034, 15043, 15044, 15047, 15050, 15053, 15055, 15058, 15065, 15067, 15068, 15079, 15083, 15089, 15092, 15097, 15100, 15104, 15110, 15119, 15125, 15128, 15133, 15134, 15145, 15152, 15155, 15158, 15160, 15169, 15172, 15182, 15193, 15194, 15200, 15212, 15214, 15223, 15232, 15233, 15244, 15245, 15247, 15253, 15257, 15263, 15268, 15275, 15277, 15278, 15287]
private def witnessIndices3300 : List ℕ := [15295, 15314, 15317, 15320, 15323, 15329, 15334, 15337, 15343, 15347, 15350, 15352, 15355, 15362, 15377, 15380, 15385, 15389, 15400, 15403, 15407, 15413, 15418, 15419, 15424, 15425, 15428, 15433, 15434, 15439, 15445, 15454, 15464, 15467, 15469, 15473, 15484, 15487, 15490, 15505, 15508, 15515, 15518, 15524, 15530, 15533, 15538, 15539, 15544, 15559, 15560, 15568, 15572, 15574, 15575, 15578, 15587, 15589, 15590, 15593, 15595, 15608, 15610, 15614, 15617, 15622, 15623, 15625, 15628, 15632, 15634, 15637, 15652, 15658, 15659, 15662, 15665, 15667, 15677, 15688, 15692, 15694, 15695, 15697, 15733, 15737, 15739, 15743, 15754, 15755, 15757, 15764, 15769, 15770, 15772, 15782, 15785, 15790, 15799, 15802, 15812, 15820, 15823, 15827, 15830, 15832, 15842, 15848, 15859, 15860, 15862, 15863, 15869, 15874, 15883, 15884, 15895, 15898, 15907, 15922, 15923, 15928, 15935, 15940, 15944, 15952, 15977, 15980, 15985, 15989, 15994, 16000, 16003, 16012, 16013, 16024, 16027, 16028, 16030, 16033, 16037, 16040, 16043, 16048, 16057, 16058, 16069, 16070, 16078, 16085]
private def witnessIndices3450 : List ℕ := [16090, 16093, 16094, 16100, 16105, 16115, 16117, 16124, 16127, 16129, 16147, 16148, 16150, 16153, 16159, 16160, 16162, 16169, 16175, 16178, 16180, 16183, 16184, 16187, 16189, 16199, 16204, 16205, 16210, 16213, 16219, 16220, 16232, 16238, 16244, 16247, 16250, 16252, 16264, 16265, 16267, 16279, 16280, 16283, 16285, 16288, 16292, 16300, 16303, 16304, 16309, 16315, 16322, 16325, 16342, 16345, 16352, 16355, 16357, 16358, 16373, 16384, 16388, 16390, 16393, 16397, 16399, 16400, 16414, 16415, 16418, 16420, 16433, 16442, 16453, 16454, 16457, 16465, 16468, 16469, 16477, 16483, 16484, 16490, 16492, 16495, 16498, 16505, 16510, 16513, 16517, 16523, 16525, 16534, 16535, 16540, 16544, 16552, 16555, 16558, 16573, 16574, 16579, 16588, 16589, 16594, 16598, 16600, 16604, 16610, 16622, 16642, 16643, 16649, 16654, 16657, 16663, 16664, 16670, 16672, 16673, 16675, 16678, 16687, 16694, 16700, 16703, 16705, 16712, 16727, 16729, 16733, 16738, 16742, 16745, 16750, 16759, 16763, 16765, 16772, 16780, 16783, 16787, 16789, 16792, 16793, 16798, 16799, 16805, 16807]
private def witnessIndices3600 : List ℕ := [16808, 16810, 16813, 16817, 16819, 16822, 16838, 16850, 16855, 16859, 16868, 16873, 16874, 16877, 16882, 16883, 16885, 16894, 16897, 16903, 16904, 16912, 16913, 16924, 16927, 16930, 16934, 16943, 16945, 16954, 16960, 16964, 16967, 16969, 16979, 16982, 16997, 17008, 17014, 17015, 17018, 17027, 17029, 17060, 17062, 17063, 17069, 17072, 17077, 17078, 17084, 17090, 17104, 17105, 17107, 17114, 17125, 17128, 17129, 17132, 17135, 17140, 17147, 17149, 17150, 17155, 17158, 17162, 17167, 17174, 17179, 17182, 17183, 17189, 17200, 17209, 17213, 17218, 17227, 17233, 17234, 17240, 17242, 17248, 17249, 17254, 17255, 17258, 17267, 17270, 17273, 17290, 17293, 17294, 17300, 17302, 17305, 17314, 17323, 17324, 17332, 17335, 17338, 17342, 17345, 17350, 17359, 17363, 17368, 17372, 17377, 17378, 17380, 17389, 17402, 17408, 17419, 17420, 17422, 17423, 17434, 17437, 17440, 17447, 17455, 17458, 17468, 17473, 17479, 17480, 17489, 17510, 17512, 17524, 17525, 17528, 17533, 17539, 17540, 17543, 17548, 17552, 17554, 17557, 17563, 17569, 17573, 17575, 17578, 17584]
private def witnessIndices3750 : List ℕ := [17599, 17609, 17612, 17624, 17627, 17632, 17638, 17639, 17644, 17654, 17657, 17660, 17662, 17668, 17675, 17680, 17689, 17695, 17699, 17702, 17708, 17710, 17717, 17722, 17723, 17729, 17744, 17752, 17753, 17759, 17762, 17764, 17765, 17767, 17770, 17783, 17785, 17794, 17795, 17797, 17800, 17807, 17834, 17837, 17863, 17864, 17872, 17875, 17878, 17884, 17897, 17899, 17900, 17903, 17914, 17917, 17918, 17924, 17930, 17933, 17938, 17947, 17948, 17954, 17960, 17965, 17974, 17980, 17983, 17987, 17990, 17995, 17998, 18002, 18004, 18005, 18007, 18017, 18029, 18032, 18035, 18040, 18047, 18052, 18053, 18064, 18067, 18074, 18079, 18092, 18094, 18103, 18107, 18113, 18119, 18124, 18130, 18133, 18137, 18145, 18148, 18152, 18155, 18158, 18169, 18170, 18175, 18185, 18190, 18193, 18215, 18224, 18227, 18232, 18233, 18235, 18238, 18245, 18247, 18260, 18262, 18263, 18269, 18274, 18278, 18280, 18284, 18290, 18292, 18298, 18302, 18313, 18317, 18320, 18325, 18334, 18337, 18340, 18344, 18347, 18353, 18355, 18359, 18368, 18373, 18379, 18382, 18388, 18389, 18392]
private def witnessIndices3900 : List ℕ := [18394, 18395, 18403, 18409, 18415, 18422, 18427, 18434, 18437, 18442, 18448, 18449, 18455, 18458, 18460, 18463, 18464, 18470, 18472, 18485, 18488, 18497, 18500, 18505, 18508, 18509, 18518, 18523, 18527, 18529, 18542, 18547, 18557, 18560, 18568, 18578, 18584, 18589, 18593, 18598, 18599, 18607, 18610, 18620, 18625, 18635, 18637, 18652, 18653, 18655, 18659, 18667, 18668, 18677, 18679, 18680, 18683, 18688, 18697, 18703, 18710, 18719, 18722, 18730, 18740, 18743, 18745, 18749, 18752, 18754, 18757, 18763, 18767, 18772, 18773, 18779, 18782, 18784, 18785, 18788, 18793, 18794, 18802, 18808, 18815, 18820, 18823, 18827, 18830, 18844, 18845, 18848, 18857, 18872, 18889, 18890, 18898, 18904, 18905, 18914, 18922, 18925, 18929, 18934, 18938, 18943, 18947, 18952, 18974, 18977, 18980, 18982, 18992, 18994, 18995, 18997, 19004, 19018, 19022, 19025, 19033, 19040, 19055, 19058, 19073, 19075, 19082, 19087, 19090, 19093, 19097, 19099, 19108, 19114, 19117, 19118, 19129, 19135, 19139, 19142, 19148, 19150, 19157, 19159, 19162, 19163, 19165, 19174, 19184, 19187]
private def witnessIndices4050 : List ℕ := [19195, 19214, 19222, 19223, 19225, 19228, 19229, 19249, 19270, 19277, 19279, 19282, 19283, 19295, 19300, 19303, 19304, 19313, 19318, 19324, 19325, 19333, 19334, 19337, 19345, 19348, 19352, 19354, 19355, 19360, 19363, 19367, 19372, 19373, 19382, 19390, 19394, 19400, 19409, 19415, 19418, 19424, 19429, 19432, 19435, 19444, 19450, 19457, 19459, 19460, 19465, 19475, 19478, 19484, 19487, 19495, 19508, 19510, 19519, 19520, 19522, 19538, 19543, 19547, 19550, 19552, 19555, 19558, 19565, 19568, 19577, 19579, 19580, 19589, 19594, 19598, 19603, 19607, 19612, 19613, 19615, 19618, 19619, 19624, 19645, 19649, 19655, 19657, 19660, 19669, 19670, 19678, 19682, 19684, 19685, 19690, 19697, 19703, 19708, 19718, 19720, 19724, 19729, 19748, 19750, 19753, 19754, 19759, 19769, 19774, 19780, 19783, 19789, 19802, 19808, 19810, 19814, 19828, 19832, 19834, 19838, 19850, 19853, 19858, 19862, 19865, 19873, 19879, 19883, 19888, 19894, 19898, 19909, 19912, 19913, 19918, 19919, 19922, 19927, 19930, 19933, 19937, 19940, 19942, 19949, 19963, 19967, 19975, 19984, 19988]
private def witnessIndices4200 : List ℕ := [19990, 19993, 20003, 20005, 20014, 20017, 20018, 20030, 20042, 20045, 20048, 20054, 20060, 20062, 20063, 20074, 20075, 20080, 20083, 20087, 20093, 20095, 20105, 20114, 20117, 20119, 20125, 20137, 20140, 20143, 20170, 20174, 20177, 20179, 20192, 20210, 20212, 20213, 20215, 20228, 20234, 20240, 20242, 20245, 20248, 20252, 20258, 20263, 20264, 20270, 20278, 20287, 20290, 20294, 20297, 20303, 20312, 20317, 20318, 20345, 20347, 20348, 20353, 20368, 20374, 20378, 20380, 20384, 20392, 20399, 20405, 20408, 20410, 20413, 20419, 20422, 20423, 20425, 20432, 20438, 20440, 20447, 20450, 20462, 20465, 20468, 20473, 20479, 20485, 20495, 20504, 20507, 20510, 20518, 20522, 20524, 20527, 20537, 20539, 20555, 20557, 20564, 20569, 20570, 20573, 20579, 20587, 20588, 20590, 20593, 20599, 20600, 20605, 20609, 20612, 20614, 20615, 20620, 20627, 20630, 20633, 20639, 20648, 20665, 20669, 20674, 20677, 20689, 20692, 20693, 20698, 20704, 20705, 20720, 20725, 20732, 20738, 20744, 20752, 20755, 20758, 20759, 20768, 20770, 20773, 20788, 20795, 20797, 20800, 20803]
private def witnessIndices4350 : List ℕ := [20804, 20807, 20809, 20812, 20819, 20822, 20824, 20828, 20833, 20839, 20842, 20858, 20863, 20867, 20878, 20879, 20884, 20887, 20899, 20903, 20905, 20920, 20923, 20924, 20930, 20938, 20942, 20945, 20947, 20950, 20954, 20962, 20969, 20972, 20975, 20977, 20978, 20983, 20989, 20990, 20998, 21005, 21007, 21008, 21010, 21020, 21029, 21034, 21035, 21040, 21043, 21049, 21064, 21068, 21077, 21083, 21088, 21089, 21092, 21095, 21097, 21103, 21109, 21110, 21112, 21118, 21127, 21139, 21140, 21145, 21148, 21152, 21160, 21164, 21167, 21173, 21178, 21185, 21188, 21194, 21197, 21200, 21202, 21203, 21215, 21217, 21220, 21224, 21227, 21229, 21230, 21232, 21235, 21242, 21244, 21248, 21253, 21265, 21277, 21283, 21284, 21287, 21293, 21304, 21319, 21320, 21323, 21332, 21337, 21340, 21343, 21347, 21349, 21350, 21353, 21358, 21362, 21367, 21370, 21374, 21382, 21385, 21392, 21395, 21397, 21409, 21413, 21418, 21419, 21425, 21428, 21430, 21448, 21449, 21460, 21463, 21467, 21470, 21475, 21479, 21482, 21488, 21493, 21500, 21505, 21508, 21517, 21523, 21524, 21530]
private def witnessIndices4500 : List ℕ := [21532, 21545, 21550, 21557, 21565, 21574, 21578, 21587, 21593, 21599, 21602, 21610, 21617, 21629, 21634, 21640, 21644, 21655, 21658, 21659, 21664, 21694, 21697, 21698, 21700, 21704, 21712, 21719, 21724, 21727, 21739, 21742, 21748, 21757, 21769, 21770, 21785, 21787, 21788, 21794, 21797, 21802, 21803, 21805, 21812, 21815, 21823, 21824, 21829, 21833, 21844, 21854, 21857, 21859, 21875, 21878, 21887, 21889, 21890, 21892, 21893, 21895, 21899, 21925, 21932, 21943, 21944, 21955, 21965, 21970, 21974, 21979, 21980, 21983, 21985, 21992, 21994, 21997, 22007, 22009, 22012, 22013, 22019, 22025, 22028, 22034, 22042, 22043, 22049, 22054, 22058, 22060, 22063, 22064, 22078, 22084, 22088, 22093, 22099, 22100, 22102, 22109, 22123, 22127, 22130, 22132, 22133, 22135, 22138, 22139, 22145, 22174, 22177, 22184, 22189, 22190, 22193, 22207, 22223, 22225, 22240, 22244, 22247, 22249, 22252, 22258, 22264, 22265, 22267, 22270, 22273, 22280, 22288, 22292, 22307, 22309, 22310, 22315, 22319, 22322, 22324, 22327, 22340, 22342, 22348, 22349, 22354, 22363, 22369, 22375]
private def witnessIndices4650 : List ℕ := [22384, 22385, 22387, 22393, 22397, 22403, 22408, 22418, 22420, 22424, 22432, 22438, 22442, 22445, 22453, 22457, 22462, 22468, 22475, 22478, 22480, 22484, 22490, 22492, 22502, 22505, 22525, 22529, 22537, 22540, 22558, 22559, 22562, 22564, 22567, 22568, 22579, 22588, 22589, 22594, 22597, 22615, 22622, 22628, 22630, 22639, 22643, 22645, 22652, 22657, 22658, 22663, 22667, 22669, 22670, 22679, 22687, 22693, 22700, 22705, 22712, 22715, 22718, 22739, 22744, 22747, 22750, 22760, 22765, 22769, 22775, 22777, 22783, 22792, 22793, 22798, 22805, 22814, 22819, 22828, 22832, 22835, 22837, 22844, 22847, 22852, 22867, 22874, 22877, 22880, 22882, 22888, 22907, 22909, 22910, 22912, 22915, 22919, 22925, 22930, 22933, 22942, 22945, 22970, 22973, 22975, 22978, 22984, 22988, 22993, 23009, 23012, 23023, 23024, 23029, 23035, 23044, 23045, 23048, 23050, 23065, 23069, 23072, 23075, 23084, 23089, 23090, 23092, 23098, 23108, 23113, 23117, 23129, 23134, 23135, 23138, 23149, 23152, 23153, 23162, 23167, 23173, 23174, 23189, 23198, 23204, 23218, 23219, 23222, 23224]
private def witnessIndices4800 : List ℕ := [23227, 23234, 23237, 23243, 23248, 23252, 23254, 23260, 23273, 23278, 23282, 23285, 23293, 23294, 23299, 23308, 23315, 23318, 23320, 23323, 23330, 23338, 23339, 23342, 23344, 23350, 23360, 23362, 23372, 23374, 23377, 23383, 23384, 23402, 23404, 23407, 23408, 23413, 23414, 23425, 23429, 23432, 23437, 23443, 23449, 23458, 23465, 23477, 23495, 23497, 23507, 23519, 23524, 23527, 23528, 23542, 23545, 23554, 23558, 23560, 23563, 23567, 23570, 23572, 23573, 23579, 23593, 23602, 23609, 23617, 23624, 23633, 23638, 23642, 23645, 23647, 23650, 23653, 23657, 23668, 23674, 23675, 23680, 23689, 23692, 23693, 23702, 23707, 23708, 23714, 23719, 23728, 23744, 23747, 23749, 23752, 23755, 23759, 23762, 23765, 23770, 23780, 23783, 23789, 23794, 23798, 23803, 23810, 23813, 23818, 23825, 23827, 23828, 23839, 23848, 23849, 23854, 23855, 23857, 23867, 23869, 23870, 23887, 23888, 23894, 23897, 23902, 23903, 23908, 23917, 23920, 23927, 23933, 23939, 23950, 23954, 23957, 23965, 23968, 23972, 23974, 23980, 23983, 23987, 23989, 24007, 24010, 24013, 24023, 24035]
private def witnessIndices4950 : List ℕ := [24038, 24044, 24053, 24058, 24059, 24064, 24077, 24080, 24088, 24092, 24095, 24097, 24109, 24118, 24122, 24128, 24134, 24139, 24148, 24154, 24155, 24167, 24169, 24175, 24184, 24190, 24197, 24202, 24203, 24205, 24217, 24223, 24230, 24235, 24238, 24239, 24242, 24244, 24247, 24260, 24262, 24265, 24268, 24269, 24280, 24284, 24293, 24295, 24304, 24308, 24310, 24322, 24323, 24329, 24335, 24337, 24338, 24364, 24365, 24374, 24377, 24379, 24382, 24388, 24389, 24392, 24398, 24403, 24407, 24409, 24410, 24422, 24427, 24428, 24433, 24434, 24440, 24443, 24452, 24472, 24475, 24485, 24493, 24494, 24500, 24503, 24508, 24514, 24515, 24517, 24520, 24527, 24533, 24539, 24550, 24553, 24557, 24559, 24560, 24568, 24577, 24583, 24584, 24587, 24595, 24598, 24599, 24602, 24604, 24610, 24625, 24629, 24637, 24638, 24647, 24652, 24664, 24665, 24668, 24680, 24682, 24683, 24694, 24695, 24703, 24704, 24707, 24713, 24715, 24724, 24728, 24730, 24737, 24739, 24748, 24760, 24763, 24764, 24767, 24772, 24773, 24778, 24797, 24800, 24805, 24812, 24815, 24818, 24830, 24832]
private def witnessIndices5100 : List ℕ := [24833, 24839, 24847, 24854, 24862, 24868, 24869, 24872, 24877, 24890, 24892, 24893, 24899, 24902, 24904, 24910, 24914, 24920, 24925, 24934, 24937, 24944, 24958, 24959, 24962, 24967, 24968, 24970, 24977, 24994, 24995, 24998, 25009, 25010, 25015, 25022, 25024, 25025, 25033, 25037, 25042, 25045, 25049, 25054, 25058, 25060, 25063, 25064, 25072, 25075, 25078, 25087, 25102, 25109, 25112, 25114, 25129, 25130, 25135, 25142, 25144, 25154, 25159, 25163, 25165, 25169, 25178, 25180, 25187, 25190, 25192, 25204, 25207, 25210, 25219, 25228, 25229, 25247, 25250, 25255, 25262, 25268, 25270, 25273, 25274, 25289, 25292, 25294, 25295, 25298, 25312, 25322, 25324, 25334, 25340, 25352, 25360, 25369, 25375, 25382, 25385, 25387, 25393, 25409, 25415, 25418, 25423, 25427, 25432, 25435, 25444, 25445, 25453, 25460, 25463, 25474, 25477, 25483, 25484, 25493, 25495, 25499, 25514, 25520, 25522, 25528, 25529, 25534, 25553, 25564, 25565, 25567, 25574, 25577, 25583, 25595, 25597, 25598, 25600, 25607, 25613, 25618, 25619, 25627, 25630, 25640, 25642, 25652, 25663, 25669]
private def witnessIndices5250 : List ℕ := [25670, 25672, 25673, 25679, 25690, 25702, 25705, 25708, 25709, 25712, 25714, 25717, 25718, 25723, 25729, 25735, 25738, 25739, 25742, 25750, 25754, 25757, 25759, 25768, 25774, 25780, 25787, 25789, 25795, 25798, 25802, 25805, 25814, 25817, 25822, 25828, 25835, 25838, 25840, 25844, 25855, 25858, 25859, 25873, 25882, 25883, 25892, 25897, 25900, 25907, 25912, 25913, 25918, 25925, 25928, 25933, 25934, 25945, 25948, 25952, 25955, 25963, 25969, 25973, 25984, 25985, 25987, 25994, 26003, 26009, 26012, 26024, 26027, 26032, 26033, 26039, 26050, 26059, 26062, 26072, 26075, 26080, 26087, 26089, 26090, 26093, 26099, 26110, 26117, 26123, 26125, 26128, 26132, 26143, 26144, 26149, 26155, 26159, 26179, 26180, 26183, 26188, 26192, 26194, 26215, 26225, 26227, 26243, 26249, 26254, 26257, 26263, 26269, 26270, 26275, 26279, 26282, 26284, 26288, 26290, 26303, 26312, 26314, 26318, 26332, 26335, 26344, 26347, 26353, 26354, 26359, 26362, 26365, 26372, 26377, 26383, 26390, 26402, 26405, 26407, 26417, 26428, 26429, 26438, 26440, 26443, 26449, 26450, 26458, 26467]
private def witnessIndices5400 : List ℕ := [26474, 26477, 26480, 26482, 26485, 26489, 26498, 26500, 26507, 26522, 26524, 26533, 26537, 26542, 26543, 26545, 26549, 26555, 26557, 26563, 26572, 26573, 26579, 26584, 26585, 26593, 26597, 26599, 26614, 26615, 26618, 26632, 26633, 26638, 26639, 26648, 26653, 26660, 26662, 26675, 26678, 26687, 26689, 26699, 26702, 26704, 26708, 26717, 26719, 26725, 26738, 26750, 26752, 26762, 26773, 26774, 26783, 26794, 26795, 26797, 26803, 26804, 26807, 26810, 26813, 26815, 26818, 26825, 26827, 26839, 26845, 26848, 26857, 26858, 26864, 26878, 26885, 26887, 26890, 26894, 26905, 26908, 26914, 26923, 26927, 26929, 26939, 26942, 26944, 26947, 26948, 26957, 26960, 26962, 26968, 26974, 26978, 26992, 26995, 26999, 27004, 27005, 27017, 27023, 27028, 27040, 27044, 27049, 27059, 27065, 27068, 27074, 27080, 27082, 27089, 27095, 27107, 27124, 27133, 27137, 27142, 27145, 27154, 27158, 27160, 27164, 27172, 27179, 27182, 27184, 27187, 27199, 27200, 27203, 27205, 27208, 27209, 27217, 27220, 27223, 27233, 27245, 27247, 27248, 27250, 27257, 27259, 27268, 27269, 27272]
private def witnessIndices5550 : List ℕ := [27278, 27280, 27287, 27289, 27290, 27299, 27307, 27310, 27313, 27314, 27322, 27332, 27335, 27338, 27353, 27355, 27359, 27362, 27374, 27382, 27385, 27388, 27392, 27398, 27413, 27415, 27424, 27433, 27437, 27439, 27452, 27457, 27458, 27469, 27473, 27478, 27485, 27488, 27490, 27499, 27503, 27509, 27523, 27524, 27527, 27529, 27535, 27538, 27550, 27553, 27557, 27562, 27572, 27580, 27584, 27599, 27602, 27605, 27607, 27608, 27613, 27620, 27623, 27628, 27644, 27655, 27664, 27665, 27667, 27668, 27670, 27674, 27685, 27689, 27698, 27704, 27718, 27719, 27727, 27733, 27742, 27749, 27754, 27763, 27769, 27772, 27788, 27793, 27800, 27803, 27808, 27809, 27814, 27815, 27818, 27829, 27830, 27832, 27835, 27839, 27844, 27847, 27854, 27857, 27859, 27865, 27880, 27892, 27895, 27898, 27902, 27905, 27907, 27908, 27910, 27913, 27917, 27920, 27923, 27934, 27943, 27947, 27949, 27950, 27959, 27962, 27964, 27965, 27973, 27982, 27992, 27997, 28000, 28003, 28018, 28019, 28025, 28039, 28042, 28045, 28048, 28049, 28055, 28060, 28064, 28073, 28082, 28084, 28088, 28097]
private def witnessIndices5700 : List ℕ := [28102, 28103, 28117, 28118, 28123, 28130, 28132, 28133, 28148, 28154, 28165, 28178, 28183, 28187, 28190, 28195, 28199, 28207, 28214, 28217, 28220, 28225, 28232, 28235, 28237, 28238, 28243, 28249, 28250, 28253, 28258, 28262, 28264, 28265, 28270, 28283, 28294, 28297, 28298, 28304, 28313, 28315, 28328, 28330, 28334, 28339, 28342, 28349, 28354, 28355, 28364, 28367, 28372, 28382, 28385, 28388, 28390, 28402, 28403, 28405, 28409, 28412, 28420, 28427, 28435, 28444, 28445, 28447, 28453, 28454, 28459, 28460, 28463, 28469, 28474, 28477, 28480, 28490, 28493, 28495, 28498, 28517, 28519, 28522, 28528, 28535, 28537, 28543, 28547, 28552, 28558, 28564, 28568, 28570, 28573, 28580, 28585, 28588, 28594, 28595, 28600, 28609, 28610, 28619, 28624, 28628, 28633, 28634, 28640, 28642, 28649, 28663, 28664, 28672, 28673, 28682, 28685, 28690, 28693, 28697, 28705, 28712, 28727, 28732, 28742, 28745, 28750, 28762, 28763, 28777, 28778, 28784, 28792, 28795, 28799, 28817, 28819, 28823, 28825, 28832, 28838, 28843, 28847, 28853, 28855, 28858, 28862, 28864, 28867, 28874]
private def witnessIndices5850 : List ℕ := [28885, 28889, 28892, 28894, 28895, 28900, 28903, 28913, 28918, 28922, 28925, 28928, 28939, 28948, 28949, 28957, 28960, 28970, 28972, 28985, 28987, 28994, 29005, 29012, 29014, 29020, 29023, 29027, 29029, 29032, 29035, 29048, 29053, 29054, 29063, 29072, 29074, 29075, 29083, 29084, 29093, 29095, 29098, 29102, 29104, 29107, 29113, 29114, 29117, 29120, 29134, 29153, 29155, 29159, 29167, 29180, 29182, 29183, 29188, 29194, 29195, 29200, 29204, 29207, 29212, 29218, 29219, 29224, 29225, 29237, 29239, 29254, 29267, 29270, 29273, 29282, 29285, 29288, 29299, 29300, 29305, 29314, 29327, 29329, 29338, 29342, 29345, 29348, 29354, 29362, 29365, 29369, 29377, 29380, 29384, 29392, 29393, 29414, 29443, 29447, 29449, 29452, 29453, 29455, 29459, 29467, 29470, 29480, 29482, 29488, 29494, 29497, 29503, 29504, 29509, 29510, 29513, 29524, 29525, 29530, 29533, 29537, 29540, 29545, 29552, 29555, 29558, 29560, 29569, 29573, 29578, 29582, 29590, 29597, 29602, 29603, 29608, 29609, 29615, 29618, 29620, 29630, 29635, 29639, 29665, 29669, 29674, 29677, 29678, 29683]
private def witnessIndices6000 : List ℕ := [29687, 29692, 29695, 29698, 29702, 29707, 29708, 29719, 29720, 29722, 29725, 29732, 29734, 29735, 29747, 29753, 29755, 29768, 29777, 29779, 29782, 29789, 29804, 29807, 29809, 29812, 29813, 29824, 29828, 29830, 29833, 29834, 29845, 29848, 29852, 29860, 29863, 29870, 29872, 29875, 29884, 29888, 29894, 29897, 29903, 29915, 29930, 29938, 29942, 29959, 29963, 29974, 29977, 29984, 29989, 29998, 30005, 30007, 30013, 30017, 30019, 30037, 30040, 30043, 30044, 30049, 30050, 30052, 30062, 30065, 30068, 30073, 30079, 30082, 30083, 30103, 30107, 30110, 30124, 30127, 30128, 30134, 30143, 30145, 30157, 30164, 30167, 30170, 30175, 30185, 30190, 30197, 30205, 30212, 30220, 30223, 30227, 30245, 30247, 30253, 30259, 30262, 30268, 30293, 30299, 30302, 30304, 30307, 30310, 30314, 30317, 30322, 30323, 30328, 30329, 30338, 30343, 30350, 30358, 30362, 30365, 30367, 30377, 30379, 30380, 30385, 30388, 30395, 30404, 30409, 30428, 30433, 30442, 30443, 30448, 30449, 30455, 30457, 30458, 30460, 30467, 30470, 30475, 30479, 30499, 30502, 30512, 30514, 30520, 30524]
private def witnessIndices6150 : List ℕ := [30527, 30544, 30548, 30559, 30563, 30569, 30574, 30575, 30583, 30604, 30610, 30614, 30625, 30629, 30640, 30644, 30647, 30664, 30665, 30668, 30670, 30677, 30680, 30688, 30689, 30700, 30703, 30707, 30719, 30730, 30733, 30734, 30740, 30742, 30745, 30752, 30754, 30758, 30770, 30772, 30775, 30778, 30779, 30790, 30800, 30803, 30805, 30812, 30814, 30817, 30820, 30824, 30827, 30832, 30835, 30839, 30842, 30850, 30857, 30860, 30863, 30874, 30877, 30889, 30905, 30908, 30917, 30920, 30929, 30934, 30938, 30953, 30962, 30965, 30973, 30979, 30982, 30988, 30989, 30992, 30994, 31000, 31004, 31007, 31018, 31022, 31025, 31027, 31034, 31039, 31048, 31058, 31063, 31064, 31067, 31069, 31070, 31084, 31093, 31094, 31099, 31102, 31105, 31108, 31115, 31135, 31147, 31148, 31150, 31154, 31160, 31162, 31172, 31174, 31190, 31199, 31207, 31210, 31228, 31232, 31235, 31237, 31240, 31247, 31249, 31252, 31265, 31268, 31273, 31280, 31289, 31294, 31297, 31300, 31307, 31312, 31315, 31318, 31325, 31328, 31340, 31342, 31349, 31360, 31364, 31370, 31375, 31379, 31385, 31394]
private def witnessIndices6300 : List ℕ := [31399, 31408, 31412, 31424, 31429, 31433, 31435, 31447, 31450, 31459, 31462, 31463, 31468, 31483, 31484, 31489, 31490, 31492, 31493, 31513, 31514, 31528, 31532, 31535, 31538, 31547, 31550, 31555, 31562, 31564, 31573, 31588, 31597, 31598, 31604, 31619, 31622, 31637, 31639, 31648, 31654, 31655, 31657, 31664, 31667, 31672, 31675, 31679, 31682, 31687, 31693, 31694, 31697, 31703, 31708, 31709, 31718, 31720, 31730, 31732, 31735, 31742, 31745, 31748, 31759, 31762, 31765, 31769, 31778, 31787, 31792, 31793, 31798, 31799, 31802, 31804, 31807, 31813, 31822, 31823, 31828, 31832, 31834, 31843, 31844, 31847, 31850, 31853, 31858, 31862, 31867, 31870, 31879, 31885, 31889, 31895, 31898, 31900, 31903, 31910, 31918, 31919, 31925, 31927, 31930, 31949, 31952, 31955, 31963, 31973, 31987, 31997, 32002, 32005, 32008, 32015, 32017, 32030, 32032, 32039, 32044, 32053, 32060, 32074, 32075, 32077, 32084, 32092, 32093, 32107, 32110, 32114, 32117, 32134, 32138, 32140, 32149, 32150, 32158, 32162, 32165, 32185, 32189, 32198, 32200, 32215, 32218, 32224, 32225, 32240]
private def witnessIndices6450 : List ℕ := [32243, 32248, 32255, 32275, 32282, 32287, 32288, 32294, 32299, 32303, 32305, 32309, 32312, 32315, 32329, 32330, 32332, 32338, 32345, 32353, 32357, 32372, 32380, 32389, 32390, 32395, 32404, 32407, 32423, 32425, 32434, 32437, 32438, 32444, 32449, 32458, 32459, 32462, 32467, 32474, 32483, 32497, 32500, 32504, 32512, 32513, 32515, 32525, 32530, 32534, 32543, 32548, 32549, 32554, 32558, 32560, 32563, 32569, 32572, 32582, 32584, 32585, 32588, 32590, 32600, 32605, 32618, 32627, 32632, 32633, 32642, 32645, 32653, 32660, 32662, 32675, 32677, 32684, 32689, 32695, 32702, 32705, 32708, 32710, 32717, 32722, 32723, 32738, 32747, 32758, 32759, 32767, 32768, 32770, 32774, 32777, 32780, 32788, 32789, 32792, 32798, 32803, 32807, 32813, 32815, 32822, 32824, 32827, 32837, 32842, 32848, 32849, 32852, 32855, 32857, 32858, 32863, 32864, 32879, 32887, 32893, 32903, 32912, 32914, 32917, 32918, 32920, 32924, 32932, 32939, 32948, 32959, 32962, 32963, 32974, 32977, 32980, 32989, 32990, 32995, 33013, 33017, 33019, 33022, 33032, 33034, 33040, 33043, 33050, 33052]
private def witnessIndices6600 : List ℕ := [33053, 33067, 33079, 33083, 33085, 33088, 33094, 33109, 33118, 33134, 33145, 33149, 33167, 33170, 33172, 33178, 33179, 33185, 33187, 33190, 33200, 33205, 33214, 33223, 33227, 33230, 33232, 33244, 33248, 33253, 33260, 33263, 33265, 33269, 33275, 33283, 33284, 33292, 33295, 33299, 33307, 33313, 33320, 33325, 33340, 33347, 33349, 33355, 33359, 33365, 33368, 33373, 33374, 33380, 33394, 33397, 33403, 33409, 33419, 33424, 33425, 33430, 33437, 33440, 33443, 33458, 33460, 33464, 33470, 33472, 33473, 33478, 33485, 33487, 33500, 33509, 33515, 33520, 33523, 33527, 33529, 33535, 33538, 33550, 33559, 33563, 33568, 33569, 33575, 33577, 33583, 33589, 33592, 33593, 33604, 33605, 33607, 33608, 33614, 33622, 33629, 33634, 33635, 33643, 33652, 33668, 33670, 33673, 33683, 33694, 33698, 33703, 33704, 33709, 33712, 33713, 33715, 33722, 33725, 33737, 33739, 33743, 33745, 33748, 33754, 33760, 33764, 33767, 33772, 33778, 33782, 33787, 33788, 33793, 33799, 33802, 33808, 33814, 33824, 33838, 33848, 33853, 33860, 33865, 33869, 33874, 33877, 33878, 33880, 33887]
private def witnessIndices6750 : List ℕ := [33890, 33893, 33899, 33902, 33908, 33913, 33920, 33925, 33932, 33940, 33944, 33949, 33962, 33964, 33965, 33968, 33970, 33977, 33979, 33982, 33988, 33992, 33995, 34010, 34019, 34025, 34028, 34034, 34042, 34048, 34054, 34055, 34069, 34072, 34079, 34084, 34102, 34103, 34105, 34108, 34112, 34118, 34129, 34138, 34139, 34154, 34163, 34174, 34184, 34193, 34198, 34217, 34220, 34222, 34223, 34235, 34237, 34240, 34243, 34244, 34249, 34252, 34259, 34264, 34268, 34270, 34282, 34289, 34297, 34304, 34315, 34318, 34328, 34333, 34340, 34342, 34348, 34354, 34355, 34363, 34367, 34370, 34373, 34382, 34384, 34387, 34394, 34405, 34408, 34409, 34430, 34438, 34439, 34444, 34447, 34448, 34450, 34453, 34457, 34462, 34472, 34480, 34495, 34499, 34504, 34508, 34513, 34514, 34529, 34532, 34535, 34553, 34558, 34562, 34570, 34573, 34574, 34580, 34594, 34595, 34597, 34600, 34609, 34615, 34618, 34622, 34627, 34628, 34630, 34655, 34657, 34667, 34669, 34684, 34688, 34690, 34693, 34699, 34700, 34712, 34714, 34718, 34727, 34730, 34732, 34735, 34739, 34744, 34745, 34747]
private def witnessIndices6900 : List ℕ := [34748, 34768, 34777, 34795, 34810, 34825, 34829, 34837, 34844, 34847, 34853, 34867, 34868, 34879, 34880, 34882, 34888, 34903, 34909, 34912, 34913, 34915, 34922, 34927, 34928, 34937, 34948, 34954, 34963, 34964, 34969, 34978, 34994, 34997, 34999, 35000, 35003, 35008, 35018, 35024, 35029, 35032, 35038, 35048, 35054, 35057, 35059, 35060, 35068, 35069, 35077, 35080, 35087, 35089, 35090, 35098, 35099, 35102, 35110, 35113, 35117, 35119, 35123, 35134, 35143, 35147, 35153, 35155, 35159, 35162, 35174, 35185, 35188, 35189, 35195, 35210, 35213, 35218, 35224, 35227, 35228, 35239, 35242, 35243, 35249, 35252, 35263, 35267, 35273, 35284, 35285, 35290, 35293, 35302, 35308, 35309, 35312, 35318, 35327, 35330, 35332, 35342, 35353, 35357, 35363, 35375, 35383, 35390, 35395, 35410, 35419, 35420, 35423, 35425, 35432, 35437, 35438, 35444, 35449, 35455, 35458, 35459, 35467, 35473, 35474, 35477, 35483, 35488, 35489, 35494, 35497, 35498, 35504, 35510, 35518, 35528, 35533, 35539, 35543, 35558, 35563, 35570, 35572, 35575, 35579, 35582, 35584, 35594, 35603, 35615]
private def witnessIndices7050 : List ℕ := [35617, 35623, 35627, 35629, 35630, 35642, 35645, 35657, 35662, 35663, 35665, 35668, 35669, 35672, 35675, 35678, 35680, 35692, 35693, 35698, 35704, 35705, 35708, 35713, 35717, 35720, 35725, 35734, 35735, 35738, 35740, 35750, 35762, 35767, 35773, 35774, 35780, 35783, 35795, 35797, 35815, 35822, 35830, 35834, 35845, 35848, 35852, 35854, 35855, 35858, 35869, 35879, 35887, 35893, 35902, 35903, 35909, 35917, 35920, 35923, 35929, 35932, 35938, 35939, 35942, 35948, 35953, 35957, 35965, 35969, 35972, 35980, 35984, 35990, 35992, 35995, 35998, 36008, 36014, 36020, 36022, 36025, 36035, 36037, 36043, 36044, 36049, 36050, 36053, 36068, 36079, 36082, 36083, 36085, 36104, 36109, 36110, 36112, 36113, 36124, 36125, 36133, 36134, 36137, 36142, 36152, 36155, 36167, 36169, 36175, 36182, 36188, 36190, 36209, 36214, 36229, 36232, 36233, 36239, 36245, 36247, 36250, 36265, 36272, 36274, 36278, 36287, 36305, 36307, 36310, 36320, 36322, 36323, 36329, 36334, 36335, 36338, 36343, 36349, 36352, 36358, 36362, 36365, 36368, 36380, 36382, 36397, 36407, 36410, 36428]
private def witnessIndices7200 : List ℕ := [36433, 36434, 36440, 36443, 36445, 36449, 36452, 36454, 36460, 36464, 36467, 36473, 36475, 36478, 36485, 36487, 36497, 36503, 36505, 36508, 36517, 36518, 36520, 36529, 36530, 36538, 36544, 36559, 36562, 36565, 36569, 36589, 36593, 36617, 36620, 36628, 36637, 36644, 36650, 36653, 36662, 36664, 36674, 36679, 36680, 36683, 36688, 36692, 36707, 36709, 36715, 36725, 36728, 36734, 36737, 36740, 36757, 36760, 36763, 36772, 36775, 36779, 36784, 36790, 36793, 36797, 36802, 36803, 36805, 36817, 36820, 36824, 36835, 36838, 36839, 36845, 36848, 36853, 36859, 36862, 36874, 36877, 36884, 36890, 36908, 36910, 36922, 36923, 36928, 36932, 36937, 36940, 36947, 36952, 36968, 36970, 36974, 36979, 36985, 36998, 37007, 37009, 37012, 37022, 37024, 37034, 37037, 37045, 37048, 37049, 37064, 37070, 37073, 37078, 37079, 37082, 37087, 37093, 37097, 37099, 37100, 37103, 37108, 37114, 37127, 37138, 37142, 37145, 37147, 37154, 37157, 37160, 37175, 37177, 37180, 37187, 37189, 37190, 37204, 37205, 37208, 37219, 37223, 37225, 37234, 37243, 37252, 37253, 37259, 37262]
private def witnessIndices7350 : List ℕ := [37264, 37274, 37279, 37282, 37285, 37292, 37297, 37303, 37304, 37310, 37325, 37342, 37348, 37352, 37355, 37357, 37358, 37363, 37364, 37372, 37378, 37379, 37384, 37388, 37397, 37409, 37412, 37414, 37420, 37427, 37429, 37433, 37435, 37442, 37444, 37447, 37450, 37460, 37463, 37465, 37469, 37478, 37504, 37505, 37507, 37513, 37517, 37519, 37538, 37540, 37553, 37565, 37573, 37579, 37582, 37583, 37589, 37595, 37603, 37604, 37607, 37610, 37612, 37618, 37625, 37633, 37637, 37643, 37652, 37660, 37663, 37667, 37672, 37675, 37682, 37687, 37693, 37694, 37699, 37700, 37702, 37714, 37717, 37738, 37750, 37754, 37759, 37762, 37765, 37768, 37769, 37775, 37777, 37784, 37787, 37790, 37804, 37807, 37808, 37813, 37819, 37825, 37828, 37838, 37840, 37843, 37850, 37852, 37853, 37859, 37864, 37870, 37882, 37885, 37889, 37892, 37895, 37897, 37909, 37915, 37925, 37933, 37940, 37955, 37964, 37967, 37969, 37982, 37988, 37990, 37993, 37994, 37997, 37999, 38000, 38014, 38018, 38038, 38039, 38044, 38048, 38050, 38060, 38063, 38072, 38077, 38078, 38080, 38102, 38105]
private def witnessIndices7500 : List ℕ := [38114, 38120, 38123, 38125, 38128, 38129, 38140, 38143, 38150, 38165, 38170, 38182, 38183, 38188, 38192, 38200, 38209, 38210, 38219, 38230, 38234, 38239, 38242, 38245, 38252, 38254, 38258, 38267, 38269, 38270, 38279, 38288, 38297, 38300, 38302, 38314, 38323, 38324, 38332, 38335, 38338, 38347, 38357, 38365, 38375, 38377, 38384, 38387, 38389, 38399, 38408, 38413, 38414, 38417, 38422, 38434, 38435, 38440, 38452, 38455, 38458, 38470, 38473, 38479, 38480, 38494, 38500, 38507, 38510, 38513, 38519, 38522, 38533, 38539, 38545, 38549, 38567, 38569, 38575, 38582, 38584, 38594, 38599, 38605, 38617, 38618, 38620, 38623, 38629, 38630, 38632, 38633, 38638, 38644, 38657, 38660, 38668, 38672, 38674, 38678, 38683, 38687, 38690, 38707, 38708, 38714, 38722, 38734, 38737, 38738, 38743, 38744, 38753, 38755, 38759, 38762, 38770, 38773, 38774, 38777, 38780, 38783, 38785, 38792, 38794, 38804, 38807, 38809, 38819, 38822, 38828, 38839, 38842, 38843, 38848, 38854, 38855, 38858, 38860, 38864, 38870, 38872, 38879, 38885, 38890, 38897, 38899, 38905, 38918, 38923]
private def witnessIndices7650 : List ℕ := [38930, 38932, 38945, 38948, 38963, 38965, 38974, 38983, 38987, 38990, 38998, 39002, 39007, 39014, 39019, 39023, 39028, 39038, 39049, 39059, 39067, 39068, 39077, 39080, 39082, 39085, 39088, 39094, 39095, 39100, 39113, 39115, 39119, 39128, 39137, 39140, 39149, 39152, 39154, 39157, 39169, 39172, 39182, 39199, 39212, 39217, 39218, 39232, 39238, 39242, 39247, 39253, 39254, 39257, 39268, 39269, 39275, 39283, 39284, 39287, 39290, 39295, 39302, 39310, 39320, 39323, 39325, 39344, 39347, 39352, 39355, 39359, 39367, 39388, 39389, 39392, 39394, 39397, 39400, 39403, 39410, 39418, 39425, 39427, 39437, 39442, 39443, 39445, 39449, 39458, 39463, 39469, 39487, 39488, 39493, 39514, 39518, 39520, 39530, 39542, 39550, 39554, 39565, 39568, 39572, 39574, 39575, 39578, 39589, 39592, 39595, 39599, 39613, 39614, 39619, 39628, 39635, 39638, 39640, 39649, 39653, 39658, 39665, 39667, 39673, 39677, 39682, 39688, 39695, 39697, 39698, 39704, 39710, 39712, 39715, 39724, 39739, 39745, 39764, 39767, 39773, 39778, 39779, 39788, 39793, 39799, 39803, 39805, 39809, 39812]
private def witnessIndices7800 : List ℕ := [39814, 39815, 39827, 39833, 39842, 39844, 39845, 39847, 39848, 39877, 39883, 39887, 39899, 39904, 39905, 39907, 39910, 39913, 39919, 39920, 39922, 39929, 39932, 39935, 39943, 39949, 39950, 39952, 39968, 39970, 39982, 39985, 39988, 39992, 39997, 39998, 40009, 40018, 40024, 40034, 40037, 40052, 40054, 40069, 40072, 40073, 40075, 40082, 40085, 40087, 40094, 40102, 40103, 40109, 40114, 40115, 40118, 40124, 40130, 40135, 40138, 40142, 40153, 40157, 40163, 40169, 40172, 40180, 40183, 40192, 40202, 40213, 40222, 40223, 40234, 40235, 40243, 40244, 40255, 40262, 40267, 40277, 40282, 40298, 40300, 40304, 40309, 40312, 40313, 40324, 40327, 40333, 40334, 40337, 40339, 40340, 40342, 40349, 40355, 40367, 40372, 40373, 40379, 40387, 40388, 40390, 40393, 40400, 40403, 40408, 40414, 40415, 40423, 40430, 40447, 40453, 40454, 40457, 40460, 40463, 40465, 40475, 40480, 40493, 40499, 40505, 40507, 40508, 40510, 40514, 40519, 40520, 40522, 40523, 40534, 40537, 40540, 40547, 40549, 40558, 40564, 40577, 40580, 40585, 40589, 40597, 40598, 40600, 40610, 40615]
private def witnessIndices7950 : List ℕ := [40618, 40639, 40640, 40645, 40648, 40652, 40664, 40670, 40673, 40675, 40678, 40684, 40685, 40699, 40703, 40709, 40718, 40727, 40730, 40753, 40757, 40762, 40765, 40772, 40774, 40775, 40778, 40780, 40783, 40804, 40808, 40813, 40817, 40822, 40823, 40832, 40834, 40837, 40843, 40849, 40850, 40852, 40862, 40867, 40873, 40879, 40883, 40885, 40898, 40907, 40918, 40922, 40925, 40933, 40940, 40948, 40949, 40958, 40963, 40964, 40967, 40970, 40975, 40982, 40984, 40985, 41000, 41002, 41003, 41005, 41009, 41014, 41017, 41018, 41024, 41032, 41035, 41063, 41068, 41069, 41075, 41080, 41084, 41090, 41093, 41095, 41102, 41107, 41108, 41110, 41114, 41117, 41119, 41129, 41132, 41138, 41149, 41152, 41168, 41173, 41174, 41179, 41185, 41192, 41195, 41209, 41227, 41230, 41233, 41234, 41240, 41242, 41245, 41248, 41252, 41263, 41264, 41273, 41278, 41279, 41282, 41284, 41294, 41299, 41303, 41305, 41308, 41315, 41324, 41327, 41348, 41359, 41360, 41362, 41363, 41377, 41378, 41380, 41389, 41392, 41395, 41398, 41404, 41405, 41417, 41422, 41440, 41443, 41444, 41450]
private def witnessIndices8100 : List ℕ := [41455, 41468, 41480, 41489, 41497, 41500, 41503, 41510, 41522, 41528, 41530, 41534, 41537, 41543, 41545, 41549, 41557, 41567, 41587, 41600, 41602, 41608, 41609, 41612, 41614, 41615, 41620, 41627, 41632, 41633, 41635, 41648, 41654, 41668, 41669, 41677, 41690, 41693, 41698, 41699, 41702, 41707, 41710, 41714, 41717, 41720, 41723, 41728, 41734, 41737, 41747, 41767, 41777, 41779, 41780, 41788, 41794, 41797, 41803, 41807, 41809, 41818, 41819, 41825, 41830, 41843, 41849, 41857, 41858, 41867, 41879, 41885, 41887, 41894, 41905, 41915, 41920, 41927, 41933, 41935, 41944, 41950, 41954, 41959, 41965, 41968, 41983, 41990, 41992, 42004, 42007, 42022, 42025, 42028, 42029, 42032, 42043, 42059, 42062, 42064, 42067, 42070, 42080, 42088, 42089, 42094, 42098, 42104, 42109, 42110, 42113, 42118, 42122, 42130, 42148, 42152, 42155, 42157, 42158, 42172, 42173, 42187, 42193, 42194, 42199, 42202, 42209, 42214, 42217, 42220, 42223, 42227, 42230, 42232, 42239, 42248, 42250, 42253, 42259, 42260, 42265, 42274, 42278, 42293, 42313, 42314, 42323, 42325, 42328, 42335]
private def witnessIndices8250 : List ℕ := [42344, 42347, 42349, 42355, 42358, 42364, 42367, 42374, 42379, 42392, 42395, 42403, 42404, 42412, 42427, 42428, 42433, 42434, 42455, 42458, 42472, 42479, 42482, 42487, 42488, 42494, 42503, 42509, 42512, 42517, 42523, 42529, 42539, 42542, 42544, 42545, 42550, 42553, 42559, 42565, 42572, 42578, 42595, 42598, 42599, 42605, 42610, 42613, 42617, 42620, 42622, 42628, 42647, 42650, 42655, 42664, 42665, 42679, 42680, 42683, 42689, 42704, 42712, 42713, 42718, 42722, 42724, 42725, 42733, 42742, 42755, 42757, 42760, 42764, 42773, 42784, 42787, 42797, 42799, 42802, 42808, 42809, 42812, 42818, 42820, 42829, 42832, 42833, 42844, 42850, 42854, 42857, 42865, 42874, 42889, 42895, 42907, 42908, 42913, 42914, 42917, 42920, 42922, 42925, 42943, 42950, 42953, 42964, 42965, 42994, 42998, 43004, 43007, 43012, 43013, 43033, 43037, 43040, 43054, 43055, 43057, 43064, 43067, 43070, 43079, 43084, 43088, 43090, 43097, 43099, 43103, 43118, 43120, 43123, 43127, 43130, 43133, 43142, 43144, 43145, 43147, 43154, 43160, 43169, 43174, 43175, 43177, 43183, 43184, 43189]
private def witnessIndices8400 : List ℕ := [43193, 43198, 43205, 43210, 43219, 43225, 43229, 43232, 43237, 43244, 43249, 43253, 43264, 43265, 43268, 43279, 43285, 43288, 43292, 43298, 43312, 43313, 43337, 43343, 43345, 43354, 43358, 43363, 43370, 43375, 43382, 43384, 43390, 43405, 43417, 43420, 43424, 43427, 43429, 43433, 43460, 43462, 43463, 43468, 43474, 43478, 43483, 43489, 43495, 43504, 43505, 43517, 43519, 43523, 43534, 43540, 43550, 43552, 43558, 43559, 43565, 43573, 43574, 43588, 43589, 43592, 43604, 43609, 43610, 43624, 43625, 43627, 43637, 43639, 43645, 43648, 43655, 43657, 43660, 43667, 43678, 43690, 43700, 43702, 43709, 43712, 43715, 43720, 43735, 43739, 43744, 43753, 43754, 43757, 43760, 43768, 43769, 43772, 43775, 43777, 43778, 43790, 43792, 43793, 43805, 43810, 43813, 43814, 43819, 43820, 43823, 43834, 43838, 43840, 43844, 43847, 43849, 43858, 43859, 43868, 43870, 43874, 43882, 43895, 43897, 43900, 43904, 43915, 43925, 43933, 43937, 43939, 43942, 43954, 43957, 43964, 43970, 43978, 43979, 43985, 43987, 43994, 43999, 44000, 44002, 44008, 44017, 44033, 44038, 44045]
private def witnessIndices8550 : List ℕ := [44057, 44063, 44083, 44087, 44104, 44110, 44117, 44119, 44128, 44129, 44143, 44149, 44159, 44162, 44167, 44168, 44188, 44197, 44204, 44210, 44212, 44230, 44233, 44234, 44245, 44248, 44255, 44260, 44272, 44293, 44294, 44302, 44303, 44320, 44324, 44327, 44329, 44330, 44332, 44339, 44359, 44363, 44369, 44372, 44384, 44393, 44395, 44398, 44399, 44402, 44404, 44405, 44407, 44408, 44420, 44425, 44429, 44432, 44435, 44440, 44447, 44450, 44458, 44467, 44474, 44483, 44495, 44497, 44500, 44503, 44507, 44509, 44519, 44524, 44527, 44533, 44534, 44540, 44542, 44549, 44552, 44555, 44558, 44560, 44567, 44575, 44593, 44600, 44603, 44605, 44612, 44614, 44617, 44629, 44633, 44635, 44645, 44650, 44657, 44663, 44680, 44684, 44689, 44692, 44695, 44698, 44705, 44707, 44714, 44720, 44723, 44728, 44737, 44744, 44749, 44755, 44758, 44759, 44762, 44765, 44779, 44780, 44782, 44794, 44797, 44798, 44800, 44804, 44812, 44815, 44825, 44827, 44828, 44833, 44834, 44839, 44843, 44875, 44878, 44882, 44888, 44890, 44897, 44903, 44908, 44909, 44915, 44918, 44923, 44932]
private def witnessIndices8700 : List ℕ := [44944, 44947, 44948, 44953, 44957, 44960, 44968, 44978, 44980, 44987, 44990, 44993, 44999, 45002, 45004, 45007, 45008, 45010, 45014, 45025, 45028, 45032, 45034, 45035, 45043, 45052, 45059, 45062, 45073, 45080, 45085, 45092, 45094, 45097, 45098, 45100, 45107, 45112, 45118, 45122, 45130, 45134, 45139, 45143, 45155, 45175, 45178, 45184, 45185, 45188, 45197, 45199, 45200, 45202, 45217, 45218, 45233, 45235, 45239, 45248, 45254, 45260, 45262, 45263, 45265, 45272, 45290, 45298, 45307, 45308, 45314, 45319, 45322, 45328, 45337, 45338, 45347, 45350, 45353, 45364, 45373, 45392, 45395, 45400, 45409, 45410, 45415, 45419, 45422, 45430, 45442, 45449, 45452, 45454, 45457, 45464, 45472, 45484, 45487, 45493, 45497, 45503, 45508, 45515, 45538, 45539, 45547, 45548, 45559, 45562, 45563, 45568, 45569, 45574, 45575, 45578, 45580, 45590, 45595, 45598, 45613, 45617, 45620, 45623, 45625, 45640, 45644, 45647, 45650, 45653, 45664, 45682, 45683, 45685, 45689, 45692, 45695, 45697, 45704, 45710, 45715, 45725, 45727, 45728, 45730, 45745, 45748, 45755, 45763, 45769]
private def witnessIndices8850 : List ℕ := [45784, 45785, 45787, 45790, 45794, 45809, 45814, 45818, 45835, 45844, 45850, 45854, 45865, 45875, 45877, 45884, 45889, 45899, 45902, 45904, 45905, 45910, 45917, 45919, 45932, 45935, 45953, 45959, 45968, 45970, 45974, 45977, 45979, 45982, 45983, 45997, 46000, 46003, 46015, 46019, 46024, 46037, 46040, 46052, 46054, 46058, 46070, 46075, 46085, 46087, 46088, 46093, 46100, 46108, 46109, 46112, 46115, 46117, 46120, 46124, 46133, 46147, 46154, 46157, 46165, 46172, 46175, 46177, 46180, 46183, 46187, 46189, 46190, 46192, 46198, 46199, 46205, 46208, 46214, 46228, 46229, 46232, 46238, 46243, 46250, 46252, 46274, 46277, 46282, 46283, 46289, 46295, 46310, 46312, 46318, 46319, 46322, 46327, 46333, 46334, 46339, 46340, 46345, 46348, 46352, 46357, 46360, 46367, 46375, 46379, 46382, 46388, 46393, 46394, 46399, 46403, 46409, 46414, 46423, 46427, 46429, 46430, 46432, 46445, 46448, 46459, 46462, 46469, 46474, 46477, 46478, 46492, 46495, 46499, 46522, 46525, 46528, 46537, 46540, 46543, 46547, 46550, 46555, 46564, 46565, 46568, 46574, 46583, 46588, 46592]
private def witnessIndices9000 : List ℕ := [46598, 46613, 46618, 46619, 46624, 46625, 46627, 46630, 46639, 46640, 46642, 46652, 46658, 46660, 46663, 46667, 46684, 46687, 46690, 46702, 46708, 46712, 46730, 46738, 46739, 46742, 46744, 46745, 46747, 46750, 46760, 46763, 46775, 46777, 46778, 46780, 46789, 46799, 46802, 46813, 46817, 46840, 46849, 46850, 46858, 46868, 46879, 46880, 46892, 46903, 46904, 46912, 46924, 46934, 46942, 46943, 46945, 46949, 46954, 46955, 46960, 46967, 46969, 46973, 46982, 46984, 46988, 46990, 46997, 47002, 47003, 47015, 47023, 47027, 47030, 47038, 47048, 47053, 47054, 47057, 47059, 47074, 47075, 47083, 47099, 47102, 47108, 47113, 47125, 47129, 47135, 47144, 47152, 47153, 47159, 47162, 47164, 47170, 47173, 47174, 47188, 47197, 47198, 47209, 47212, 47215, 47218, 47219, 47222, 47230, 47237, 47240, 47255, 47263, 47264, 47269, 47270, 47272, 47278, 47279, 47285, 47290, 47297, 47300, 47305, 47309, 47323, 47324, 47342, 47345, 47353, 47360, 47362, 47372, 47384, 47387, 47389, 47393, 47395, 47404, 47408, 47410, 47417, 47419, 47422, 47423, 47435, 47443, 47450, 47452]
private def witnessIndices9150 : List ℕ := [47465, 47473, 47474, 47479, 47495, 47498, 47500, 47503, 47509, 47512, 47530, 47534, 47540, 47542, 47543, 47545, 47549, 47552, 47554, 47564, 47570, 47575, 47587, 47593, 47594, 47600, 47605, 47608, 47614, 47615, 47618, 47627, 47629, 47632, 47635, 47638, 47642, 47654, 47657, 47662, 47668, 47683, 47690, 47695, 47699, 47705, 47708, 47713, 47719, 47720, 47729, 47732, 47734, 47738, 47740, 47752, 47762, 47764, 47768, 47773, 47779, 47783, 47789, 47797, 47800, 47807, 47809, 47813, 47815, 47824, 47849, 47852, 47855, 47857, 47860, 47864, 47867, 47872, 47885, 47890, 47893, 47894, 47899, 47900, 47905, 47908, 47927, 47933, 47935, 47939, 47944, 47954, 47957, 47960, 47963, 47972, 47977, 47978, 47984, 47992, 47993, 47999, 48005, 48007, 48020, 48025, 48028, 48038, 48047, 48067, 48073, 48077, 48082, 48088, 48089, 48098, 48104, 48109, 48110, 48115, 48128, 48130, 48133, 48139, 48143, 48145, 48160, 48163, 48164, 48167, 48175, 48187, 48199, 48208, 48214, 48220, 48224, 48227, 48229, 48233, 48238, 48242, 48245, 48247, 48257, 48262, 48275, 48277, 48289, 48292]
private def witnessIndices9300 : List ℕ := [48293, 48299, 48320, 48329, 48332, 48334, 48347, 48350, 48364, 48367, 48368, 48373, 48377, 48380, 48383, 48388, 48392, 48397, 48398, 48409, 48410, 48412, 48422, 48424, 48427, 48445, 48452, 48454, 48464, 48475, 48478, 48485, 48488, 48493, 48497, 48499, 48500, 48502, 48509, 48518, 48535, 48539, 48550, 48557, 48562, 48574, 48577, 48578, 48583, 48584, 48587, 48592, 48605, 48614, 48619, 48628, 48640, 48649, 48650, 48662, 48682, 48683, 48685, 48688, 48689, 48692, 48697, 48710, 48713, 48719, 48725, 48728, 48730, 48748, 48749, 48754, 48760, 48772, 48773, 48775, 48779, 48784, 48787, 48788, 48790, 48802, 48803, 48805, 48823, 48824, 48835, 48842, 48854, 48863, 48884, 48887, 48892, 48893, 48905, 48913, 48919, 48920, 48922, 48923, 48928, 48929, 48934, 48938, 48940, 48958, 48962, 48964, 48970, 48979, 48982, 48985, 48992, 49003, 49004, 49007, 49019, 49022, 49027, 49039, 49049, 49060, 49063, 49070, 49088, 49102, 49105, 49109, 49112, 49124, 49127, 49133, 49147, 49148, 49157, 49159, 49160, 49162, 49172, 49183, 49187, 49192, 49193, 49202, 49204, 49208]
private def witnessIndices9450 : List ℕ := [49213, 49220, 49225, 49228, 49232, 49235, 49238, 49244, 49252, 49258, 49265, 49270, 49279, 49280, 49285, 49297, 49309, 49312, 49318, 49319, 49330, 49333, 49343, 49354, 49355, 49357, 49363, 49364, 49367, 49385, 49388, 49399, 49402, 49403, 49417, 49423, 49432, 49433, 49435, 49442, 49445, 49447, 49448, 49453, 49454, 49462, 49463, 49468, 49472, 49475, 49480, 49489, 49495, 49498, 49505, 49507, 49510, 49519, 49525, 49538, 49540, 49543, 49550, 49553, 49558, 49564, 49565, 49567, 49568, 49573, 49585, 49589, 49594, 49610, 49615, 49619, 49624, 49627, 49628, 49637, 49643, 49657, 49672, 49673, 49682, 49684, 49687, 49694, 49697, 49699, 49703, 49714, 49718, 49733, 49742, 49747, 49760, 49762, 49763, 49774, 49778, 49780, 49784, 49787, 49789, 49802, 49804, 49810, 49820, 49829, 49832, 49838, 49843, 49852, 49853, 49855, 49858, 49859, 49865, 49879, 49882, 49892, 49895, 49903, 49907, 49910, 49913, 49915, 49918, 49928, 49934, 49937, 49939, 49949, 49952, 49960, 49963, 49979, 49984, 49993, 49994]

private def witnessIndices : List ℕ :=
  witnessIndices0 ++
  witnessIndices150 ++
  witnessIndices300 ++
  witnessIndices450 ++
  witnessIndices600 ++
  witnessIndices750 ++
  witnessIndices900 ++
  witnessIndices1050 ++
  witnessIndices1200 ++
  witnessIndices1350 ++
  witnessIndices1500 ++
  witnessIndices1650 ++
  witnessIndices1800 ++
  witnessIndices1950 ++
  witnessIndices2100 ++
  witnessIndices2250 ++
  witnessIndices2400 ++
  witnessIndices2550 ++
  witnessIndices2700 ++
  witnessIndices2850 ++
  witnessIndices3000 ++
  witnessIndices3150 ++
  witnessIndices3300 ++
  witnessIndices3450 ++
  witnessIndices3600 ++
  witnessIndices3750 ++
  witnessIndices3900 ++
  witnessIndices4050 ++
  witnessIndices4200 ++
  witnessIndices4350 ++
  witnessIndices4500 ++
  witnessIndices4650 ++
  witnessIndices4800 ++
  witnessIndices4950 ++
  witnessIndices5100 ++
  witnessIndices5250 ++
  witnessIndices5400 ++
  witnessIndices5550 ++
  witnessIndices5700 ++
  witnessIndices5850 ++
  witnessIndices6000 ++
  witnessIndices6150 ++
  witnessIndices6300 ++
  witnessIndices6450 ++
  witnessIndices6600 ++
  witnessIndices6750 ++
  witnessIndices6900 ++
  witnessIndices7050 ++
  witnessIndices7200 ++
  witnessIndices7350 ++
  witnessIndices7500 ++
  witnessIndices7650 ++
  witnessIndices7800 ++
  witnessIndices7950 ++
  witnessIndices8100 ++
  witnessIndices8250 ++
  witnessIndices8400 ++
  witnessIndices8550 ++
  witnessIndices8700 ++
  witnessIndices8850 ++
  witnessIndices9000 ++
  witnessIndices9150 ++
  witnessIndices9300 ++
  witnessIndices9450


set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessIndices_mask :
    indexBits witnessIndices = sieveKernel 0 50000 trialLarge := by decide +kernel

private def orderedIndices : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: xs => (a < b) && orderedIndices (b :: xs)

private lemma orderedIndices_sound {xs : List ℕ} (h : orderedIndices xs = true) : xs.Pairwise (· < ·) := by
  induction xs using orderedIndices.induct with
  | case1 => simp
  | case2 x => simp
  | case3 a b xs ih =>
    simp only [orderedIndices, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.pairwise_cons]
    refine ⟨?_, ih h.2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp (ih h.2)).1 p hp)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessIndices_sorted : orderedIndices witnessIndices = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessIndices_bounds : witnessIndices.all (fun i => decide (i + 1 < 50000)) = true := by decide +kernel

private def witnessBasePrimes : List ℕ := 2 :: witnessIndices.map (fun i => 2 * (i + 1) + 1)

private lemma witnessBasePrimes_sorted : witnessBasePrimes.Pairwise (· < ·) := by
  unfold witnessBasePrimes
  rw [List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, (orderedIndices_sound witnessIndices_sorted).imp (fun {a b} h => by omega)⟩
  rintro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  omega

private lemma witnessBasePrimes_mem {p : ℕ} : p ∈ witnessBasePrimes ↔ p ≤ 100000 ∧ p.Prime := by
  have run_sieve (i : ℕ) (hi : i < 50000) :
      (indexBits witnessIndices).testBit i = true ↔ (2 * i + 1).Prime := by
    rw [witnessIndices_mask]
    simpa only [Nat.zero_add] using sieveKernel_spec 0 50000 trialLarge i trialLarge_sound (by
      intro d hp hn hsq
      apply trialLarge_cover d hp hn
      by_contra! hh
      have hm := Nat.mul_le_mul hh hh
      omega) hi (by decide)
  simp only [witnessBasePrimes, List.mem_cons, List.mem_map]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨by decide, Nat.prime_two⟩
    · have hb := of_decide_eq_true (List.all_eq_true.mp witnessIndices_bounds i hi)
      exact ⟨by omega, (run_sieve (i + 1) hb).1 (indexBits_get _ _ |>.2 ⟨i, hi, rfl⟩)⟩
  · rintro ⟨hb, hp⟩
    by_cases he : p = 2
    · exact Or.inl he
    · have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two he)
      let i := p / 2
      have hi : i < 50000 := by dsimp [i]; omega
      have heq : 2 * i + 1 = p := by dsimp [i]; omega
      have hbit := (run_sieve i hi).2 (heq ▸ hp)
      obtain ⟨j, hj, hj'⟩ := (indexBits_get _ _).1 hbit
      exact Or.inr ⟨j, hj, by rwa [← hj']⟩

private def boundedWitnessPrimes (b : ℕ) : List ℕ := witnessBasePrimes.takeWhile (fun p => decide (p ≤ b))

private lemma boundedWitnessPrimes_eq {b : ℕ} (hb : b ≤ 100000) :
    boundedWitnessPrimes b = certificatePrimes b := by
  have hsort := witnessBasePrimes_sorted.imp (fun {a b} h => h.le)
  unfold boundedWitnessPrimes
  rw [Erdos1095.Effective.takeWhile_eq_filter_sorted hsort]
  refine List.Pairwise.eq_of_mem_iff (witnessBasePrimes_sorted.filter _) (List.pairwise_lt_range.filter _) ?_
  intro p
  simp only [List.mem_filter, witnessBasePrimes_mem, decide_eq_true_eq, certificatePrimes_mem, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hb, h.2⟩, h.1⟩⟩

private def smallNatLog (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, b => if b < p then 0 else smallNatLog p fuel (b / p) + 1

private lemma smallNatLog_eq (p fuel b : ℕ) (hp : 2 ≤ p) (hb : b < p ^ fuel) :
    smallNatLog p fuel b = p.log b := by
  induction fuel generalizing b with
  | zero =>
    have hz : b = 0 := by simpa using hb
    simp [smallNatLog, hz]
  | succ n ih =>
    by_cases h : b < p
    · rw [smallNatLog, if_pos h, Nat.log_of_lt h]
    · rw [smallNatLog, if_neg h, ih _ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [← pow_succ])),
        Nat.log_div_base]
      have hpos := Nat.log_pos (show 1 < p by omega) (by omega : p ≤ b)
      omega

private def witnessLog (p b : ℕ) : ℕ := smallNatLog p 17 b

private lemma witnessLog_eq {p b : ℕ} (hp : 2 ≤ p) (hb : b ≤ 100000) : witnessLog p b = p.log b :=
  smallNatLog_eq p 17 b hp (lt_of_lt_of_le (show b < 2 ^ 17 by omega) (Nat.pow_le_pow_left hp _))

private def pairProducts : List ℕ → List ℕ
  | a :: b :: xs => a * b :: pairProducts xs
  | xs => xs

private lemma pairProducts_prod (xs : List ℕ) : (pairProducts xs).prod = xs.prod := by
  induction xs using pairProducts.induct with
  | case1 a b xs ih => simp [pairProducts, ih, Nat.mul_assoc]
  | case2 xs h =>
    cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> (first | rfl | exact (h _ _ _ rfl).elim)

private def kernelProd : ℕ → List ℕ → ℕ
  | 0, xs => xs.prod
  | n + 1, xs => kernelProd n (pairProducts xs)

private lemma kernelProd_eq (n : ℕ) (xs : List ℕ) : kernelProd n xs = xs.prod := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [kernelProd, ih, pairProducts_prod]

private def kernelLcm (b : ℕ) : ℕ :=
  kernelProd 15 ((boundedWitnessPrimes b).map (fun p => p ^ witnessLog p b))

private lemma kernelLcm_eq {b : ℕ} (hb : b ≤ 100000) : kernelLcm b = Nat.lcmUpto b := by
  rw [kernelLcm, kernelProd_eq, boundedWitnessPrimes_eq hb, ← certificateLcm_eq]
  unfold certificateLcm
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [witnessLog_eq ((Nat.mem_primesLE.mp (certificatePrimes_mem.mp hp)).2.two_le) hb]

private def kernelDigitLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | len + 1, a, b, n =>
    let aq := a / p
    let bq := b / p
    let d := if aq == bq then b % p else p - 1
    (d ≤ n % p) && kernelDigitLoop p len aq bq (n / p)

private lemma kernelDigitLoop_sound (p len a b n : ℕ) (h : kernelDigitLoop p len a b n = true) :
    ∀ j < len, digitCeiling p (a / p ^ j) (b / p ^ j) ≤ n / p ^ j % p := by
  induction len generalizing a b n with
  | zero => simp
  | succ len ih =>
    simp only [kernelDigitLoop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro j hj
    cases j with
    | zero => simpa [digitCeiling] using h.1
    | succ j =>
      simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using ih _ _ _ h.2 j (by omega)

private def kernelDigits (a b n : ℕ) (p : ℕ) : Bool :=
  let len := witnessLog p b + 1
  kernelDigitLoop p len (max a p) b (n % p ^ len)

private def kernelPrimeChunks (a b n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, p :: ps =>
    let batch := p :: ps.take 127
    let modulus := kernelProd 7 (batch.map (fun q => q ^ (witnessLog q b + 1)))
    batch.all (kernelDigits a b (n % modulus)) && kernelPrimeChunks a b n fuel (ps.drop 127)

private lemma kernelPrimeChunks_sound (a b n fuel : ℕ) (ps : List ℕ)
    (h : kernelPrimeChunks a b n fuel ps = true) :
    ∀ p ∈ ps, kernelDigits a b n p = true := by
  induction fuel generalizing ps with
  | zero => cases ps <;> simp [kernelPrimeChunks] at h ⊢
  | succ fuel ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      simp only [kernelPrimeChunks, Bool.and_eq_true, List.all_eq_true, kernelProd_eq] at h
      intro p hp
      have hm : p ∈ (q :: qs.take 127) ++ qs.drop 127 := by simpa using hp
      rcases List.mem_append.mp hm with hpart | hrest
      · have hdvd := dvd_product_of_mem _ _ (List.mem_map_of_mem (f := fun t : ℕ => t ^ (witnessLog t b + 1)) hpart)
        simpa only [kernelDigits, Nat.mod_mod_of_dvd _ hdvd] using h.1 p hpart
      · exact ih _ h.2 _ hrest

private structure KernelWitnessRow where
  lo : ℕ
  hi : ℕ
  increased : ℕ
  removed : ℕ
  multiplier : ℕ

private def witnessValue (r : KernelWitnessRow) : ℕ :=
  let factors := (boundedWitnessPrimes r.hi).map fun p =>
    p ^ (witnessLog p r.hi + (if p ≤ r.increased then 1 else 0) - (if r.removed ≤ p then 1 else 0))
  r.multiplier * kernelProd 15 factors - 1

private def checkKernelWitness (r : KernelWitnessRow) : Bool :=
  let n := witnessValue r
  (r.lo ≤ r.hi ∧ r.hi ≤ 100000) && (r.hi + 1 < n) && (n < kernelLcm r.lo) &&
    kernelPrimeChunks r.lo r.hi n r.hi (boundedWitnessPrimes r.hi)

private lemma checkKernelWitness_sound {r : KernelWitnessRow} {k : ℕ}
    (h : checkKernelWitness r = true) (ha : r.lo ≤ k) (hb : k ≤ r.hi) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  simp only [checkKernelWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab, hcap⟩, hnlo⟩, hnhi⟩, hd⟩ := h
  rw [kernelLcm_eq (hab.trans hcap)] at hnhi
  refine ⟨witnessValue r, witness_interval ha hb hnlo hnhi ?_⟩
  intro p hp j hj
  have hp' : p ∈ boundedWitnessPrimes r.hi := by rw [boundedWitnessPrimes_eq hcap]; exact certificatePrimes_mem.mpr hp
  have hlog := witnessLog_eq (Nat.mem_primesLE.mp hp).2.two_le hcap
  have he := kernelPrimeChunks_sound _ _ _ _ _ hd p hp'
  unfold kernelDigits at he
  rw [hlog] at he
  simpa only [primeDigits_digit _ _ _ _ hj] using kernelDigitLoop_sound _ _ _ _ _ he j (by omega)

private def checkKernelRows (finish : ℕ) : ℕ → List KernelWitnessRow → Bool
  | start, [] => decide (finish ≤ start)
  | start, r :: rs => (r.lo == start) && checkKernelWitness r && checkKernelRows finish (r.hi + 1) rs

private lemma checkKernelRows_sound {finish start k : ℕ} {rows : List KernelWitnessRow}
    (h : checkKernelRows finish start rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkKernelRows] at h; omega
  | cons r rs ih =>
    simp only [checkKernelRows, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hk : k ≤ r.hi
    · exact checkKernelWitness_sound h.1.2 (h.1.1 ▸ hstart) hk
    · exact ih h.2 (by omega)


private structure WitnessPacket where
  lo : ℕ
  hi : ℕ
  encoded : ℕ
  product : ℕ
  inverse : ℕ

private def decodePrimePacket : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, word =>
    if word = 0 then [] else (word &&& 131071) :: decodePrimePacket fuel (word >>> 17)

private def packetPrimes (packet : WitnessPacket) : List ℕ := decodePrimePacket 128 packet.encoded

private def packetPrefix (b : ℕ) (packet : WitnessPacket) : ℕ :=
  if b < packet.lo then 1
  else if packet.hi ≤ b then packet.product
  else ((packetPrimes packet).filter (fun p => decide (p ≤ b))).prod

private def packedPrimorial (packets : List WitnessPacket) (b : ℕ) : ℕ :=
  kernelProd 7 (packets.map (packetPrefix b))

private def smallPrimePowers (small : List ℕ) (b : ℕ) : ℕ :=
  kernelProd 7 (small.map (fun p => p ^ (witnessLog p b - 1)))

private def packedLcm (packets : List WitnessPacket) (small : List ℕ) (b : ℕ) : ℕ :=
  packedPrimorial packets b * smallPrimePowers small b

private def packedWitnessValue (packets : List WitnessPacket) (small : List ℕ) (r : KernelWitnessRow) : ℕ :=
  r.multiplier * packedPrimorial packets (min r.hi (r.removed - 1)) *
    packedPrimorial packets (min r.hi r.increased) * smallPrimePowers small r.hi - 1

private def packedDigitLoop (a b n reduced : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, word =>
    if word = 0 then true else
      let p := word &&& 131071
      if b < p then packedDigitLoop a b n reduced fuel (word >>> 17) else
        let nd := if p ≤ 316 then kernelDigits a b n p
          else kernelDigitLoop p 2 (max a p) b (reduced % (p * p))
        nd && packedDigitLoop a b n reduced fuel (word >>> 17)

private def checkWitnessPacket (a b n : ℕ) (packet : WitnessPacket) : Bool :=
  if b < packet.lo then true
  else packedDigitLoop a b n (n % (packet.product * packet.product)) 128 packet.encoded

private def checkPackedWitness (packets : List WitnessPacket) (small : List ℕ) (r : KernelWitnessRow) : Bool :=
  let n := packedWitnessValue packets small r
  (r.lo ≤ r.hi ∧ r.hi ≤ 100000) && (r.hi + 1 < n) && (n < packedLcm packets small r.lo) &&
    packets.all (checkWitnessPacket r.lo r.hi n)

private def explicitWitnessPackets : List WitnessPacket := [
  ⟨2, 719, 0x16780b14057a02b3015580a9405420295014980a34050e02830140809dc04d6026901328097c04b2025701288092c0482023b011c808cc045a0223010e8082c041201fd00fb807cc03d601e700ef8074c039e01cd00e480704037601b700d8806bc034a01a300cc80644031a018500bf805ec02ea016f00b38058402ba015b00a88052c027a0139009b804cc024a011b008c80454021e010d00838040401f600f10077803a401ca00e3006f8034c018e00c50060802fc016a00b300568029c0146009d004b80254011600890041801fc00e2006d00358019c00ca0061002c8014c009e004900238010c007a003b001a800bc0056002900128007c003a0017000980044001a000b00038001400060002, 0x3cb2bbe860c95193ac35c2f7bc3271e045dcc6ae6be995ba7a73e8e75fdafbeb255c1fa7fd220a1135b3d2733116044ec1bd8e935cfdca9fd60ae55815da4cdb25b55fb0c26bef47c9d17e0a0249925161ae33aa43035d901ef3041f962b0c84412d3d8034901a62663664a40366df567ab682b6348acfce775ec712, 0x49f389175815e2672278b4792e0353111abeeec8628bb8af54dc6227bb572bfa88be6fa255f776240186f31cab8b562c3f7e48899332f6ccf01a0d62940bb404b833bbb94271f797ff32150153de180928167d02bb78c4e9883ce958ae5b3ecade8342663a67a4c5ce2d209e12281477b50d50ad1c56af33b4db903⟩,
  ⟨727, 1619, 0x329819340c9206470320818f40c5e062b03118187c0c2e061103068181c0bf605f302f38176c0baa05d102e78172c0b9205bf02d9816b40b5605a702cf816640b2a059302c7816040aee056502ae8155c0aa2052f02948149c0a360517028a814440a1605090281813fc09fa04eb027081354099e04cd026381304097a04b102548128c093a049302458120408fe046902318117408aa044f0224811140886043f02168109c084a041b020c8103c0812040701fe80fec07ea03f101f280f7c07ae03d101e580f1c077203b301d680ea40742039701c780e2c06ee037301b880db406be035b01ac80d54068e033d019d80cdc066a032b019480c7406260305018080be405ea02ef017380b8c05ba02d7, 0xffff9dd5efdd3137d597b0ce4292c6a8215f3507806be5fbc20e76c95ef419f90ef32c180318de0805e012244382c656cf00a67698de002b5fe2cbc6d4551e3e0b1b58ac8d7aa3a227be74fb7a840be66adeec5c7623c3b99aeb7dc1f685cdeaee4942232d3ebe6fe7ce3c021e0d0b3dbe35a8f0c1dc08ce36f01eec2d3e3dfd8f83e1f6948f602275143c97499fe65bd6ba16ec13c506433bda8ee0af0d0a4980f0b, 0xeb154de3ad2fa9a6ec75c3025017353a35e4c93e78addc09ebcae10bd233f2eaa82a87cb93048cd1b5e7a064fb5b3669e07b12919cad5117ef3508b202a1afd9e2da96b9b4c8cbc7a37faf815729a5844bbfda92ae0f4350876ba55edadc228a3d1f45b84edfa4a4be5e29d2534df5adcfad585ebb6b9c80b98a8730df36a35cde88e361088186df7a0b92b757e65d69dbb43478614d30b1ad30c6bb3282e44fb98ea⟩,
  ⟨1621, 2657, 0x5308295c14920a3d051c828c414420a1f0509827f413ee09f504f7827ac13c609d904e3826b4135209a304cd8263c1312098504bb825c412d6095f04ac82554129e094d04a48250c126a092f0495824941246091d04838241411f208f50477823a411c208dd046d8232c118608bf045e822b4114a089f044d8220c10e20869042f8217410b20853042882104107e083304148209c10460821040a8203c100a07f703f681fac0fc207db03e981f3c0f9a07c903e181eec0f6a079f03ce81e340f16077903b981db40ec2075703aa81d440e9e074b03a281cdc0e4e071f038981c240dfa06fb037b81bc40dbe06d9036981b340d8a06bb035c81ab40d4606a1034e81a140d06067f033c819940cb60655, 0x32ff088735325464f9598999449813b70562b9936f1214e544768b72d95d075a51855af8abe923d145a57a1fa7ffc75b5613c2fcd654197998584b35a41961412536d35c87298965833b95db54b9a723ef8bc852e94064293555d06316b4e802ece2f0a0ba1153a9b8cf040ec17f72290276d400d92a12d527af75b09eb7bf47b963054fa9909deb2f81ceacdac455456c807baf52d2472e519c78b4737dcab6459e6421099d48787714012b4af2ac86d3, 0x9fea9c20f5a46ef352c03aaa0a73195fb3b499ba09c67001f97c5b5d05797efadef52b5cff8215ec1bb319179d4c9b97c8c29d44bee58ecb3b29388f89980ac28986f3b2021096ad7d8c62dd60bd8b8fe3c0f7cc7819da989f31ec8c118c57ef124cc23b1b19c1518e47820f2aeabeca3dcc66ace4f4b906441a96bc6fad967dc8cf8f2371df172d06f00f7f7db707be19bef80ddc2a28fd9d01f49c1260e8efab58ab65e26cec7b22a308f70240611d6⟩,
  ⟨2659, 3671, 0x72b8392c1c760e3507178389c1c420e1d070b838241bfe0dfd06f98379c1bca0ddb06ea8374c1b9a0dc906e3836f41b6e0dab06d1836341b160d8706c2836041af20d6906aa8353c1a7e0d3d0696834ac1a420d1f06898343c1a060d01067d833dc19e20ceb06728338c198e0cbb065c832d419660c9d064a8324419120c83063b831cc18da0c61062f8316c18820c3106178309418220c0b060382fec17ea0be905f082f74179e0bcb05e182ee4176e0b9b05cc82e4c171a0b8905bd82dbc16ca0b5d05ab82d44168e0b3f059682ca416460b1b058a82c4416060af3057882bb415ce0ae5056c82b3c15820abd055a82aac15520a9f054c82a5c15260a8b054282a0414fe0a7b053a829bc14ce0a63, 0x6c634fc4e770eea01dc7b33e873109a6c02e1dc247dee0848aedd94456987f700fbddcc65e6f370c62037d8643911c014fa232ee332a1578f0096dec4d21e0dafcdf1003d2cde82f4a0de9f73eb0194061dfb19c03ce237c3aaa9f3284fc61cc5ae87ea68601731a53a4617fd2cf62296cec96253cef0c10b1c0e30f1eaf8c9ec1072f5bb37173de16cf5cf339ea88618b8a80755e892d8c84eb776ab02b59bc2c61c5c1c3bd1dad792798b7149fbcb533f6abd46157c2569737, 0x3641d64faf8a2b531132d54be973351e45a34ae81fde264b96879b0c0cb043504852f0d24c3c74f7dbe12a962088ac545b1166a9099e83fecb34330b464197dff4d16d7ea747dbc8036df7e961d0365a358426f93c8dd1e964e00b181ed122df4785b928b6da2d3dfe46407f8205e90c0523aabded3b74e22a325ab1e270c503242429c91d41af462248fda504e69459fd7e114cfd398666e07b6d868d466a7a12235b24fa1f17d63765cdfc8a30ade5bf145deb73ba3120f69a⟩,
  ⟨3673, 4751, 0x947849f424f2127309388497c24a612470920848dc2462122b09148488c243e121d0906847ec23ea11ef08f38475c23a211c508e1846ac234e11a508d08466c231a118308c0845bc22d2116308af84564228e1145089c844b4224e111508858441421fa10f308788439c219210c1085d842c4215e10a50851842742126109108438421420f610790839841a420a2103f081e840e42056102508108407c201e100307fe83fec1fde0fe907ec83f4c1fa20fbb07da83ecc1f5a0fa707d183e841f2a0f7f07b583d9c1eb60f5907a983d3c1e9a0f4707a183cc41e520f25078b83c341e160f07077c83bbc1dda0edb076a83b441d860eb9075b83ac41d360e95074783a1c1cfa0e750738839ac1cba0e59, 0x142e037461c0773d9c8602d9502f4e33877ffa69ee2cbc2ce8dd74ab8ed6c9a897fd21bf81ede1b066e489a76d730e63a97266006d3e9cae0985885b75b0b31a81cf6c15b3bff9fa3e2f923994b18aa1608e3ebacc2a337c49407376e2747cc938f7d9d8f239f1ce08bc60ab6cc1572237297abf6c7035b5755849347ccd983400b2355744b9ca21b80c5a1f3a07767f52c940b4646a3e5d7080048685c5816053d6e69e9b530c5fd7de8237b4501c5cdb5d5bd9ac53ecac395619c15addf5b08d, 0x3c2b465231b39c6f2e1b0291eb8ef1a67f310625eaaf97cf4fc0e6b4977c79c62710ad425a153ce3af1107fced94042140006536c98712232524ba21050aabaec6d7462b280fe4a5b59a5ecad1158dd14fc74c55bc419b3bf9b5b8d45551d1fc3952e68f33db6286da63e9f414a6ff4d34324b7c098f33415737a8e8c2f427d854f29e7517ee8105f17adccb3faf11caef3b212129ddc7f7b06e4a62a60298a354361eb666382a01684cac43646284fb677003804d9806b405129a13789f683ce⟩,
  ⟨4759, 5849, 0xb6c85b4c2d9e16c30b5e85ad42d5e16a90b4f85a5c2d2616750b37859b42cd216550b27859142c7a16390b19858942c3616190b0a8584c2c1e16090b03857dc2bae15cd0ae2857042b7615b50acd8565c2b22158f0ac1855fc2afa156b0ab3855942abe15490aa1855042a7a15370a95854a42a4a151f0a8b854442a1615050a738538c29aa14cb0a5e852dc296214a10a4f85264291a14750a38851bc28d614590a2685114287614330a1785084283613ff09fc84fcc27da13eb09ef84f6427aa13c309dd84ebc273e139d09c984e442716138709c084dec26da136909b384d7426ae134f09a484d1426861337099684c9c2632130d098384bf425be12d1096684b04257e12b9095a84acc255e1297, 0xc566aa802e3b53b06bda8a9d010b4a1edfebdd68e4c490ea09100f75ea94b004784dab6aed3b62f93240ccde20e2506c5fd58842bd386ad65f9272f7446b61252ee920ca7a991a8d05046d691b6f39e3cf3f1aedd49b69356163b45f11e3d7e986f3fa4cf6bfd4f81fe2dfe4ad5cfe14b0e7c56bd2810793b54eed4120287cb1abd26186cb446808ea08a92210891e176ade8125a3b0e406f5b540f35e042f5c1376993dfb4d9125334842b1688aac0a81dbcc9ede5662bd67505a4b389812208a1640cf5759, 0x17651f5467fe72ccc83d77973c428d4e44182bfdc6f130c78dd8a804d5f79d91f599eb3afbbac7470effa85c7b86f5223d4cbcf990bae3834907c5520a7ee6b2fbb5633688509f94af4ee0f959e2e34a7aa8f02733eb3d78947eb36f2ae3a18a80ac934f5becc1f0ab0d180fa7e0edf685e8df021c3256f154400812d380614b1638a59a33c8ce53cf2750e22fa4ea5d62f875464fd327167af160695c875f2945ee6a0975b27f7e42b3f6c21b259fb273ab54e98f0b4cd9009b9daf7a68b29e074e71b5af2f⟩,
  ⟨5851, 6971, 0xd9d86cdc36621b2f0d9286c8c360a1aff0d7d86bcc35c61ad70d6a86b3c35921ab90d5886ab435561aa70d4986a24350e1a7d0d3d869ac34d21a510d26868fc346a1a2f0d168688c34421a170d0886814340619fd0cf68676c339e19c70cda866c4335619a90cd186664332e19930cc0865e432b619510ca486514326619310c8d8645431fa18f50c758639431be18d90c6b86344318e18c10c5c862cc315a18a70c4e8626c311e18850c3f861f430ee18710c3386154309a18490c21860ec306e18350c0e8604c300e17ff0bfa85fcc2fd217e10bea85f2c2f9217bf0bdc85ecc2f4a179f0bcd85e542f1a177b0bbb85d8c2eba17410b9985c9c2e46170f0b8485be42dee16ed0b7585b942dc216db, 0x65172000b0f7adc7f538db7c9d20812d384112d85a1f984f5eb4b6a3f15a03f912b82e3ee89b09e3d05a4df5d2bad41160e5972630e36b9ed83cb4098db25b8abaf9768329c66ea2b99d04f345cff6fd22f989107a20103976c0af25027e2b4bb4c169ebb33436a43e0331eaa33a01b62c415ae97a85cf835316543b05b52afc3d0fedab376eaa83d57472f5f95dc77c4cf07b0628ee435744c3dd5f50f9ecb53f6602575bf156e799b6bd5a42e7a3d4654efeb168b390145d5c4d2590d8b7f88eb90aacb68cd124440f5, 0x1fdd890271d85e4f4e3ddd342d2269a0a1602da52bd9d6aa690f303afffd243cab7282e953369f75993781dbf02b13eebe77badf35e59de59af6e1f8e6a60707aaef2f04c4cb6559c3c6bd5e16d273bf44497269b51498619349e50d3a1c24d36b521e59f051dff839be7917a85ed3d106cfbaf7dd9338b98a2bfab39c8239f9502c3cea0c5d91c1d37cfe82a3b8479512076e08cf96ebfe3da46b5b711c5d04e6b31d0726b4d12d2e1368b2f42a723b7e213618e78f62fa7f87816cb166e14f04c8da84d29e413c7cfab⟩,
  ⟨6977, 8161, 0xff087f4c3f761fb50fd787e943f3a1f990fcb87e443f0a1f7b0fba87d9c3ea21f4b0fa487ce43e361f0f0f8687c043dfa1ef70f7787b8c3dba1ecb0f6387b143d821ebb0f5687a843d2a1e8f0f44879c43cda1e4f0f26879243c7a1e2f0f15878943c2e1e130f058781c3c021df90efa877843bb61dd70ee2876dc3b661da70ed28767c3b321d950ec48761c3afa1d7b0eba875c43ad21d630eae8754c3a961d410e9f874e43a6a1d230e908746c3a121cf90e798738439921cb70e5a8729439461c990e468722c39021c730e2a8713c38961c450e1e870cc385a1c2b0e138706438261c090dfb86fbc37b21bd70de886f14377e1ba70dce86e4437061b7f0db986dac36ca1b590daa86d3c368e1b41, 0x22fa798da5055752c1dbeac2addd1923258311e703001eec73a1b8450af448b47b4fe90a8fda8647225207fc6c7f3e99e58572bd62e1beb7e2e1d151d95cd5591dca4252f08c85acbf24a6c5ccfc6cc76edd66f7dd9e3809a4c2c362bed19d799b529ef7bc809a1c5717c132f26e4576b9b68b678598602970669e1500601210bf642cd3d967ec97db795c2201ea9d4c589304d508b51865bde1d06edcf6c424079b649e65373f23d21699a692e2d7e7a95c7ee01c962c57bf7b9271c756f70427b065fdbcc2355e4b93cb263103f, 0x13469a7248c624b9503d7b3566667ff208863e5392127e3ad4d583a08bd18fcdff57b24f6e996bd83c5511f9fbb898874fe33f0e5cf9f599345ad5c9b6ad0cf95affd5d62c6ac738f965c99a0d39757b5a714e9eaf1ac2b7e77172ce435d6f6a9def833a3e347ba6c8187dfc49bf3f2f6d788ffae89e4a988073ab97d493bb0ce1ab7c10d878560cdf90772961d8e8201bb095c62af0f81af9eec2bea23a1ac6c5f630f0abd0920e0758e95e09ca7cd4f2fac4569409afa7de8cc98427ff10d8f65729efad1eee198727c434f6b3b⟩,
  ⟨8167, 9311, 0x122f8913448862441121e890a44832241712058901447f223f311f788f8c47ba23d511e488f14477e23b111d688e9c472a238f11c188dac46c6235911a988d44468a2335119988cbc46522327118588c24460622f7117688b9445c222db115e88adc4546229f114e88a44450e2285113f889d444e6226711318893c449622391118888ac444a2221110d8883c4412220310fd887d443e221e910f28877443ae21c710e0886d4436621af10d08865c432a218510be885cc42be215b10ac8853c42922141109a8844c421a20ff107d883bc41da20e7107188314418620b91058882ac41422089103e881dc40d2206510318817c40a2204d1023880cc405a2029101388074403620110fff87fcc3fd61fe7, 0xd3f15641a357f2a381c76515ffa3045c035448edc32d8936ada31cdf605b310031836c70e4c5360dac5884c092632e79efa3a9242c4ed6dd74c634a9448a36483e4c6f97d13b9f45035a75a4750486c5d0e6945bbb963ac53b165622f87d6e726c9fccda6338883fc997b9ee795ca9a34c718ed1940775705cfc798fc5567e5eb130c42b56b0b13a6dd50855c5ced1e4b81d97b993d236ea1c8ec0087c9bf3af5d6c096e12f8d0f0f6cb288e11852fa277f5008edb684f1b96c1c8acf50bb8a7d5072657915594e749d9674ef74f4b3ef39, 0x509cc8546816dd15b0cd16b6b5a0e14d8e3dafabde1ad097ca7e1042e2781ed061ce39e69db11211fd0bcb736dce8869f2c61aafa0cdbb7a0aac97b3260ae78f040e1fa054abd049df8242ea16feb18bd82892c86983518dc1d814288e0010dbf6aa8404163090ce0640060d479feff1650d9d1c97c782b2a04fe52fc1e13d7d4715868446bde4a54ea514bcb1aab6ff8709f3284010fde8d6bc9b389222ba914994510e2597a073fdd870223bcf3924c6c9bcf9cc0f61bde58156b526664a5024dbfaf3556830872916ae98a25d6aa5b6⟩,
  ⟨9319, 10459, 0x146d8a36451aa28c1145e8a2ec513e289714408a1d450ce2861142e8a16c50a22849141f8a0f450622821140f8a06c5026280d14038a00c4fde27e313e889f144f8227b913d989ebc4f4e279d13cd89e544efe277713b989db44ed6275f13aa89d4c4e9a2737139a89c644e2e26f5137789b744daa26cb136489b0c4d6626ad134f89a6c4d1e26831340899ec4cde26691332899644ca6264b131f898ec4c6a26291313898544c1e260b1302897e44bee25e112ec8973c4b9a25bd12d8896ac4b3e259d12cb8964c4b1a258112b98953c4a962543129e894c44a4e251912898941c4a0224fb127b893d449be24dd126c8935c499a24cb1262892ec496a24af12508926c490a247f123e891e448d62467, 0x55228b4aa4e7fa9aa60c1c70de306cddfd91f4025022c0ca63996b26c038a4a94d8084bbc51363e7e482122c9ad23ca1e14f661dd5e08746c679ebdf23ced0d82340e2af69fb4efdbcf7084b0c1b64c1e767fa0a6843a21438cfd4d0bdb5f7f19f93a518af891eb0e288f3c4d98fdf9d393619774ea4605b8e25ea87327c52e0847a0429ab038e4200f4a5f760e1f3e5715679ee20b600c6b4fcad826eb05c6820ac8a9165c1cef9ed2aea0260cd82d6e4f91ab90fe7d5fe0387bc56ee648618d5f6c25b6ed67380aec39457207153da8a170e26f, 0x2f9d7e83a959362092c03140c71ac99da5e29492f58e7194120aa844319e38a811438d50ab736031fa4604adb115f3d0f9f5bcdb4e8f89ad59d6dae47db5c69d303abd09f7c48e10d69ea44b444e77004643b9d76ead295c3eef09e64614f8bdfc6cf5ac22209b61eb179624c8142d08962d7db29665d40e500e7e95a9cf70edc5d6b44140c27dffe8046119d82e75137752e34bff7d09e3e57b63eb5785a0f82e18d2e8412b31f72c8dae7ddbdf7ac6f1918cfa696de3d9419df14fb5352dfdf29a83d888fa205efdff88a65acd36602eb833ee3⟩,
  ⟨10463, 11731, 0x16e98b71c5b8a2db516d98b6a45b422d9d16c48b5c45aca2d6116a68b5245a862d3b168f8b4745a0e2cff16778b3a459c62ce1166d8b33c59962cb716598b2b4593e2c9316438b20458ee2c69162c8b15c58822c39161a8b0bc58462c1716078b02457fa2bf915f98afac57ce2bcd15de8aea4574a2ba315cc8ae5c571a2b7b15b78adb456d22b5515a78ad2c567e2b3d15998acc4564e2b13157d8abc455d62ae3156e8ab34558a2abb155c8aa74552e2a8b15448aa0c54e62a6d15358a99454be2a5515278a8bc544a2a1d15098a80453e629ed14f48a78c53ae29d514e18a6fc535629a714d08a66c531e298714c18a5d452de296914b28a574528e293f14918a4845222290514818a3dc51da28df, 0xee9d1cd1036df49ee50fccc774f849c2939a4f592d6bdbfb53fe37b9a15ad23b03e014b5801f960156e276c5642c1dd404abe2030ac5787ba5153ecbf22b86777752ead7a9f6abe66e630e34d4b6270f9069c67de9028b8b46ceaa38bc77c7a24bffb396715632178c99b599a8054a43d4353380a7c2d9926a955d4f62b9930f5c5e93ae6ca2506358448286575f3d357b5700aabb966a7930081aa716542a7f9b0b5197fa0f2a4b8491af61ff061a750c66b9e1ab887e1a3c573c927c45d5b9c7e6de4af94401853c071ee8cad7cfd0d5b07858f39e11, 0x43903b2d4d130017d2e9af4e8b98ee7ade49bdbc7850c6a792183d784456d29788898eb54437422c4e638bafad60fc1d70dabecbffe0f5fcec1dba0d5a4c9de1ef26e650d21c51089d34bfcdad1123bde78bb5f1d8e008c43f961983d0d0e09321002138fc7fbc5930bb79a1642e1dfb1d346284d5cca075c09ffcb1abf87b07f02b141cc1d58038ea387c8711b85a80bca2d17a75391cccbcf7501bf0a21320715676ae6196938cc8050d2a26ef49c07b377445d627b696b85b783561481a6a9507a96610f266e2eee8a922d566250b2987cdde06a970⟩,
  ⟨11743, 12907, 0x19358c98c64ba3259191a8c8a4643a3217190a8c82463fe31f718f68c76c63aa31c718e18c6c46352319f18cc8c64462fe317318b68c59c62c2315d18a58c5146286313918968c49c6242311918848c40c61fa30fb18778c39461be30d718688c32c618e30bf185c8c2a46146309518488c21460fa307918388c19c60b63059182a8c0ec606e302918118c03460022ff917fa8bfb45fce2fdd17ed8bf445f9e2fc317d98beac5f4a2f8317c08bdf45eea2f6f17ab8bd445e9a2f4b17a28bd045e522f2717888bc2c5e122f0517758bb9c5da62ecd17618bb045d6e2eb117528ba8c5d3a2e9717498ba145cfe2e7917378b96c5cae2e3f171c8b8dc5c662e2d17128b87c5c322e0d17038b80c5c022ddf, 0x979e6993455f4c12343a1e39c3c853a110822a7f4c50f46f88c5ace69b2975d7f659c0c11c70fb50580f43aefd00af10c432137650f25e3480ad8b665a5ee2c5bac1ebce9cf0850dd329e723ed2a197ba9c1af14c63fd0f81a37ae0242bdf4a071e52bc969cbe5ed8ed588811e8a85cba6975995f8f01c47561c97787b573b0176b6503e886aa10192962cae78217733c01fd717f813636808a187ed9092d8c8a49cee354dbfb9fadffdd003a65d1cb86fc7f7a2edb5bfc8d96cdc3765cb890dd8c85d7d481ddd93c9bb413060ea42c53ed34f2031f1a88e0f9, 0x3d1bf88cf4f1f58b61eccd7ec07600f111735cf4c2e74f227d7d00305bcff150bb8f822df52eea10b87946b79effc880d207402259847c44648257df3c651b5ace1c0be8b4f522394011b5176eeb23053f72b24388ea546dae933f68a9468b1285e8ed6c594b898d66043d1433163390ec0c406210c3b67098cea374f01f2a2ab95f212385ae5f230b6b4f46e50b566ad7192e3febed0594452e65d2413442e29b688d0f0ff03f2a62a802d26c1d8edbf81b99cc03046da3b794bd3b236fd9c97cebc1e0329727e570349e7fbd02a0c28924c29058d3bf0768a⟩,
  ⟨12911, 14143, 0x1b9f8dc6c6e0e37031b808dbdc6dd236e31b688db346d7636b91b578dab46d1e368b1b368d9ac6cc236591b298d93c6c9a363b1b1b8d8d46c6236231b088d81c6c0a35ef1af38d7746baa35c31adf8d6f46b6e35a11acd8d6646b1e358d1ac08d5f46af635771ab88d5bc6aca35511aa08d4ec6a66352d1a8e8d45c6a1234ff1a788d38469a634c91a5d8d2bc694a349d1a4b8d244691634811a368d1a468c634571a2a8d114686e341b1a0c8d04c681e340119fe8cfc467d633d319e58cf04677233ad19d18ce846706337f19bc8cdcc66d6336719af8cd6c668e3341199a8ccbc6656332519838cbe465e632ed19748cb44659e32cb19648cadc656632ad19538ca7c6532328d193d8c9dc64ea326f, 0x12f41ce6e31c2a86e4c935d5387ff198f86f0084d29fee44bed3f2b2c56772e9b83f49ffd213f826a4d94a737cc4262f2eae2f42ef9f6d88ef07e4fb0289d20706ffd643e29de3032b9ba5cc525a5d82291f3631bea11eefee58f6781fa1bd5e976cee0da4c721b0b31b2e293ea9b9644a629baee11730931abe53a73a394b016c715d61373bf319b1fb97f096344625f25c83c802d849c141bdea0eb579983bb5c5cf954d9f5c9ac01543e5be04b1b1ca374a24d9e37a7565f736f97a340fe3a8c685da24a6643396c12e6923b6824798410a6ee367934b0610b567, 0xb28f1421f184416b86c8c6a786685f6147b9e361845db05cf067dbd9e17d396ca678745650fb548d1d2238a063dce235445b1320cf992e8183b7c64818e6eed403e74fc3cf12952fad1874a59c3b5538fc7cf7d801ec036c8b2ab606ff71d638b780ac5968783f6c29df27f5660fa01b2d721e5a14814270b4231d7373a80d317fbb2727caf4d429c25c51c1835df20d2077305b380996f595c5b13ef53a37368b69b0eec53d724212e27d48306698921dfa4c9f5ea3843b0bc4b917e4194dd2171377bf8489ccfb9aabcd0cb3d025f0166a6765e214ab9b4cf5ba0⟩,
  ⟨14149, 15331, 0x1df18ef8477ae3bd11de58ef0c77723bb71dd68ee9c774a3b9f1dcd8ee2477023b7b1db88ed7c76b23b531da28ece4765a3b231d908ec6c76223b031d7e8ebcc75d63ae51d708eb54759a3ab71d548ea94750e3a791d368e99c74c63a5b1d288e92c74623a2b1d138e87c742a3a131d018e7ec73de39eb1cf28e774739a39bf1cdd8e6cc735e39a71cd08e66c732a39911cc58e60c72fa39791cb58e56c729a39411c9e8e4bc725239251c918e474720238ff1c718e38471ba38d71c6a8e33c719238c51c5b8e29c7132388f1c3e8e1c470de38651c2f8e15c70a6384b1c238e104706a38331c108e02c700a37f71bf98dfc46fbe37d51be48deac6f5237a31bc68ddfc6eea37611bae8dd3c6e923745, 0x1a2a68bd04c1939be48af2cae5091d0eb7f6a4f6c8524a667de242c934128bb00f3ef4843d022004d41fae1178f38944e11d6d49b53ca03f2f2baa10866885bdce90142d123a343ec3f8f037bb0cd368aef5536fa91a8a8a0112539d1885146023ed3666f8f2464fb194e8c648e7909eb1b84bf3094914ab6832c73f5480cff6279f06028fe08b74dfd5901d41fdf4242ad30d87bb65eb82858069c0e8173472785aacff2e438a108faca780997767ac1e69485825bee7e5ee4bebc47e70e6c1da531c3cb9320ffb2b9a9bdc6fdb4bfdcbd9802eb221f80249658a035885, 0x183bb52bb31783a7d9a4f8951ed7d8f915b356ed7b387dab1ef33c4a51a556367911fced533c3ae200deae7404e466917784ffd611cd82ec72ecccc685514173fca97d98fe0805331583a5dcc179d543d1b779316b094170ba601e6da9f670008bbf0a55765631a4bc856f29480656726435e39daf348cb8563dfb02c222307bb0e72d86597360a3302b15acd486cede3e447ebed531aac358cbaf26e30fa47153d2b4580c5a3f928e9474ee19f84b5805d684377a17df65430e75713a18b2eb8e12053350dfc5127ab7b0b902717fb546087029b458efa89ebb35fedcab⟩,
  ⟨15349, 16603, 0x206d902f4816e40b120549028c8122408720369019c80c2405d20229010c807e40312015900948042401b1ffe8ffc47fd63fe91fee8ff4c7f9a3fbf1fd68fe447f163f7d1fbc8fd9c7eca3f5f1fac8fd047e7a3f3b1f9b8fc347e163eff1f778fb9c7dc23edb1f6b8fb247d8a3ec31f5f8faf47d723ea11f438fa047cee3e651f318f95c7c823e331f178f8a47c463e1d1f088f83c7c123e051ef98f73c7b923dc11edd8f6d47b5e3dab1ece8f65c7b223d851ebd8f5e47aea3d731eb78f50c7a7e3d371e998f4b47a423d1f1e8d8f4647a1a3d031e7b8f3c479be3cdd1e688f31c797e3cb51e538f25c79123c851e388f1ac78ca3c5b1e298f13c78863c351e148f07c782e3c111e068f00477fe3bf5, 0x7eb65e59c67ee53cffaa66a2c3ce8bdc15e750ed6f24e6cbede6c270f61f3d117e916354e89b188ccc3cead80ded9cd85ec61d7ee84e89be2db893d1693184ba8992fd5997a6fee5356d437f456e6bead09129311347740dc7bf0bf5b9ce7a199d3dd1b852b7864cea44c6a82faa7076687c5f64fe0ca0bbc046529f1d786cb50555f651f4022c6adc648095d72143413233c4b33bd275e208f5e5fab43ab530681f177c1ab2a050797c5a593a0d068a38928bca87f7fbea318adfded374e898e8d888ab336d33e4d6a7dbf70fbeddf44a57f305e87e16532004e82ce66702b, 0x6fc101cafbace1a6621308376bde1610ff268080943f76a166402214604a0a41126733d5a9ba309d0af6e548f1ea5ccd44176df00c2479ea047bf6e1a39bdb6958749859882aff919ec22a79b2f643dbb565d2e9d002bb450a49b04103e517c3bdde61878cd5ca0939e556b09aab7340c8df9f611cf674c87305f797b7299488c9344abc43fe27445d90c83a4c24d6f21f584732b2b47ee3b3382c25278de1ed5c2c4c4a1750cee8e4bcedb1b47026d804bae2b97563b296edd758049c01d4022195e3fdf9272108a6ac4c9980fcbb4c08e816918b6008745022b35e506764c⟩,
  ⟨16607, 17863, 0x22e3916ec8b5e45ad22d19163c8afe457d22bb915848aaa455322a4915048a62452b2289914448a0a44fb227c9136c89ae44c9225f912f4895a44ab225291284891e448322379119488b2445322289112c888a443f221d910a48846441722059102487f243f121f690fac87ce43e121e790f1c877a43b521d790ea4874a439321c690e2c86d2435721a790ce4866e4333219390c94863e430f218390bc485c642dd216990b2c858a42b5214e90a5c85224289214290a0c84fa427321309096c84aa42532121908bc84524223210f90864840e420520fc907cc83de41e720e5906fc837a41b720d59064c82f6417720b59059482b2413f209d904d482664121208a9044482164109207c903dc81d640df, 0x2714ca998b98c0387846be8bfd5500e1f41736bc4788724d969a5e55731bd3373db7c4ba5a3b2d584fc4d83565d1e47ee7350ad4652b52c74c25c99ba459275df857be7a344c07ac4b39c3fae48f70b35bbfe7133e8847d10f7daf91c7cb21cea4bc5c62abd93655e19b6690a238f7491d156906e6451e4f2860800c415e9c84fc6b3a52010fb12f6cd57bafef7cc895629540d243bfb68d66c832ccc59b2cbffb22972da8c6ea9dae99f5f2154058d87fc9894463ef13f38dab75b64412cb4f1a38baa8a6bf0d2c0a2423adbcaba40e9210d0235ee298a3503be99de16ad2b050f, 0x19e7c54126d68ddb3c34336ab86912813760e6d140b4c266a998776132b5ade3b09d73b3b2267ec35614c31c11ae96fe56d89a0fde4d0f0bc62d9a0c0a4092ceee388905e24f37f5e3b24f9e5b282c95234eba9271fe5b2a28a8a6350e53670bdf6e687482d07db2b9c5bb90cc54e43d1066ccde9f3478d46510d52f0c2bd10547c623388e6a22fa62e4861c9d79cad22591f56a1f572636d9488ce688dda5fabf2b960b37c78b1ba7d3c43c146a714af2cd023e4d9d4ac90fa9b32cc04e6321c5f290167d00b2a154060accc578e8537aac94feed26fcebde93857a1bb14762fe1⟩,
  ⟨17881, 19183, 0x257792bb495b64ad5256292b0c95624a8f254492a1c95024a7d25359297494ae4a452520928e494464a1d25079280c93ce49e524f09277c93a649b524d59265c92e6496d24b49258c92aa4945249e924dc9256491f248c92434920648f7247792394919a48b924509226c912e48792436921ac90b64859242a9211c907a4831240e920649026480b2403920048ff647ed23f091f748f9647c323df91ec48f4a479923c491e1c8f06477d23b891dbc8eba475123a691d2c8e724735239791ca48e464717238791c148df246e5236f91b548da646cf236491b1c8d6246a9234e91a348d164681233f919ec8cf2465d23229190c8c7a463923199189c8c4a461323049180c8c0245f722fa917bc8bc645d9, 0x4a3f7ac1c0c6d39b44811dde8d172ca0a9112b6d289b8462045359b1c972604198cc97e5654b86b3b26ab70e8d97427c468f937a8dbab12fef888fcd1b98d077df978b9285a1a735ae3c7244c7bcb0a49adc807526e55fb5e100c000127d4cf1859ae4676a9da81ccdd2345d5ee490a6389b89bc488f619fabd903998f47dc4b1e07424a5141f606c2e5e745c1e25f9a1f4907b378681f857a7b1a77c3a6e502212378cafdca8549ce2e464bb568e13f32420cb9807599f9e374855c24dea0421630fda8b8eefb0dee36d81915093a22f7315b8777762fd615fde9a19884f3ac8c332d, 0x22b16758a310f4d9670214a9cb955b7ec5136f325c519c0ed7cfc11e626ded95ef5fefdbf5dfc6684f45d89e0c897562fe852a9f720cdfdd64cb25dc87e6d6a9ada28203cea4b03fba36722be3c480e94147de0ca07cda42695fad6badc6a66731053731b533e3958f72be4a84d1812b8c76f46302d3ca4916ef202e2d26f6d1a77193d1d2fdf34f4600dfcd55b3369f36b5666137ccf4e43af381479cdc4a325e96a660846c960d94a73e1f97e1765bfd9c8d44a40c6dba6138f64ba8f2344acdea0b68ba9477a3c6eab7115f0708171850e9101541e353fc8a2f8de6ea5cc130f3b2⟩,
  ⟨19207, 20393, 0x27d493e949f224f8727c293e049ef64f7527b693d9c9ec64f49279f93cb49e4a4f19278493c1c9df64ee9276b93b449d9a4ec1275a93acc9d5e4ea1274d93a549d224e8b2742939e49cce4e5f27299393c9c7a4e37271a938ac9c3a4e19270b9382c9c0a4dfb26fc937b49bc24dd726e7937249b664db126cd936549b1a4d8326c0935ac9aca4d5926a8935049a664d2f26949349c9a364d0f2682933f499e64cf1267393384999a4c9926499323498fe4c7926399319c98c24c57262a9312c98664c2d26109306c982a4c0f26069301c98024bf725f892fa497ca4be325ef92f7497b24bcb25df92eec976a4bb325d692e1496ee4b6d25b292d6496924b43259d92cc4964a4b1f258992c3496164b07, 0x7595e7a2a46bc02c13345f6680ebe454da0b846657b60dd834171a008cb8b6bfce51622a0eb96cbfed4738a88512edc430cd291784f4081fa4be8fa5cdd95c8b9401f440801b3da97bc1d87a639ca1595235e109a477162a6e162c75ac07aef5e1d8720575458d1e8ea687f5f13f5804e26e0ec8e903d1bc41d9107e278ee14c03690ebdb1cb44c543140a3da4d031703952eba84475a734add6b537aba89cf7bad5176d3e09afb616f40a5cca819fa9814c2374ea68d0275ad1b6784a0fff6bec5bb3a4fb7fab9d0f1b223b6236d7faf3a378a4754206cfc48358e972f51bdf6ab4b412d, 0x2011360a37fecfdf1901a61431f2f1ea651396595fc542adf439f931767b8439ef5bb627de78448d0ce5c4050d9d8571308d9e00f8800e6a0a0f8bc62d4a3db5c8126b2cbb552591be469c1ced5ba547e9c9e5b4f2838f26206b02384541d8843e8530cc045d5cea0487addb8884f546debd5f815722c5345c032d9a378b48c1fc1ee1da1ceeb4acb2be41ed49531346d552d4062f7eb88a0ab15a3e53fc58ba5eeaf7e78db6ee1d51abd934f058bb07b802da6c4ac1433aab52f51853b2982b6c7ac766ac7ee328d50b71796a088012fbbb36cbead8fa9fc3cdc9c66c9df4ed9aca098d6⟩,
  ⟨20399, 21661, 0x2a4e95244a91e54712a36951aca8c2545f2a2a9514ca89254412a1d950dca86a54192a0995044a81a53ff29fd94fd4a7e653ef29f494f6ca77253ab29cf94e64a72a538f29c394e0ca702536329ae94d2ca68e534529a094c8ca63a5315297f94baca5ca52db296494b1ca58652bb295894aaca54a529d294b94a4ca5025273293694984a496524529219489ca43e521b290c94854a426520928fb947d4a3c651df28e99472ca38251b928d39468ca342519728c794624a2f2517128a49451ca26a512528919445ca222510d28859441ca1f650ef28769438ca1aa50c9285b94284a13e50932841941dca0e25053282394114a07e5035281494074a036500327ff93ff49fb64fd927e793eec9f6e4faf, 0x4fc23a684d748b1691dedafdf999cda08aed3a129c3dd7480d980a14db39d87ee11983c00f6c5697b2e1072492eee5c1ef41d54d40d8f2c1a1348c209fe7139bda542f510935a98d3d3518eb4e7da4a7e52d1d3f3dc6a9ed7e4b0bc129c03ad154ed04567d19407f23e109e6c67be3a6dffa90f0fc3f292d452170499d4b7c697843ee8831ba26544c51f43f3b787074a93102ade6096118eb84c13dda8436e8df58eaf2415eb8932c441cc57c2b1542d62d381bf04ff65934b5cdc97796aa734fa91050aea2d8987cb570006c19b1afbaba3f44ef1080cf64d3159364eecf1533817a61b4d5, 0x47e27834daa505e1ed901b23874d9ebcff4af213faf27a4e49b5aa6031d8139bfe44487f2366577cea1df463a3d1b39881c6c552729b1c51345a18da6336dfef5ad93c5a16896244ff86dfdc9bdd8b17c972104bbadc0fb58f6354d4970ae053bf796fec322675a8c9e859e6fc3d60d40264bc25e9794cb8b100866dfb6b9a561811b3fea804a9555c74b7e5b0b8b4f0ac2b1d5c7a520a37e9a40babec95a001d40b31c22965d19c6d2c56e8f6d81c9b8a769f87ac91be635fcc1abd26dccfe7a34e33082e068e0e41d14690948688143eae9b5537da242b934d981515da6443aa342262590e⟩,
  ⟨21673, 22943, 0x2ccf96664b312597b2cba96574b2ae594d2ca596514b242591b2c8b9640cb1fe58f92c789637cb1aa58d32c6396304b17a58b52c55962a4b14658972c46961ecb0e6586f2c3696174b0b658552c16960acb04e58152c0796034b00657ef2bf295f4cafa257c52bda95ebcaf5257a12bc495df4aeee576d2bb095d7cae9a57472b9195c7cae26570b2b8395c14ae0256ff2b7995b9cadaa56b12b5695a6cad1e568d2b4495a0cacea56712b359597cacba564d2b25958fcac7256332b179588cac2e56152b079582cabfa55f32af69579cabb255c92adb956c4ab5255972ac2955e4aade55672ab19556caaa2554f2a9e954e4aa5655272a8d95434aa0e54fd2a7b953aca9d254df2a6895314a96654a9, 0x1e332fe0ff3f2f9661dcf1f6e6fa62916179f14e1dfdd1c9745fe1ed89369ffeb30a6ef931b2f10eff9712c7c376f557258e823c3af96cf01cbe373b92be25d2ac8438f39eca4ccff6b7085f58aacac8485187978f35068b937331110fd9c5c4a675e63ccac0e6f698887e9daa1430103e57667aa25f28ced47c72171bbf75c80a24c6bc90a7610311fa016c9b78dfc9785dc45336dd62b1acce1c7c429fbc1c0430d95df36345eb26c57a927b58722dcac9e4e55b62ecbff41bf39a463994752380cf819d593a6d6ac0d7319671c263be34b6be2e145dd8110c7e3f3b244ed48a270a25a09ce71, 0x2d6c55b4323182a0b8502f3d7459feea0810b6193c72f7de8120aa279498633d3d50181744ffe169238d1a1ed6ccf6c67c593720587ae41e2b88147ddc3efa3b03c3473fc01dae3350f3de72aff79e41e5cb34827aff51bef6442763e1f5f8921bcf2ff5a01fd66c3dc39bf77247d80f24819957e53e7c0b7650382fc26fcbea37d85c4ec1c835c0d3caf5d7815ac75b18bfeeb783e94f31f824f5a15e3e47fa2a12e5a9a9bf75f9501f371bada84fb6ac26cf15f8f29c4c1194d20b05707575308ab6e6c0f55af39b103320bdbd6e7bb62a898daf6cfac56128ccbb46e869713f4c85b1568a78⟩,
  ⟨22961, 24137, 0x2f2497914bc725e312f16978acbc4e5e212f0d9784cbc1a5e072efe977c4bbd65ddd2eeb9774cbb8e5dc12edc976b4bb525da32eca975e4bada5d672eb29756cbaaa5d4f2ea397504ba7a5d312e8c9745cba265d0b2e82973e4b9da5cdd2e6b97344b9925cc32e5f972f4b94e5c892e43971f4b8ee5c752e3797144b89a5c4b2e23970e4b8665c2f2e1497074b81e5c0b2e0497014b7fa5bf32df896facb7aa5bc92dd896e8cb72e5b872dbc96d9cb6965b492d9e96cacb64a5b1f2d8c96c3cb6025afd2d7d96bbcb5ca5ad32d5d96aa4b5465aa12d4e96a54b50a5a7f2d3b9699cb4b65a4d2d1d968bcb4525a1f2d0b9684cb4225a0d2d00967fcb3ea59f32cf6967a4b3c659db2ce8966f4b36659b1, 0x8ac8da615236e3816d046dab05542e6b547b4c764cf0dc6f02805adc207b5588f73c8505c92e65af6238be0abde9206009b55e54f87892096ab39fb8bb81ab02d8d702e3098bd037fb626c927c2612bf9cf5de34aa210d496cee93b2fb69402bf37e81f0afb40b206e702bf61642e674f293a83666354db3384a41dc2934a84048c769b4757eb9848a9f0d7d99044145a8c09dc342733732dc3293fe377ded89310beab8b1b4131c2e30dd4b6c8db6d78abe3893ee22437fbed086a016a8a713b3357348b1409272f32d6949ef85ee63049591593ec310b1aeab75fd0137e7659b82cafc20acc9583, 0x66a7359bb8aabc86a939d517ea66d882562c48c5a3f394510a96bab0cf8eb27f277aa2204d3a726e4f015bf1a4c545916632c9c8a629f8047c05e974569c0fd4d580e053f1079709e5def621d5ac57eb2b2677d0f89857998387f17da857ffae776ac6947145e8da57dddad7b4aaf1593fd3f7cf7dbc83812c876849d694ea8c7d68282ac07524fa9ddab72be4dbadd09a6f078487cc52aaa2947eb274d98c7eb779425f20f1b6ec3a0081655b3750b0c278dbf667b2575cdcf1c61ee6c81ba37f4c2942107cc82fd3726d85bd81f4b765b4a8ab2902af43450b1716bd0fed09e08763d79b3bb70a⟩,
  ⟨24151, 25579, 0x31f598fa4c7b263c531e098eccc6fe637d31bb98dc4c6da636731af98d3cc6866341319798c74c62e630d318298bfcc5f662e9316e98b6cc5ae62d5315698a94c53e629b314a98a34c5066265312f9894cc4a2624b3120988ecc44e6221310e9885cc41261ff30f898784c39a61c930e3986d4c33a619330c89862cc30e617930b79856cc2ae615530a5984e4c25a611b30899843cc21260f530749837cc1b260cd305f982ecc15a609d3042981e4c0e6606b30329817cc0a6603730179808cc0225ffb2ff397f8cbfaa5fcf2fe297ef4bf665fa12fcc97e54bef65f772fb297d8cbeba5f572fa397cecbe6a5f332f9397c44be125efd2f6c97aecbd6e5eaf2f5297a7cbd165e852f3a979ccbcd25e57, 0x23692bd379dda45bf724084908f6936aa7abced2936dab1723ac32ee7055fb44eb9bb279659fbae89fa5aa1e8e998ab4de50ee94327ae9c633aa4c7cf3e576102066c31160675acb9e93500039c2bb4d8a4f4c2e58bbd51dccbab1b9fb625926bb26f17628c6abef200a3dc71b596bd9b71684ed4394463f3199b3c27cb819010cb64ffdb79cf86435e9339d1d30673f0981894fc382b0ff0be29eb5dfcfaf33ce2f7f9a660fc5332f927e87a8c4e9aec8b2d203e0bb88037649a782c76cd80f8c46f7b4493e547ddbce407061978be9cf138f80579a1a84cbffddd83bcd63aa4971c5b076fa5b1a1f0b, 0x1dc7a8dec74edd2046fdee09975419a63e095737b185438f48ca8f279a20d0577dea5184c8e9dc295f4bbfa16556e703c311452bc0b3db882bfc0cefe6134a3b5b8ab494a7e345d510458a277ffd8000e5009e894c448288016d3bef16de4ecc77f54faee63204111f493685eb5009a90be8fe4ec275f059822a3582cafe5375021d975b68d53eea201d4b878fc592c3cd6caa1e9b72be65d4081ba349659c4935c482b8abc3a1e7e6dc1549739609ec47ce550fa8ecddcfe970be0e684788edbc335f63ba81503a70a292527222e7158364fef441caf194e34da447e7302eeed544fe49df6398d630f1⟩,
  ⟨25583, 26839, 0x346b9a344d18a68bd34589a27cd132688734389a1acd0d26863342e9a164d0ae684d34259a114d07e683b341c9a0b4d02e681134049a00ccfca67df33e699f04cf7a67ab33c899e14cf02677933b799d6ccea26745339f99cdcce626727338f99c64ce266703337a99baccdc666d1336699b14cd7266b5334d99a5ccd2a668b3344999f4cce66661332d99934cc8e6641331d998c4cc52661d330399804cbfe65fb32f99978ccb8a65b932d699694cb42659332c799634cafa657132af9955ccaa6654d32a5994fcca72652f329099444ca1664f9327b993c4c9b664c9326399304c95664a3324f9924cc91a6485323a9919cc8ba644f32249910cc872642b321399084c82a6409320199004c7ea63ef, 0x6a162db15c5096dc2f983c9587d7f3b32816e0ac98115e1558bb91cc944c2e4f2972dfe8919c0ffea0b1523b57b6639bd70d4071ff1acfac73437698983e49c23500c93dcc5a2fb149971666333d22eec70bd0d80d45f79f18a9580a8b53e1d29de1c634a3f6375d1ff776f966dc5475d409562bbb8ecc1ca6c63baed9c4b525bafa6249f09a55c9981cbce6e792bb09392c4da236163cd3c839c27a8102a8d621ccfd5ca49fcba3051b2b59b3232fa480a85a5475230f6f50ee4dc67d26d5b7689bd728475280369ac82d7d1b901a46a2ac610ed6952b8f651a249f1cdabdbbc35c78e1ed441c5a5947fd, 0x7b200d454fc2915ca4bae951c770e822dca4353ea90a2472c8309cf8ad51d812dc8a7cf36afe0fdd331e91a0c2e1c766e73afa71bba6b5234eaeb44e4433d9ee2937e8551b015ce7ff124f5c9d7331e7e5bc81c0c6e3520426c492f6aa6d87b9f57c85310a3bf5f4ceed56faf57c05fe23651782ed74c96d33fb499ba2a74c10ab72c1921359e7ca04c9bdc91c813b3810a1139b02d73e4be28ebad32271b8abfd25496fff45b983966dc7e7b5a8420faf1086d3db47b9473d23461c3b7dfe23dd29af69e3d4021c61da7dbe05a0fa4121268e8c7031306fc97c47f2650e506e3dd10b5a8ec37908fe134⟩,
  ⟨26849, 28181, 0x370a9b80cdbee6ddb36e79b734db866dc136db9b6c4db4a6d9936c99b5fcdaf66d7336b09b574da9e6d3f369c9b4c4da566d2736929b43cda1a6cfd367a9b3acd9966cc736599b2bcd9526ca1364d9b25cd9226c8f36419b1f4d8ee6c7336339b194d8be6c5b362c9b154d86a6c3136159b0a4d8326c0535ff9afbcd7c26bdb35df9aef4d73e6b9535c99ae24d70e6b7535af9ad64d6ae6b41359c9acb4d64e6b2335889ac3cd60a6ae735709ab24d5826aa335499aa44d51a6a87353d9a9d4d4d26a6735259a8f4d46e6a2b35039a7dcd3ca69e334ef9a74cd38a69c134dd9a6d4d36669a334cb9a624d306697134b59a594d29e694934a39a50cd25e6929348b9a434d2166901347f9a3bcd1da68e1, 0xd6ee469e9582b3b4f224110b847a28bead505e2529e54d5ff8b1e53754146a294bcd73d070ad285c6415114c0fe2ffc01ca2878050a7b10b7dab7a268cf7b318c979977ab296c4eb113eae574f1b21c42900e7c5645ef2d21c8c20f33813bef3eb930ec5c0f0510ea3656c951fc958f46bd7d6cf2e9c9c001e00ddf25491d0ca34b51d666fb0d46533a4ffad9f5ecade79504e92b7f93b60d86afdee167a5787aa36950347f43f83c85ff8fce01419818f89767fb21ee0e24882eedf044db7d7472a413cf75a31ee9fd702c8db95c65c14f14b5613d055decb2ad2602fe29811038221c68b20d08a6dc871d5, 0x37873dce0e51f6d51d638b99246294eb518db2f7d3c8ba0226f481110c0b04dea9bc9c75f94f2ef52be105cf852fcb94ddc8c11c6dad68b3ad9ae4a225efb6e12f1f6466ae4f168e6db8f44cce6a01fbebb89a24c1671ff54b6852428d626467c280c781980134d50caed952fe63a508ca20c5a8cdac0dbd490aa8556cc8142b2a86b6aea0b54b73d7e0b71e999338f4e60ebdb3da52333c9792f7d907a2a6d888c37d8f790ecf8cbe048ca4c3f6db89fecb7aa0a6ff76d98d961bdb8796cde545a9b387ef2821486ae21c5463fe56cabbc187a1e0b44e21880e2c3b425f2440072fa72b8e8f6fb6a022898e⟩,
  ⟨28183, 29443, 0x39819cbf4e5ea72ef39719cb64e5ae72cd39659cb1ce56672a3394d9ca54e51e727f393b9c9c4e4ce725539219c8ece45e7225390c9c85ce422720738fd9c7d4e3de71e138ed9c744e39671c938e19c6b4e32a718738c19c5a4e2c6715f38ae9c564e2a2713338909c454e20a70ff387c9c3b4e1ca70cf38639c30ce17670ab38529c244e11a7087383c9c1d4e0c6705738289c13ce072703338139c07ce032700f37fe9bfdcdfea6ff137f49bf8cdfae6fd337e69bf2cdf7e6fbb37da9bebcdf466f9d37cd9be3cdf0a6f8337be9bde4deca6f6137a99bd34de7a6f2f378f9bc5cde226f0d377d9bbe4dde66ee937719bafcdd7a6e9f374a9ba4cdd126e81373d9b9dcdcea6e45371d9b8ccdc526e17, 0x140155f21960d9b0a221400e3da3f747a047f390152c2a6ba16e3cba9d202063e00009dd0a4d83051ddf24131bb2bd3eb765d7f5bc6b0a3b436f27e9c4301b16c8f28a065e32ccca5f737bd73890b50ff72d54816b8a4e5733eb7aa106abed8db36cc41a32d7e829ff57f0688b006ba09231ec677f773e22321a94bc88f724ea9d586dd1d91bfefd94fc8863f0dbc4ae32255d963feb0bf90c4f23178d8b46601cdec6daa2d7c4e9128019892357e1c99dec1e53df65e4b23ce6235e3c625dcda3f1b355067fd2bad2eeaecfbf5866469d9f946028ac0b411b5c5d4738a6f69e6346f4f62078cc45e4176509283, 0x117a18e6537a001e11bba739db042a4bccc964e93a719683954bcc0fbc2288978dd13474b4bb865fb0a5064e0df5dd18088a466727ab1e51036b97d7617a129a3800fc151b6884abd041fea616ad5a7c7d90c6eb04e61db19c880e3448bdd6affca92afc85adbb2cd8e22b7b59f330f76f42fb190d9afc01fa1c028b5fc75fa0a9d239ae19bfdb5fb07d6f9d6912cd6f87d9909e023f4013bd4521ccc64a4adfbcdb1395ec09ed343145aee39418ba35f198e0f65a81600a2f551030758e53f08d0b0d06309b0a06c466889c5a1a0318e8f16b7b041de20b64624e6a155bbf36c873dd84d2e4c235bd86047cadf⟩,
  ⟨29453, 30859, 0x3c459e214f10678793c3b9e1b4f0c278593c299e0f4f06a782b3c129e01ceff277f33bf79dfa4efc277d53be79df14ef7277b33bd69de9cef0277713baf9dd74eeb2774b3ba09dcd4ee5a77213b8e9dc6cee0a77033b789db7cedb676c33b5b9dad4ed3e768b3b429d9ccecde76693b319d954ec7e763d3b199d8b4ec42760f3b019d7ecebea75eb3af29d764eba275bb3adc9d6d4eb4e75a13ace9d65ceb22758b3ac49d5dcead6755f3aa69d4f4ea7675253a8f9d41ce9f674e73a709d374e97274b73a589d2ace94e749b3a469d224e8f6746b3a2e9d104e87e74393a169d06ce82a73f339f39cf94e7be73c939e09cef4e756739f39c99ce34e70a738139bf9cd84e6b67357399e9ccace642730d, 0x1c2d0e354106c0668218f7eb1d21c5336a32c6c945832b389fbb1976fa7a0b91a1deba364a4bc54c5dc5a1c4a9c40daa1444d295a3592032147c2207132183c8274e21bbce6d8da8aa8950c1f0ab319451f223913d674330ffaa75db9abc72444ff450184725cc11032a48caedec6f222cbd06544ec9371a7354cae56f4758c69f9ff800593bdeb509a7e622ad286d46c6132b4118294735a0a23fc9b91dbcc419d57c023cd4fa7085be60a78ce9da88b98900d18d4154b51beb46da9de41947f65b7ef2713e09fe8dcd0c681a55cbf2ad353b160dd11bd410c663d2a068033cc78497b0523349da3cc9533d20f95, 0xd7bbd78f1513d97b273d7a2aae836dd66382f2c31104a2044f3c993a3228476a26bc9f6b9814003c2150013af355a9ad8e569aae7c0e5d22936b108b1a55ec9d758f49faff4d34004fdced1497ee8df73b6c29eb322e7739c1338fca1156d1e03dc962839572700aeb0ce8354d6659968a26c1845c6facf4f455ecf9c36b67910c69acaf81aa846322c98b69287f5b700d46e12f623e0e05b115ed40a34accd0bc07b9798713136b59afa6e058022774c4e04c0986b2e1ed7dfb8433a554ba081b4cc7fb6071cda484f5f06d3c85ed18ef68f1c5a46b1f58dbfe368805e43cbfb80c0432bc5c3e80c6fd14c09adc⟩,
  ⟨30869, 32213, 0x3eea9f72cfb7e7dbd3edb9f6b4fb3e7d8f3ec69f5dcfaea7d633eac9f54cfa9a7d453e9f9f4ecfa727d333e8e9f46cfa127d033e7b9f3b4f9ca7cdb3e6a9f28cf9267c8b3e409f1ccf8d27c673e249f0dcf8627c1b3e0c9f01cf7fa7bf13df79efacf7d27bd33de39eeccf75e7ba93dd09ee6cf7167b773db89ed7cf6aa7b4f3d9d9ecdcf66a7b2b3d8e9ec64f62e7b013d7c9ebd4f5da7aa53d509ea7cf5367a933d3e9e9a4f4ca7a5f3d2c9e95cf4967a2d3d139e88cf4367a153d089e83cf40a79ff3cfb9e7ccf3b279d53ce79e734f39279b73cd89e6bcf35679a33cc99e644f2e679693cb39e574f2ae794b3c9f9e4e4f25679253c839e404f1f678e53c6e9e364f1a678bf3c569e284f12e7895, 0x1db23f0d0355d9f106a2b755a2e8eeac79e2300f679c14e38a90fa712b90e9e643f9853f78555b02819d408022272bb58ce2dd5cd8147552ea24b2649bf4fc7f79c60d1c8062ccdacac29e11c4fda0c2837f97e0ff083920dc71a3309b53061c069c9258ab785b62631b0e18635bbc60de38662382848c3a8764a0b7c70140c1dcb690d57d53f9a39e505825c38fe3037ac580b102d8df95e2ad46044a43a9aeb8cb73e4b0893227384af6817f857f45b085209443ecbe32103dab0a659aae913d7b93e36507bd4b5b1302542d1dd93f849ddc7b763d367333654725c970d3c1a14a880328d221b776e170c5b9b3b95, 0xf54f0655e9beb6fa0fda60863f1a805ee9723dab4883c90581381f99ac65d348ad6ae5cb2274b6653f97963afd658d6cb84d56f6c89f7dfa05b8a481200525504f89f8be0ece95f6b68132f990af8267395c7370d98fe37993f4cf4d029dbccba101810bb1f14409fa1c49bf3d5e9bd552f7a322c785f3d723ca8eb566c972ce611357babc9fbc65262559f49be4d3c35381521cdc445de733566ecd4a2c5f096870f93bfdc73b8c4791d57d484676a9d050b672fed90e5378eb96d39b6589d8ab90afdc4e916813b56963d08b37ed818544bb5984c51fb8b16d24791d4f77334563a79a91e6a9c5d6eb679b4ba230⟩,
  ⟨32233, 33479, 0x4163a0af5056a82b14149a0a150502827b4137a0985049e82494122a090d047e82334118a0895043e82154104a081d03be81c740dda06cd035e81a740cea066d0312817f40bea057d02b2815340a1a04ed0262812f408ea0465021a8105407fa03d501ce80e1406da035d019680c9405ea02b5015680a5404aa023d011a80774032a012d008e8041401fa008d0042801d400aa003d001680033ff69ff3cff9a7fc93fe19fed4ff5e7f8d3fc39fde4feda7f633fb09fd6cfe967f433f9e9fce4fe667f313f8c9fc54fe267efb3f7b9fbc4fdd67edf3f699faecfd727ead3f539fa74fd367e913f3e9f9e4fce67e713f359f99cfcc27e553f239f90cfc827e353f179f8acfc527e053f009f7ecfbda7de9, 0x1494b6535521af8592c47a775a5bc5d7430e9bb17453189085ac7e5c795f86fb00fc6c219377a5adf7186c80ca0c2969c4de32f122961778abbcbb54720dc3da12ae53ecf5bad096dc4783380077781a94c12dd4ae66a3ea76644ac4b2a4cc45153bff8437ffdade1d65c6c22c5adf5826a86258b8dc2b9df8da78bce834b0f32c2f42a45ff563c5febe7447e41e445b4d756b7a95c03e9aec6a9182cf8778e19cc550116a12403f601e07689ed238c6254142188812de5d3d949159e084850476c7004f275c86f1b969bd83b34b246f0b61d4225a1937482477f917e53390939f22ad0bc504bc34f0a5d88c994010d69, 0x147e16481fcae05636c63440337cd65fbc6c0df3ea01b206711ddb81de08db5b4db5db78cbd974febf5c0d1708ef00cd817c81ef6786fac610fb6c7ab38d0c049ee8370e0320cff80205d41f5f7d6c7acace4d6e4a033e0d472b67650aa8f841cdf87f5824b67f1156a14b1b16a53d3171e9ef2a97dde1ec429323b65c60931159076b654da1f129361a7bb22103a0c9b4287f1ac4205a0c841912232af17c2db2a49f6aba8acc6b2260fcbb88c8dcd6cb92ef6193aa599fb43c1b286b15f65241173c940a554fec3a132216e54a8d16aba2453c93eed22493265ed1a8bf38bc1168677f4a0b57ed41c7a5ed820f7e039⟩,
  ⟨33487, 34757, 0x43e2a1eed0f6687a943d0a1e3d0f0a877f43bba1dc50ed6875b43aca1d1d0e6a872f4395a1c7d0e3a8717437aa1bbd0dd286d74368a1b3d0d8a86c3435ba1acd0d4e86a5434ca1a1d0cfa86754331a19350c82863f431ca18bd0c4286174307a18250bfe85fd42fca17ad0bc285db42eaa174d0b9a85b742d4a16950b46858742bda15bd0ada856342aea15450a9e854b4286a142509ee84f14277a138d099a84af4254a12550922848b4241a11dd08ca84614227a111d0882843b4212a108d082684114202a0ffd07da83e941f3a0f7507ae83d541e5a0ee5076283a741c7a0dbd06d2836541aea0d5d06a6835141a6a0d05067e83354199a0cb506528321418da0c2d05fa82f94178a0b7d05aa82cf, 0xac09a96e1517b51e29cebfaa4aa03b8c7a9866a2af312f82cbb3f3ad6dc042104e5bd6a6f10f460629beafa9bd330ee0babc1b50d2790603295d9598372ae285b63daaa0ee5cb30b34fa603a73d9aadd3580a3ca5f7e540784dbbf5884a93b7a89ea1f46e5eb6d820620a629ddecaf1012cb1f80a66261a4e55674b3220f670d16f0a73d6a92dcc5adec80d97bbf20299a4b05be62ed256dad197c216e1817db83394f5ee5506322bacfa2e97fc8dfaa603811933703d3454ad83612270b9b94b3c9fc23bd069e367f69d7df8cfa627e4cdc987ac5f86f39ff415078027e0386c80eaee438f5160c765c5939b8d77f9889, 0x3736d9128c02b8132183c618dac2783b0f833e575e0f8f87e7d715d14b1f7ad4265a5b9023539408c7bdae0747a29fa97471f081289198e54cf683c805ee9470a7d69bfa09acb797aff29dc770cbfc0b261c390aae9903c5bce0a9b82403b9816b7ab7556ae4a172dec70caa7d31b4ae59d2fdbf1e230bce703569c4c288875d40534fb3ce10e34aa62a8e4e3fd0a1190ba16254b5bcc261c47a6f3f3bc222927933b06f573dc3d99201954813a58229bc93cd006cd4a4d696815587a747f187c7dd6b64952dde6262fcc10bb3a50800e25136cdcf1605f699a857bfa4ccd5e0fee53069731ee3d2ecdbe210f4b2f7350a⟩,
  ⟨34759, 36161, 0x46a0a34dd1a528d234686a342d1a028cf34674a338d19ba8cc54658a32b519568ca7464fa3265191e8c894640a31ed18de8c5d4629a311d18768c394613a3075182e8c0b45ffa2ff517ee8be145eda2f6517aa8bbb45d7a2ea517468b9345c8a2d7516ae8b214589a2c3516128b07457aa2bc515ae8ad14566a2b2d158e8ac1455aa2acd15468a85453ca29dd14da8a5f452da293d14928a41451aa288d14328a0b44ffa27ed13ea89ef44eda2745139e89c344dca26cd1336899544c0a258d12ae895144a6a25151272892d4493a248d123689114485a242511fa88f34476a23ad11a688cf4452a224d11228885443da219d10c288514421a20f5106e8821440fa206d1032880343fba1f750f9687c7, 0x63c86172dbd4552e6cbdc8eaf5774d01d359ca8df05f92b8e0e177a3b887364b74b5861dc21310b80d067c077614b2ad10dfdc1e08ddb203176c4efa4a8b3047f017e997d9ac10fc545dd3584ec92a9ca64b7095c3f8557f771e730c174a1f1445b26279c077158182d0a659311e2dbe36f596eabfa73215c5084f5631cbaa87e01e84adccdc23596a35f819e9d64bde63df6a404c1d8699ac2cbaf48bbd62722f7025fbc7b84a70388d1ecdfde7466bbca2d87c4da6b3828ae8ac1f78a42cb530ae6bd1def7627689ffb1a7f7010ff3c6a1d3c23615b1510a8d3fa997a9f5ed860d500fa34534f3f1f0d28e6797a82e75e3, 0x3a5a41bbe208be555a75519d9989df61af9b68ecb9fc21e85541acb0f0e0640aa51b88b9fc951009817c90e7504adeccc2637dca1841cbdfe73f6baf53229e451d4f2cb2fca31abbbcd6bed9a98597b5e358bfa18a8c2a7b9796dc3dc62e118ec92a7219b352e409469234c45f755e81f52f76ae7ecd01a987249cd937908d6820d5c8cad43d9120733f1c1412c22d95078199cc4deae675bf870911326fbb1842911d25c56dda2c1f8a8121d65e09132846202af61523d06f2d601d52054a9613983b605aac999c96f8b733325467c0d3f9602f3b16a6077de0165942bbea801818f863338eda55701c7ac3d6148e249c14⟩,
  ⟨36187, 37493, 0x493aa49c524d692574923a4905245e9221490aa480d23f291f348f8a47b523b691d948e4a4705237a91bb48cea4665230a917b48b3a458522a2914f48a2a44f5226691274889a440d21fa90e9486fa4315218290b94857a4275213690954845a421520e6906d4829a413d20869041481da40dd206290254811a405d201a900747fca3fbd1fc28fd547e4a3ee51f6e8fb347d6a3ead1f3e8f9947c6a3e0d1ee28f6947b2a3d651ea68f4b47a2a3cfd1e5a8f23478ea3c551dfe8ef74775a3b9d1db68ed34767a3b1d1d7a8eb14757a3aad1d228e8d473fa39e51cea8e734734a398d1ca28e25470fa38551c028df746faa377d1bb28dd346e5a37151b6a8dad46d3a366d1b228d8546bca35c51abe8d5b, 0x2fa8cb301b1ce01c0b6c0ef0ca4910cbab873959792f684e414c5ab2157ea58b77044a065b2d392228a0232ec2e232055540f0c682c2f82a8cb5c848f145a9ba0ad711b5e1ade493e61ce9b263bc1a8781063640418099f2e3ad0c14d1f0fea0c7cfc30a98814cc6527d3434e106bc57062e9b916e104d79fa8a0ba3766622a7175306c7cb088f28c16054f05d560ad448114993596e579a92fcd27ed71616e951575a2d1bd8d92252ca92ee9a88cc468282be04f25c64bfe2dfdb81c2c3b1f8713df08d889c89527c76610030104d8924b7f3c764ee3beda9eba4dc38b613fc3fec47a4938d18ef761f3d3110d1db2c53bc11, 0x203385b7163c349dbee686af37746d5fac4403ac0b7bcf8ebb7d885476afaa9bf29c66f5db357f393ec5b67e85fe6fe9ef200d44b40fee55fdc9168c05ffeefeb3a87067399bcd53ad2bffb57a3e2277afe37fe33c803eafb67ec6fd13af5505e733904877d1d74967d1de6dfc1c0651ac20fb605d0d2c6d27d3fffdcf979a37c6ae5f5ec12c2d74b0504a22d81bcd4a39a68d37c3b00c58fc2ab18ce96db6bc4f43746bb274816e1514ef1170d667262988bb69bf00aa65511db0f49eae40f8deb10f9242e7711aa79bb5cef4db0c54e2bc8a349a132fe7af91af7501c9efbf67f9fcc097730b480ccd83c6e360dbecddf5af⟩,
  ⟨37501, 38873, 0x4beca5f4d2f9a97c34bdba5ec52f4a97934bc3a5dfd2ede975d4bada5d452e9297434b9ca5cdd2e66972b4b92a5c552e1e970d4b7ea5bed2dde96e54b69a5b452d9696c14b54a5a9d2d42969d4b47a59952c7a963b4b1aa58c52c5e961f4afca57a52bc695cf4adea56e52b6e95b14ad6a567d2b36958f4ac4a56052aea955f4aaea555d2a9695394a9aa54b52a4e95214a8ba54252a0a94e74a70a530d296a94a54a4fa525d28f6946d4a34a519d28c6944f4a25a5115287e94134a04a500527ee93ef49f2a4f7527ae93c749daa4ecd274e939749caa4dcd26aa9343499ea4ced263e93194988a4c2d260292f34973a4b5d25aa92cb4962a4b0d257e92b94956a4aad254292994946a4a1d2506927d, 0x130086b940bc6f136825f82c248c92d75637317396da8b7668a2b0bf12d17677a3738e453306d6acf07f870654a9a8eec485fad0ef77622a01acfa03daae6e82edec085eb2eddeedfb5925cf1fb938176918415878e24bb13516ae760da60db2f82f3c5e0587d76a2b1cbec64b17526c11b738c79d80e6782439611b31feed0f185f97167dbbfeff20e412f2a6b5eb03e64f756f3ba3e5b39f908ed3f94f34c6fedcd4da758b83dd265fa63787df51e4581f96645bdc22208642bd4383b1bf741fd19f283582651d197f03a9ea011734664585962be668aa3e1fcab3341ed3237e16f86713a34c440e2a9ade804c6c54bdf81f33, 0x368a0605434b8db8217b7edff24667e909bf89e1360488ade18a90622e4e864dfcaf8528abb9bf77496eab0d36d949061a73ed690871a855ef4f7ea39978eede0ee2825c4a905bfd81c20519ba7accd2101ec929909597cef627d05ba992a9e8ced2d983363aa26cda98fc3f4eec52a78a46d9c99e7180b04bb7e97402c6ea90d1b27e92cad2628f2e47d7e94cfee31b64a709f96f60b6a1e3360c1bbb8c1b91507b146d68fc935cbccbf0293a4ee3ce8df84627ed3544dc7619e0881d39f4ea71f80c27944f4ff9203cc601cd351a779c41205f86a677086a18d91081bdbe8b76aac825d9c3b6a4144904a5c66c9e60a822a1d⟩,
  ⟨38891, 40213, 0x4e8aa740539fa9cf14e74a738d39b29cd74e60a72fd39769caf4e51a7275392e9c7f4e33a719538be9c4d4e24a70d5385e9c2b4e11a704538029bf94deea6f3d37969bc54ddea6edd37629ba74dd0a6e7d372a9b934dc6a6ddd36de9b634daca6d45368a9b354d97a6c9d363a9b174d7fa6bdd35e69aeb4d67a6b1d35869ab74d4ea6a4535169a7f4d3aa698534ae9a554d27a692d344a9a1b4d09a683d33f699f14cf2a675d339a99cb4ce3a66fd335e99ad4ccda6655332299854cbea654d329299474ca0a64f5327699314c94a647d322e990d4c7da63e531ea98e34c6ea633d319298c34c5fa62e5316298a74c43a620d3102986f4c35a61453082983b4c17a60a5302a980b4c04a60152fee97eb, 0x6a5266c0a055885be6bbf0fea08b1408b4fc08b83cdd469733f4e65de1230ae48b757196946b9577f8b7ac18fe42d4bdd7b2e8bb7e029b5f0c7abb4fd2f4da62df5e2873ccec6b5b4c5521ed18fb807f5a275eaa131b0ee6d3f868b514b0de8aef5be30cba97a97ac695b2adc333b73157b48194cb1726b550eaf78ef2211419d5f874919b1e0f75480bd8d6196c60b88f3f88f4d194aa996a54a0f14b96d01d2ccb92bf5e1d5d0852403fac373b78067c736f3351388e59f62ab5e9c4cb5abb66d7621d223d278b788fdab1ea2d451184e447d9030ca45bc2157c8be922f5b3d5ce7bc47895968cd5c3a9f097ff86935c136a2a1, 0x46aa6d488e355cb96f9a6543f5a09498e47d8786ad63a7aac9ad98c83a873ff04d2f8efacefb88ecfad767ea07d3e1bf5a4a7cd5118626756bef24cb99be2fab10d38ca4bdfa3055644e867f2ac231c1f6afd0fb31dc4b1e12d09d17682ee9538f0433ea95cf01d7edd02a7ce2fd1c81d7ec459a81accddbb81c73887c7bdb87f6c4d0e8b4c5d4ab49dfcf6235bcb7cacf323ebfd24a881842054bf454d0b3d29f4e92e9e74b9ebf11a3473d039258ef246430aa44006de69cce3942be19e8ecdb55d360087790faa8563b94e14ed7b777bfece5d640d077d5026101a9a86db0fa521ba484e4e1ce8514d3c608a1ef4bace5a15d1⟩,
  ⟨40231, 41611, 0x5145a8a254506a27d513ca89ad449aa2475121a88c5445ea2295111a884d440ea1fb50f6a878d438aa1c350dba86b54356a1a550c6a861d42faa17550a9a8505426aa12f5094a846d4222a10f5085a841541faa0f35078a839541bea0db506ca8325417aa0b7505aa82ad413aa099503ca81d540c2a05b502ba813d407ea0395019a8085401aa0014ffaa7fad3fca9fdf4fe3a7f053f669faf4fd1a7e553f229f8f4fc4a7df53eee9f734fb6a7d853ea69f434f9da7cdd3e5e9f234f82a7bed3df29ef54f5fa7af53d669ea14f4aa7a3d3d0e9e814f37a797d3ca69e514f23a78ed3c669e2d4f13a788d3c2e9e0b4ef8a77b53bd69de74ee1a76a53b4a9d9f4ecba75853ab69d554e9ea74c53a5a9d27, 0x23c56bf799a2d94f191873be5c8b36b79a5a43b2b3c26f06724a0f28ea90035a3b9a165ea2d91b27a2dd7eaed9089fbfc378f84d9a77661d43997defa4af1b173921b8028aac90c82041d265cb79038a3631770def72ac0b936d64c674c358189746308439caee66a0d4b73f473cd053d8ddb57837db228f64986d5d984c9234d5b947432d95d14f7d77a34bcb11f40bf66ddb497f4b120152f8b43074b61a43f093f93e5a28b158d7735e8f13bd62daa250dacbee72633d885e5e455e4997837da574981d9a93cda1966fcf6ab540353f28773c0a496c5ad3376f5baf75bfc78bb292e29017a8fc424534aa32adce2e736baf4ae23, 0xe1b13ca8a6fc3cef257bae4c9ea8807c4441962193b9b2fb1fdedc817b4ffe967db18628568c600fa19d5e495d5ce90f49a41866423c890bcf9c3d1704f70322b7728ff73e251c15b86573d0be45c290b0080f25f0623654e60c7864a82cf87caeaa645cad09d59535fe5c0ce3ee1062d37761b7c9416bb9da7b8cab8afaeb4f1cd39113e2686db0eb2ca44decab110896182ff6d3a9cf697a8b3e2433387d4d4bbb12f384afd11ff6565e44403caca834449920701de912d5b8b1e01d362c57ebfdfcf18d6c2ec2ceb596ed55bad9f77bbc305603e541e36214478ebc61f63e52ef4a9b8c842823a6328fb99cc04c781bbe7eb3ff⟩,
  ⟨41617, 42841, 0x53aca9d5d4e9aa7455396a9ca54e46a7155387a9bfd4deea6f15373a9b7d4daaa6cf5366a9b254d82a6bb535aa9aad4d32a6935348a99cd4cbaa6515325a99254c7aa6255306a980d4bf6a5f752f4a978d4bbea5dd52eca974d4b96a5c552e0a96a54b4ea5a352cea965d4b16a58552bba95b54ac2a55b52a9a950d4a76a5355295a94a54a22a4ff5279a93bd49daa4e1526aa93454996a4c55261a92e5495aa49b5249a91d548d2a463522ca915d489aa43b5213a908d4842a41d5207a8ffd47faa3f151f3a8f9547c2a3db51eaa8f1d476ea3af51d4a8e95473ea39751c3a8ded46f2a37351aaa8d454692a3315195a8c85463ea3095180a8bdd45aea2d15162a8aed4566a2af5154a8a6d452aa291, 0x75421f8743e87f6284e4fcae0308b43cd49d621a9a5dd6a3517dacf26392737b2ef6fb81d969e7629d7fa5cb02207229fa36c151b2558f3a10e6b29bc77944b8699e225e3cb1a8705b783c0261c67fe91950b682f3d71c7be69099b11ead40590fcac50f2e8ec5781866f8e0052082f289d179bade1f2c5a7800f5e549cd5fb5d63786462e6c3b97ba7edd7c45b41c5d2b5f4817b3b32ac9047ed7c0c4bb73436931129957ba5825effe1f40ccf882a4548e8c1f2989ca8a8f6475d876ccd0ffd27a700ce65631728546c90f9b7d42daa15d8a7830acbeb7c716b000e22623a112bb975fca122415d1ab0f2b1ac188db6c893b9d9e99, 0x7ecaf93e45ea4f5733292abe980bb6a627a3f941d9a9292879ffbc1c6768e68f2cc7e72a1fae112581d25f67c78a89b048ccc16416756ab8001adae8c5920d7ad9831859a0830ced8d0b9c25fa7c6b0f1df389dab0bb28edec31380a796a9720c27cc7fecc95fd4a3b60bee8cae72fca1eedd418e69bf5f9d6a4a7ca4a1debab78ae76468f4dfbacf34bf1abc71cb0099dbd2aa18ab2be9545b81743f30f342d4f1a25e598ec78f4c07757079fe24cff2819cec2b873bf70a2573654cf1132e30b8239e6c3e157faf32a7ed3c88c285a050eb186eb003eb01c02405505e6a2b712ced1f7ae798345bc3baffe5d96fe50d33954bc533⟩,
  ⟨42853, 44269, 0x5676ab3ad59ceace1566cab2f5595eacab5654ab2755926ac8b563fab18d58c2ac5b562bab13d588aac39561bab09d5836ac155604aaff557f6abf555f8aaf7557aeabd355e2aaf055776abb955d7aae9d573aab8955b9aadc556b6ab4d558caac45561aab0b5583aac155602aaef5574aab25558aaabf5555aaa55551aaa835540aa9c554d6aa5d552caa95d549aaa47551daa8e5546aaa17550aaa7f553d6a9df54ecaa7055376a9b154d1aa64d5316a98754c2aa5fd5286a939549baa4c55236a9135483aa3f551caa8d75463aa305516aa8a9544baa23d50faa86d542faa1555076a8375415aa0a5503aa80b5402a9fed4fdaa7e353eba9f454f92a7bf53dca9ec54f56a79553c9a9dbd4ed6a765, 0x1a29cc7dc052cb259803bfe304efc06f6378b82b94d315b3c26e571b4aafdfb6a3447e8a658b7579f341966ec439ae7d53d2aed1277e5165c90c23311de83d2235f34717518379813289fe2103e7ab6e5f34c6638945c4e9b7614603a1c71db1f244c424aaa8f27aabb32c94a62a9b9801154e269404a7a5d85cc230414a9c6f0ca760f776a89396764366cef2ae5f8d7b6d38c236cfee2eac31ca0079ae5328c2a848710f1c72317c2a668f395d6fb3b07c90757630bd8640c424cb47ed9ffda94da2e35fc51b1751e1202db5997632a7e65df689e17b7113a5de807009c6273c0c270ddcf7297065e4a864cc73eedf3c2ee687eb756f, 0x10ed3c6aaacbefd506313fe3ae5b79f8a7d4fe73b9ae4e94ce23d6b6cac3d28837530bbfaeca9a7fdcef95d5cbfe923a6613c268a1cc5bd98f8145e40be5c69abee89147524e1d0bc6b9c92d5c3d412c81496e2e3e09f77c865d1787e197ff1935dc0fbd6f8c26ce03466a2df141700670569792ca83394f3149ab02a2855a8eea4f7b9cc044deae52b14c923bda65582c8a838def3717fffb2d84dbb2bfd3f9731e6835f1c2368b55a5d8b516463472f8605669f5297ad5bfa975bcb379e3634456508291006c1d0c682d4bca48c887575f7991f888fb4dbe76f10955cae79eec3ad00f56babdb0b683706cc7dad3bf7974fa00dc8ba6⟩,
  ⟨44273, 45697, 0x5940ac9ed64dab2695931ac96d6492b23f5916ac87d642ab2135900ac7d563e2b1e558eeac74d637eb1b958d9ac6a562feb17958b9ac59562b6b14d58a0ac4c5623eb11d588cac445620eb105587dac3b561d2b0e15867ac32d617eb0b15846ac21d60fab07b5834ac14d60a2b04b5823ac105607eb01b580aac0155ffaafd557e7abeed5f6eafab57d1abe7d5f32af8b57bfabdd55edaaf5d57ababd3d5e86af335795abc9d5e26af09577eabbd55dd2aee55771abb455d8aaeb95753aba755d36ae8f5745ab9c55cd6ae675730ab9655c9eae4d5724ab8ad5c46ae135702ab7fd5bf2adf556f9ab79d5bb6add556e8ab72d5b86ada556d0ab6055acaad5f56aeab54d5a8aad3f5682ab3e559eeacf1, 0x5da16c8010506ba7bfc4e438743781434a974808eb6b9041fe16c8efb189cf2c35d1259615858012f565f7d4702f5b3c382022a3ba6eaaa80261589a3895f491bf8c3467be207c4d37ba3cf1bab21173e1342994aa2c1851063e5831df09623eea60dc58a49db8546591a88ab6cae9fd731a09cb469b1daded87bf7714346cf67164276208831a800f3106af81f56b45fed5b0b81e172160a48c237698735dab80a7182556fa75412a0724f7ba944e480a3dbd686469d9fcfa18a872376b4ebebafe4c38029e44028319101cde41bdbd0e0da337588b5861c1efad662d35376afabab2b57c79a58dee4f7ddc29f90c48fde4b6e74d84007, 0x639ee6dc30785685e7992211828301a10947cc5e331e13641b26a8669cac1e68175ea6f918bd1bd707caeef94bfb23acade155ed2d326c73cf743ade82d68ccb5783a108f55f1f2c8494342394d611c5662bb9df97cdfbb303a5823a39401c25f12eec8cd3038beb869b095644f3dc7b129ab51e0539554966f36b84c718a141b6a25902d8dfb88561ebfa28a3f2daf2f3091686d4e47f0a88047047eea7d00e4ee160b2e9ebf0630d03a0de2b0ed54921f2932fcef9e826d0ef443a02508b4c6f31ce72433a539363ee0abe774c755c8c2cd5c8b066909f65516b6a8fcf3577fe3eff2ee86d32b2279ef88c47c440de696e410167b150⟩,
  ⟨45707, 47143, 0x5c13ae0857032b8135c07ae01d6feab7ef5be9adf456f96b7c15bd4ade556f22b76d5baaadd1d6e6ab7295b8eadc4d6e1ab7055b77adbb56dc6b6e15b6dadb5d6d66b6b15b52ada7d6d36b6875b41ad9bd6cc6b65f5b2cad95d6c8eb6395b19ad8bd6c52b61b5b04ad7fd6bfab5ed5af3ad77d6baab5bb5ad7ad6ad6b46b5995ac6ad61d6af2b5735ab7ad5a56aceb54b5a9fad4b56a1eb50d5a80ad3dd69cab4e35a6ead31d6982b4bf5a5aad275692ab48b5a3bad1ad68ceb4655a2dad1256886b43d5a1aad05d6826b40d5a05acfe567dab3e359f0acf2d678ab3a559cdace4d670eb38159beacddd668ab33f5996acc9d663ab3115984acc0d65feb2fd597cacb4d658eb2c3595eacadd6552b28b, 0x1465c7b04f59b0ddbda73f842db89aa256eb620b9932935e845057f3dd722e6bb8e375b1c9a0c8da6801fabccaec14c38dfbf7fed88530dc8b150caedd0fea19ec1dc843e563c23706ea5ad52483480d47a5e0d7f6ea8fb332290dea89267ad57bb3d2edd97190954e064327ba1372609a007c1e29fdec4291adbdb21a922b9ec4ea02cc3a3c31b60b77a5d26d914d4f0133fe3c2916b29b58d2bc110d8b7ffca7964978adaa44b51965221c3d97a3d71530abdfb519c4fe3312fbf079e0ab9145c3dbfd149848674a38ea09be4b243906ec4e504ee222a4f25581b6c00cf3af5a30da218e97c3b4066b839aa9ddf0488f4a8dd94df055cb9, 0x5233224783feafe78aec238d518c12060c4f697d9c553306f715eed51acdf4b4bc71c096f17b07d359829a52508990ed273a4abfcc917dc18583d82f65cdc67a26ddbc406cfa2b292891a00e2749195c1c35bd77c157586167b2e228a61b6519dd49baf7495db7c4a0d145946a46c5f5ee37c6b3b4eba3de35e3ab09bd4e0e75992428c947af28b072636710f4a1658c9e3f7444c4727bfff6991a6668c4864ea6a48a921d3e334623220871cfa2c5a4240bf107380e3130dc70650d37d9394fd3abcead0672faabf9b5107412f877bd1f8bea15f8be577edce04504e873ad4e2d383813d6f6c7357363b323eb6d4d9c0992e1d1fd26c83b⟩,
  ⟨47147, 48527, 0x5ec7af62d7ae2bd6b5eb3af5857abebd595ea7af5057a6abd1d5e8caf45d7a1abcff5e79af38579aabcd15e5caf2dd7956bc995e47af20d78eebc6f5e2eaf1157882bc3b5e19af08d783abc035dfcaefdd77dabbdb5de7aef257762bb9d5dcbaee4576dabb695db0aed6d769ebb4b5da1aecf5765abb275d8faec2575fabaf15d71aeb757596bac15d5faead5755ebaa35d50ae9fd74faba795d32ae98574beba555d29ae9057456ba295d12ae85d741aba075cfcae7bd73ceb9dd5ce8ae72d736eb9ad5cd3ae6857332b9935cc6ae6257306b9635ca8ae51d7276b9395c97ae4757236b9155c81ae3e571eeb8eb5c6aae335718eb8c15c5eae2dd715eb8a55c49ae21570eab8675c2aae0e5705ab82b, 0x39c1a4d3d15f76a213b557a0484a27b215ff0bed1af569aa69a3dae7f237bc16647482ca1e96e4b3f7d8d308365d9a6ecee4dcc941bdb2a95cefb6851636ecbaf95e388885e261df2d619ba5da8e6b845110ffb90395baa101e718b651a4cdb8443aeec8cc116777fd15998b6356e4c6cb3590f5c22d69b029d6ae660ebb2d5ada4ccc43112c8ff24e8144d2e5aa134b5e05d99af8c1e12fc8cacdc107916a265a053af7e3f3737cf95c41094330d6cacc178975d3030178668d5c55a203fea4b9fabb6abfb4bfbf3415ef71414e7979dc1a4be13c6ef193fceb961203b8cb55f9227c782cf0c815fc02336ba5774743b5d6c2a0b8b13693e3, 0x909e4a6df26e33defd23157af5063817ead06e17157aba20a88a1a6d45ae652c74a324964ec1bcadf69c6271820c5b3c88c12e98611aab4c2ef341426435814b3827d8beba36d8243d4a5e17c3f635a915ba8ef40f95e16374b9e8e1aa45bca1c3fcfe3b2e96a3c7faaf59ab7a62b44ff288ebc3fb689843d804fe7d21d1e9ccdb3051c7abe97a76534eccbd265f1c7987da2f019320c4c70c259b87c090f61fdc97e137d2b08236ae9e004a3c403be13dcca0fcce3746f0bd6db4d93530570124f2e62a9a6cb13071ab3e0032acd2341e0f5d57c00ff9512c37126d2eb8230cf4bcf3915082df2836f19a5849ab4af909dbc54cbd5aa895c⟩,
  ⟨48533, 49853, 0x615eb0acd854ec29f6149b0a3d8512c27d613db09dd84bac2536126b092d847ec22f6110b0845840ac20360ffb079d83c2c1db60e6b070d837ac19760c6b062d8302c17b60bcb05cd82b6c14960a2b04dd8266c12b608cb04558212c1036080b03c581dec0d9606bb034d8176c0b56059b026d8122c07f603eb01b580cac047601db00dd8062c02f6014b00658026c0116002affcd7fc6bfe15feeaff557f9ebfb95fd6afe857f26bf8d5fc4afe1d7ef6bf715fb5afd7d7ebabf4d5f9cafccd7e16bef95f79afb9d7dcabedb5f6cafb3d7d6ebeb55f58afaa57d3ebe935f46afa2d7cfebe795f3aaf9bd7cbabe5b5f13af8957c42be155f04af81d7bdebdeb5ef1af7457b9abdbb5ed9af6757b36bd95, 0x8405d3ebffd0f3041c04b0033b789f100e3a40929cd46b373c5726bccf01fc329fcd9c364a4f1b7a81c582a1b5c67cb474fbba880edbf366ec7c2cf8382e390a57b1c0b47edd6e5d8a94bf6da8fa48f02e248e70ec7df6d09cc50a728f558381d0a3ff9b12adee0bcee04ea19be04b2e3636d1f24b3abad04b45b523edd81d21485e912b821efb6eda5386ef886abda06c3ec0c2729f993d88f4e20426eefe717d66de832cb8218b2153fc479dab8193997d595356bf43b0910d3ca8b380cb3da7eaf26eb61f9a0a80c16d2fed679d5a9d96ba90509a4a36ac30ca907db552e5eb43c19e7c3dc108fcae9d76767b48d03a49c68267cb5f875e5, 0x3a995c621cbe06b1be3406d77727dd106e5b59a9becc10acc28b9737b067208d2ab9fe8509a75b95499a7d4f40c17c62a4a13655c2f681029c9705a057b1c55c721cdd115bb9e1fee320137eddc7ff6c7164743bf81ffe25f4baf85a2264d73fa1c561b50f958eabe6f39e1f04aa37eba1a1867c0d94fae541a7252a2e9a2ebd5337216f01d4a34488c44f1811e826f649d3839075912f1ca95c6ac7498d7628bb9850ec48c6c12f33306d8fe32ffd080d82c2b65d646b6b3c62518aadbafe2bdc7daf33f0cf59e3bdbda77084b8e4a2db6ba5c0c7437f3dea9d6aa223af3e8e25e6c256365b17feb4aa8aa7e3aef992a504bfc5b4badb7eb48⟩,
  ⟨49871, 51287, 0x642bb214d907ec8396414b209d903ac8116401b1ffd8ffac7f963f0b1f558f9ec7c163deb1eed8f4ac77f63bab1dcd8ecec76363abb1ce58e62c72d638db1c658e1ac7076378b1bad8dbac6cd6365b1ae58d66c6a96350b1a5d8d22c6856332b19658caac64f6320b18d58c46c61362fdb17bd8bb6c5d762e1b169d8b42c59f62cdb16558aeec57562b7b15ad8abec55162a3b15058a3ac51b6284b13dd89e2c4eb6269b133d8992c4bb625bb1295893ac4996248b121d88e6c46f6230b115d88aac4376219b10b5883ec40161f7b0fa587c6c3d361e8b0f2d878ec3bf61dab0eb5874ec39d61cab0e158706c37f61b8b0d9d86cac34f61a4b0d1d864ac3176189b0c45860ec301617fb0b8d85aac2cf, 0x11304d6792d73024cc2d184b45a6266bc1f3de7ec8801c2c0db0370b3ade455917618feb31630bac611b3d769745c759fb93fef399e7dfbaaf8ac07247841231e9164a7b0a19d5b72c81881311965caa03ca2b6e8ef510c380999e96cae095c619eb7e1f7cb5659cb736f5f699e670658a8860b5cc03d0b2f55725d6f3d3d4e1dcb60d1a27ee946934a3a1a2ff59799df411912078e0ccee8d4922273897076dc7c746b7cc2a4648b55869830b171937505e0385228092ff8faf6a8c9486e5da99e32b379a789bd81d48f477887bbe9f1e61f50ca5e304a75882038c66691959b1dbab90fcfc8e6d7bcc8d685ca5070fe137bdd6e5a35d3aaab2b, 0xdfa1a837bc5a6011c649d4041d298da9aa55ad08d286f7498ce81e3ed780700e0aedc4be98ff48bf47146998d24b53de24aad3ba5f148114d9dbb1a0cb70376929344fcab129670c08f9e50f6fba78bed5ddf40aeb8b5b8393bba8ff0f62349790930e8c5daa3304e3b91b2026df5be1c26b2dda349a007b52648fc51354a0265db6557adc41a14372d96bffd9e4c87b05d66233f49e0301bd8ec48ad0f2b0adf8e96232cb60ef1a793c162e857ebfd26e6164d5a7f8ab91000244ad96316617f52632bc945b8d14f55beef3a220a8bee51b5dc7e4c65d026f8163fd4a833b04e3904416fac8da428d9e64001a58c7679583929f42eefab83e⟩,
  ⟨51307, 52667, 0x66ddb367d9b2ecd9366c0b359d9ac6cd5b66abb35459a92cd3f669eb34c59a4acd1f668ab342599d2cce56668b329d9946cc9b6648b322d9912cc61662cb31359886cc416615b308d983acc196606b2ffd97d2cbdd65ebb2f5597a2cbc365dcb2ecd973ecb9965c3b2dc596cacb6365acb2d4d9676cb356594b2c5d9612cb056581b2bb595cacad96564b2b0d9576cab5654fb2a759526ca8d653fb29d594e6ca69652db29559496ca39651bb28959412ca076500b27ad93c6c9df64ecb272d937ec9b564d7b2675932ec98f64c4b25f592f2c96b64afb254d9282c93d649bb24bd923ec919648bb2445920ac8f96477b23b591cec8e3646eb236d91aac8cf645bb2285912ac8936447b22359102c86b, 0x22093ac57327734856251bad9e7472349a97ad82c20008595bd3f6f3bb0271246c8ff2b695ac16ee37ad0508b757dab318bfa6755652541bd69035e701451edf9aba7f413d014b4e80093da7b9444865b2bd972ce23eeba8dccbc13959d70c9a0a89ec03a07772a72a908c17ea6913bdc29f6d4b8a08cdea9f997f303817feb6da6f88e0a177c28ac0338e8557f643ed836eab0382fa19753817c775c75e2665996573221c4cafddb0b416e5c9459c9304524a1658ef0843a67d20778c02126ef44041f6f06422aaf9eba3cb9d4d528139516ac5dc320c023d608813f929fd523cd238ed69eedd85e211aea5df28c0a6e93a4520f46815f94f859d, 0x113563b59ecc8659c4667164f86b5988a89edead8e5c6f96d1bcbfa27145c13adbe40084a66b834793123f34acb20863f3e10ce0e51cc2f0915ae918dcce58617b5237849e0788318f9813d2767eade7761c1868f9d1602d72529d352041ebd0dc70a93701c54b8c740bde2e93dd117866211d8777401e5279666643ff574190f380bde681a01d5de2bf4ddca023e062e80ea70ccc01ac930b6d98327fc49498b0855b1c78081f8dbaac585513a118976a39adc3a832ce29a5c5f5f8f7ede43862ba924602e06872e2b0e552e81f75d85ee76b242084d91bacc68df09753a64b12a8ecbbaaa4b3661f1721e351ae1d563659463f906994a2963853⟩,
  ⟨52673, 54037, 0x698ab4bf5a5f6d2f16974b4b8da58ed2bf6959b4a9da546d29d6945b4a25a506d27f693cb4995a4c2d2596923b48eda46ad21f690bb4845a41ad1ff68f1b475da3aad1c368deb46c5a332d19568c3b4605a2fad17768b8b45ada2d2d15d68acb455da282d12f6896b445da206d0ff6873b4335a182d0bd6855b428da13ed0996842b4205a0ded0696827b412da07ad0336810b407da02ad01367fbb3fc59fdecfd167e6b3f159f6acfb367d4b3e759f36cf8967beb3de59edacf6567b0b3d7d9eaacf4d679db3cdd9e32cf0b6783b3bd59ddacee76771b3b759daecec9675bb3a9d9d4ace996749b3a3d9cface7b6732b39459c9ace476717b38859c2ace0b66feb37dd9be2cde766f2b37659ba6cdc1, 0x408e294620184cb17042f0ae0c569f52ba292dbd814cd497e9fc31c9025df461985834273613b7b7185cb339813257fcddcc16fcbdab2c522a72699dbecd2c1924d936649df58eb61e4871864e54c174e7455fea554463ba7a2b319a5c18348acb6b92b9b5c4fbda9e7fb1393a1b8d6e7b7dea0aba79760f590d2d069474c9e76606a9082d58a36c99a43ca2d32a141f614206a1a6347f5b1e340203d9a610c1691340a710ede1432f3a8257bf46bce8394b9284d6446cffad4e98d878db20781b619051e6cd4c87614643c565da69ba7876da3f40db42880c77561c0a7ea5fe6c0aa00cbe7d20ddbf0a4844e860ea9cc42ddac399cc5b34aa4219b, 0x1d25df9a2d9de14fc281303af7ac062a1411a4f156acbf8b4fedb8409c3676fb85cfb2642b08903159c5a9ece5d131c24d1b0a486b501a73003e9c8b9327a501ea30c1c831efc8b3e629de6174ccc7e07ccd43c34360f09722841bbd3f15011312b4da439044fe7b9b9c6dbb3a977483844fa0a0dabcecca5312bb13b84ce1b56db634762b208607fe19c003f6fccba4f30b3a16c28b3bb9e28471e3be76839e953f12ad98771c19a83a085d3c8190d084d6fc86c852deefc3167db714d318d0e2f7e6ed812a327b170ef1f1da241d7a4ca094ec531c756d73303fe10d47f114885cbd6e0d1d68e94f53b0ff34871da5c8e608b5f69ef8b01f0a5c5⟩,
  ⟨54049, 55487, 0x6c5fb62b5b142d8916c47b61cdb0ced8556c26b60ddb05ed82b6c14b6095b046d8116bfdb5f6dafa2d7cb6bdeb5ecdaf62d7ad6bd3b5e85af06d77b6bb5b5d5dae9ad7456b9fb5c9dae42d7156b88b5c2dae12d6ed6b70b5b65ad8ed6c36b5eb5abdad4ad69d6b43b5a15acf6d6616b2eb5955ac86d6316b16b583dac06d5fb6afab57bdabbed5c76ae0b56e5ab6ad5976ac8b562daaeed5676ab2b557daab2d5496a9bb54d5aa62d5236a8fb544daa1ad50b6a7cb53d5a9ced4e36a70b5375a98ad4b16a55b5295a92ad4936a46b5225a906d4816a34b518da8bed4596a25b50eda866d42f6a13b5055a81ed40569feb4fada792d3b169d2b4e5da726d38769bdb4dd5a6d2d35569a5b4d0da656d321, 0x7070cfe00a357cd70d8a1be2a51bc6fc19910cf438ddac8177e348c3b3532c51fb088416440d8b4e1dc2380284b35b7414ca65fc4ebc440bae4c4e7d8e96b12981e97efb32b9e739adb093e4c2eb1c64a1e01067903cc3b18fc77f89b51636b54cd90c7967bd81407fbee0138f00ca8b880c41babaaac150741b112b5f343d2e265db12ec467cdeed64711792529d847946de05297c3ea5de19ad8f2bbbfd1dfe38af86da9ddf619d66c22cc8f69b457555c440231710534ee12ef90885e397775d2db817ec96d996e97c254c156b699e694814b30c3af391a6f724ef03b82f0d8a80b1d975e807bcaaac933fe40e5849af25bed44699ea9e529e11f, 0x5f21eb8ceb2152644e88368391c772afd548bb29e7a2f43085dfe6669c4e0a37ecaab4b4a95edf19c263ae437c70db55478c1e90fd497ceec2ca774ffb674f7263a2c0f81b3ca9c087e30ca55b08522661be42cef0e07b137e794683fb4e0cada2b359d18eaa9b7a0f757549ca8634439793ffbd7c48fd5e4b6f1b77f23a1d044f258c5d4d29a9b489271714433f1f44c0b6e5506bb0082bfe63d533b8cdc1ae2a51a2147392b4648cd3edfe9932537694d93b276d5f7c50cebe7981213a8f96781a186a93d1853f02a74a21456f7307613bc2721c193f9f7d0b2321c2af3697da65abc8e751e7bdc6d95eaab88bd868983f71fa5a15be9add87542d⟩,
  ⟨55501, 56809, 0x6ef4b779dbb9eddcb6ee2b76fdbb56dda16ecdb7625bb0edd7d6eb7b75a5babedd576ea9b74e5ba6add236e8bb7455ba1edcf96e6fb7355b9a6dccf6e63b72f5b96edcb56e54b727db93adc996e49b7215b8f6dc756e37b7185b8a2dc496e1fb70e5b862dc276e06b6fddb7d6dbcd6de5b6f1db772dbaf6dd6b6e45b71edb856db9b6dadb6cedb556da1b6cedb662db256d91b6c75b62edb116d7ab6ba5b5cedac96d61b6af5b566da9f6d46b69f5b4f6da776d38b697db4bada596d28b68fdb452da236d0eb6855b41eda0b6d04b6815b3fed9f76cf8b67adb3a6d9b56cd4b6695b33ed9916cc5b6605b2f2d9736cb7b65b5b2aed9516ca7b6515b286d9396c99b6495b236d8fb6c7ab63a5b1aed8cd, 0xb0ea142d60a5357a4a9e61477f9df146344b839cf03b88a12d3b6bb8ae0854eb6c30bbd3b82c1442f2e558ff45a666e43c152aa0eebef58b9c428288ecc33ae81fd0838f9ccd1dcce9146cb27fea551e5a2c09e21e252b722c5347335b92c6a0ea0a229b80fc59fbcbb25f70bb2c402a395a907662937e26b93aa32fc019cd8499bf51c13600862480f495408103302b361d5a1723bd9d9472db1a92fb5e81c5584f872100b8ee03e33887f7fd0765e1a1aee1b1c8ac141e89efe929c850a4ae078bcd2495ea3434d6d882164b4ae3ff4b40898ce40fd4e085813de20ab854a314df1fff9e63a8a2bc2ae7bbde4919ebf26ba601cfb4f08b4559f1499, 0xc1cf950e61db3adbd6fe5fbc4a70b7d89c0382cab9830668bbbc5ec3714a2d4d83aacfcc8f6b07a8b3f1f3a27816315e1622203def432e3e4ad5d5a99355e61cad8990cfac8958562205a621044b84848ddfa851bdcf1208b812a87d82a63790ea094faf6226143afa66882b39c160e16e62e478206c12304c725df64e7419a10fd2a25cbf16ed9a4d86243fb7fa4f99834a2ceaacef03a9a818e57379e6e9a505f2bba92f9608e1d6af6ca48af6a8fafcc7265a4b28fe4eab78eaae1265c7ec9c0a18fd9c28c34968d82eb716a7e8007ba1fdccb8a7cda766d9180332eb7423edd328a697816be16f6263b9be2b2be94acb1507f426ee1028fd76e0⟩,
  ⟨56813, 58151, 0x7193b8c8dc622e2ff717eb8bcdc5b2e2d37166b8b25c582e2bb7157b8aadc53ae287713cb89d5c4b6e2577121b88f5c45ae22b710cb880dc3fae1f770f7b8795c3a2e1cb70e0b86fdc376e1b570d6b865dc312e18370bfb85ddc2e2e16d70b0b8565c29ee143709ab84c5c252e1257080b83e5c1e6e0e3706bb8355c172e0b7704fb8255c11ee07b7038b814dc08ae0357016b809dc03ae0177002b800dbfe6dff16feab7f1dbf86dfb76fdab7eadbf46df996fc3b7e15bee6df696fb3b7d6dbeaadf4b6f9eb7cddbe66df2b6f8fb7c4dbe12df016f7ab7bc5bdc6ded76f68b7b35bd4edea16f4eb7a5dbd06de7d6f3bb79b5bcc2de5b6f2cb793dbc9ade416f1eb78edbc52de196f05b77edbbeadded, 0xd4dd77b9650dc52ea72256a43023a142d7df69ae92088b92d0c4eef018d77b8c4d0e716b2e852d25dc751f8a3a8e690f4b29bd826a185032b8067a6eb767f9850cf27a19149e2b3964f65a345b86c200f1139f536bfee1932edad871397b1038a2214306228011b9201bf75bc9d632f7433a9dc0a55947583975ffdf8935fe780cfd4b8c1be8cf84b9970f23c945425e4fb183b4f16b794c7a697db0e726539e8b85cc33192df2bf3a2e5f2226bf5ad1a0f45ee299e02c6aa353ea2d2fbcc66d37f3bb5aec420994de281985df0f824e914de8a2a44e8b27319138dfdc5f6f50aa859484c09e881e7c8e6f53600a607e80d7760c43d081004a6255d027, 0x912f0fe52e94f22c52cecd3adca63e3f04450c39e4cfbd60ce8632e854a1cde64ee72e8a9a7edd45f227d2df46e790ccfe36f859652f583f87bf9eb35ff49d13debb1bd6ae4fa5073733908d6a545284c652a36e383184496c703785a64ece4a060b8e21c152463438ff820d53e55568a347a4e407484f395ecb99f40e8a9147759e83a88e55c4fd52b60015455423177c3baf511d8831c1d8bf027354db04aa87b987007db50833cd814d37a6c744ec3728ae6fefcf1cec58737db316960c27dd6b4261925dde1830dddce355929149187f28e523e4adb873e21b56ac1f6f1c292926cadb5b32841d5c920fb45cbc0c119aa38f64ec9cdb13248bef4⟩,
  ⟨58153, 59497, 0x7434ba145d09ee84b741eba0ddd066e831740dba065d01ee8077400b9fedcfe2e7e973efb9f75cfaee7cd73e2b9e45cf12e77f73b5b9d9dcec2e75573a9b9d25ce8ee73d7397b9c7dce2ee70d7382b9bcdcddee6e97371b9b55cd96e6c5735eb9addcd5ae6ab734ab9a3dcd1ae6837340b99d5ccdee663732bb994dcc7ee6397314b9885cc3ae61b730ab9845cc12e5cf72d2b968dcb26e58b72c2b95d5cadae56772abb952dca8ae53f729bb9495ca42e507727ab93adc9d2e4d37266b931dc96ae4af7254b923dc8e2e46d722ab914dc892e447721db90c5c856e423720cb905dc816e40171ffb8fedc7c2e3d171e4b8f15c73ee38371beb8dddc6eae36971b1b8d7dc6aee35171a6b8cedc672e329, 0x113422639c0d71cfeba87a567a44fa13943493df8cdd2b11732cf479af0cff1cb634eba4b178ff73bd8572b6fe65a940c3cc140cfdad4443901d1005d8c0d28828bdd842e0b7bccb8387cbba767edc5bb50a214a07514e791b32f9745c517934ff70ba4e90e58c821b9c075742fe282719a56463788edcdc5ab30b4dee8a42bde92eea6b53448ba83113c076c35692bc14613059fb9dddd1e00073830408d13b709e3b156513e63982594cd660094b73461d6bbcee622c682d7cf2ad3c2f5bc5491b461317c34a0d8195bae2363c950cb614b7a57a5fef67987c88342bf894434b6207e70742cf4270e802be410eaed7a16e1d600a0e1db05c1356e218ab, 0xb3ded56e203e418a5645f8447da6708cf263d118e6a6391cab511ea330eb56b6a6f9eabef413fa2cb5bd318197dbd16cde3b2beee36f543006ae1b1d5776066ef3c01aa8ae3c1229c2399b3f1171d46fe253ebc99b4c865b10097aeb666c8fa1461647e2084df7f55998956b959fdc6cd7b6bb4757e4f1ada8c36ea06ba3ef2e6d972ea0bbfbdeecba61908e6f9e207975bc9878930d136de7ffda173511140a193ff3a5eca6fce830901cd68af16047fbb37567470d570cabe4213ff310117af1388a85db86e43666be31da553e135d6d17751c0aa4cb943f14c36b8f961cad20f31c6e76106692dcd9532dc35864f5c51a6b8af928890439a9b0f972e⟩,
  ⟨59509, 60953, 0x770cbb83ddc12edfb76fbbb7d5dbe2ede576f1bb765dbaeedc576ddbb655db16ed7976b5bb595dab6ed5976aabb505da7aed377697bb47dda22ed07767abb3cdd9d2ece7766ebb35dd99eecc97661bb2fdd972ecad763dbb1bdd8d2ec5d7628bb135d852ec21760dbb02dd7faebed75efbaf55d782ebb775d8baeadd73aeb8575c0badbdd6c6eb6175adbacfdd672eb317584bac1dd602eaf57575bab95d5beeacb7563bab15d576eab97559baab5d512ea85753eba9c5d4daea5f7526ba90dd46aea2f750cba845d3dee9e774ebba6e5d342e99574c7ba60dd2f6e96974b1ba57dd2a2e94b749dba4cdd25ae917748aba43dd216e9037476ba3add1cae8e1746dba2f5d15ee8a97452ba24dd0f2e875, 0x16134465c60be4d7af8383f0355ce5f17dd081d629776cb994110d4fe5acddfd125f1ca031c8008ef836d8f7c407b9299af46b9df7d4a8d057c25ad662c9903f92d565c184dddf6d5b19d0d574344b96460e2975f069fda176049325f719477901a6705da0baef6a2b196679af697563d32344ce0cc5a5fef7f1401081847399da9d36307713c641c647a87ce778a9e2552ff329a42c1e5f4b992be5cad7183d3f36c2398e527772705245ce503df95c17caed49d1deb5f3fca4712fc50f8caee8e873a2a045308161bc871e7b6512846a1ca50006b2dc72aba3dfcca2e44283280ec3d52d501af104cd38bb3c912c4d00ba582e2201c003b9300ce44b2f7, 0x13d27b87417dad3bd69acaf91e75f0789973875ae88878b7106c8fdb5f7f5421e3db9a46e5bf0d1613fb80978b51bb96264cbc00a9a7715d081bad40a2afe9be8d616536c8216e5554582b84573d67b4fa4aad269200e37d4fb4d5cac389a7b3b8c6ab7e7797e9462f0eb30ac7cd5862a2c547e54fef5f0e9bfa2e7b1cbc41e4c30c0e24022d71d845d5f249b44b57619512f39e93f494cf3caf5547b1f1fd5e92680e727a31fa9c0c67b80db14542793736df8f06f03caec71755cc00b31941d7e1ad636849157d7c8fad6320a3cd2c9d46d5d1378e8844c10bbe0134fa8cb97e7e7a8f29267b15ea6e4f9553bcd525c056a574041a2b26af2e17578a958⟩,
  ⟨60961, 62473, 0x7a04bd00de7f6f3d779e8bcf05e75ef38f79c5bcddde6e6f36779afbcd6de6b2f341798cbcc2de60af2ff797cbcbbde5daf2db795fbcaf5e572f2b37958bca9de526f281793bbc9a5e4caf25f792bbc905e476f2337913bc88de43af21b7907bc825e3faf1ed78f3bc755e36ef1af78d2bc64de31af17b78babc555e27af1377890bc46de22af107787bbc3c5e1d2f0e3786cbc34de196f0c5785fbc2ede15af0a97851bc23de0f2f0777838bc1ade0cef04f7823bc10de06af02f7815bc07de03af0177800bbfa5dfc2efdb77e2bbf0ddf66efad77cfbbe6ddf2aef9377b8bbdaddec6ef4d77a2bbcbdde4eef1b7778bbb85ddbeeed57764bbb05dd56eea37740bb9eddce6ee677731bb93ddc92ee21, 0x1eccb59570daf995ad4e44aa3c85511a401a0579a9131541d712d38593609035aedc4441674fe9e2a4773bc04e45658040cebfb60b774d725585dad52d82a770d8935352f1cbd3ba72217bd1178d35a51ab47a6f0d7e58efcb973ea952ccd8262c6fad6600af0d40e3926380796929cb73ce298f5427bf159b4afc317ac4d1b2fd3e9f6ce5a11ff9fa1eeb3518dc1f9204583e3d218795fc3e75833ac41e9711cb3e05a27e6488c60c964b407625e35565d965e0562abfbf459f3edb36db0bfb2acaee483d70183617505606f409820d002b965310335854f35de355257a390f36a4397bd0f247129f33ba9ef982195cdd9e7b3ee12c288992d552d7afce73, 0xa12188357c48cde88c5a8caf6d279382199b1bb0c683f2cfe896dc78a88d710323386c06c53352203e00b156cf882c8b64afc723276830f58e658323c789c7c31e59e6f519964f791517a26f96ec532080504c59c0c63444bdd6c99b7187ac69d51b38a2f2fbe05f5911488f77300fad5cf967feb7700f56a88ace8293a58842e54fc06d6d4813612bcda0abf3166ca8d858055eb4804b864f006f55316ecd115a0c9409f209aa8f8089f87181f46c75506e769563513ca3f39046246b0d959f5eddc60e8db7f1b6bf9143f394440a13d32456ee5ac81aa72aee0811b3d102135b95a4cd02e5d1f4837685b5b68de0e46416a6ad13a8520aecdba208b86ba⟩,
  ⟨62477, 63809, 0x7ca0be4edf26ef9317c92be475f222f8ff7c7cbe3bdf1cef8dd7c6bbe345f196f8c97c5bbe2cdf156f8a17c4fbe235f102f87b7c3bbe1c5f0def8657c31be165f08ef8357c16be09df042f80b7c02bdffdefe2f7eb7bf3bdf4def9ef7bd7bddbdec5ef4af79f7bcebde45ef0ef7817bbcbddcdeed2f7637baabdd45ee9ef7437b98bdcb5ee1ef7097b75bdb7dedbaf6cb7b56bda6ded2ef6897b3fbd9e5eccef6617b2dbd94dec6ef6357b06bd82dec0ef6057afdbd7e5ebb6f5d17ae7bd725eb6ef5b17accbd655eb1af5837ab5bd58deaa2f5477a9abd4a5ea42f5177a85bd40de9daf4df7a6dbd30de97af4af7a54bd28de932f48b7a42bd1fde8eaf4637a2abd12de88af42b7a12bd085e826f40d, 0x26031ddc5d0a0f9f426f577849183f5b3fdd92ba198e9e6c86704ecd9cdddfa28265517eea1a8d2bc8582792db1f5907a8510036fd51234ef2f32c4ee7f84ca2a4509fed43c10033f4e8e3b61fda96471d66e533e192de3b5b590d26840a87861682989b7c459463a364f1ed24d49c599d92098d3b62301642271ce97b8fd0638f8bc1f3445d6eeff8a7b92b4f021b7c7da26ecb4dbd892f9d321159be373912fab6db2bb0e1db6deb0781ffcfe67c6f161e788f01da5cdb3844900b2142830e36ae2ddc15c1a85233d98223fe737742bd328e2b7feab2318732d99f991e0966b42d1b1b92f9453340adbea8e0750b9ed4de1fccf9189bcfb421c355d1f9443, 0x19a4cd7a68b4b0f30c589ab39d106466dfd457c0bb00328b958be63e31569d109603d1d365a0dfd24a64a47af46582c4140826ccff27aa51e4a699d937c67bd6438cab880fd6192777e41f2356f9b1baf1addbc9667aba04ecc7c54bb74b3858c107a89a20eae7799cbcc185fc058cc5cb47a6789d09ec048dad3a5923c3ea653b92851977d0a2e36b3fb047e093cc177eec56dc7eb542691e9286e8ab4a2e9eded607a067796d82ca610b1bfee6fd492d8fe18e9011fc683bed5fbf9df6bca41b51027a9303a9c3414c0f4951b2bba2b2e3826b6b57d90a832d6d8c2658b8086075d9e19a5e1a4ca939c2f4f58396fcfc251e0df13f3f62993a790bb9d6cb1⟩,
  ⟨63823, 65357, 0x7fa6bfd25fe5eff2b7f8ebfc35fe0efef57f79bfba5fdaefebd7f59bfa7dfd36fe957f49bfa3dfcf6fe757f34bf98dfcbefe577f26bf92dfc82fe2f7f13bf875fc12fe057f01bf7cdfbd6fde57ee4bf6ddfb52fd9f7eccbf65dfb0afd7b7eb7bf5b5facefd557ea8bf4c5fa56fd197e87bf435f9f6fceb7e66bf315f96afca77e4dbf25df92afc797e39bf1b5f8cafc617e2cbf13df886fc417e1bbf0a5f802fbf37df4bef8df78afbc37ddbbeec5f726fb8f7dbebedd5f69afb477d9fbecbdf65afb1b7d8bbec3df5dafae77d6fbeb65f57afabb7d55bea75f532fa977d3dbe9b5f4b6fa517d21be8fdf44afa217d09be835f40ef9fd7cf4be735f372f9a97cd1be675f2eef9717cb6be585f2bef94f, 0x2a2d828abe40a1ee2b5e70deeff589b7ee2ccd85af1857421175defb1b89c847fbf8de1caeec7c3b21e42c90868e6a6fa0e9e48d0f364be7afad985f4e4b4596ab1f21ac5ae1a5652ef182c7549d51b3dfc909c22d7df56e352ef58fc397e46da4348a4a1685ddbd2a45005f338dd99f8ed4622728b9cc954f724a8ef431712bcca7b87c5c59e9020e6fb1b9475a69cdf80632df7546966c4999556285a453ad3527e77f4bb0328d5e9c4da5838ff0c9ee9ef9634c4619c9bde5fe89d3f6da0d76651e7f041b46af808259b8524fe2f698ac5025e996522d0869e15eb1590f770689fa3a209a9347b45a2b4150b98de6b7d6545b395de931213abd61e3415a01, 0x1f80fafd29e59cb4bb8e0a699197ff62293ff2476907add6cebe6146df9613110a66a6c7fdcea7eff59b0023245ddd8e0b393844bb80792882a5eed49be114e625e5f76c062a67afcd202fc3f4c07dcdcee737e1e2e5a9e33a6aa282aae79f225f1575c4d9bc5448eaeaa559573769e6ee556a8a820cba6b594c9e4ddc461aca8bbd74ddefdd69c9fbc73f39ab04176c40bfee0b77faf6801ef2c114c8a0ab5f7ebd1c6f999e9a7ff3dcf8b6360f647c113c17da91530209cbeed38fd796ad94553926220b92fec3759d969f3fb888f1005031653a90ae7cf0b59f44946ddf16ca61bdd1438c6cf766b4f645fc4f91e2e0e586e301797b20168a86483cb54b76⟩,
  ⟨65371, 66791, 0x8273c132e097f04bd8259c12b6094304998246c122608f7045d8229c1116087304298210c106e0817040981fcc0fb607cb03e181edc0f36078703bb81d1c0e7e0733039181bfc0db606c7034f81a4c0d16067303378195c0c9e064302fd817ac0b7e057f02ad8147c0a0e04fb02798138c0966047b023b811bc08a6044702178109c07fe03f301f580f6c0726037f01bd80d5c0696033f018980c3c060602d7015980a5c04ee0267012f8096c049e02470111807ec03c601c300c38060c02de016b00b18055c0296014700978046c01e600e7006f8030c017600a30049801fc00ce005b002b800dc0056001f00078001c0005ffe2ffef7fecbff1dff52ffa77fcebfe3dff16ff857fbfbfdc5fecaff5b, 0x2b7100bf276be9649666084b20f9a82237c9d73845fbeb49a00fd2a82e096e22d7c794abfd4e5e7df479e7938b1a3d43381045e94f5ec76c786f62a2bb0c690e29559058faee6e967e8e40f8a2927841f88a789522019aa3fdf8938e0e43a95a25e6a90d21d79d6d910bc4b3bfba9e508ff215668e739f2292efce22feac9a9e097c4342e653fb770e0df685b97f4e8c2d03e5fbac703c3012d60c4cffce87a8c7693c84aeb8bdb249d9f978352b3e2fcbc6f280d2fe2367f63e0d8e5ac69826743a234411c00537e58266798c730917679bdf2672d119c0208bf53da28d2bca05a8ff506676c4a7e637636a68cab4621828d2c3662d94e893c07bbdbb843a707, 0xba0bfef7f94d2e7e8163663b53adbdd5e5ec0aef575e9d20ca99709eccd5d5953d6b81e472a0bceb28434160adfda59f21ae892c462d823b4ecd0a80333d6d7cc6e2b3b07410d0ce7606b07c81fab2395e932ff0b6e44c72f5de5f1f3d36dbe61ec6c323250e7c183ed7ac0e03718b37063a0875bef017f5698bd143f602ab0c3abc09bacaeb6a5d0ae248619a2f5982bf4106255f9a61f78491cf8ccc27ac8fdcec219165fd6e874b7a282fe46d27e9e273546c16c57158314f7fd52c0d8a0e69d4b7c0089dcd79e37a5f87ec2e9ccf8e4ea6f3b869c9fd7c9b3b18dbb32e7e8ca865026e6cdf0d02cd17fb229e203e3b0d962fd16757f62086d53ad35b5dc5⟩,
  ⟨66797, 68141, 0x8516c2846141f0a0384fbc279e13b709d584e4c26de1333099384c5c25fe12f3097584b3c258e12bb095b84abc24f61267092b848dc2436120708f58475c237e11b308cd8463c2306116708af8456c229e113b08958445c21f610e7085f8421c20be104708178408c20160ff707f983f7c1f9e0fb707d183e5c1f0e0f6f07ab83d2c1e860f33079583bec1dde0ed3076583b1c1d760ea7075183a3c1cfe0e5307158387c1c2e0dd706d98364c1b1e0d7b06af834fc1a4e0d23068d8345c19d60ce7066d8330c19560ca306458321c18e60c63061f8303c18060beb05f182f4c178e0bb305cd82ddc16860b3b058f82c2c160e0aff057382b5c159e0a930543829ec14be0a4b0523828cc141609f304ed, 0x2894eb21c131093b7ff56255b3bd5e25db2a9db38d48ca4dd45979ccf4b3d1f603422731375dd61cf5af8fb341c6509a6e615b0a2772ddd5ecfb017ca078da75f91a9348de11d70109dc421e570285ad12b61e109da235154b1a2bed058e24f24791aaf0b808061d49204ba5ccc4493ddda573a3452371551918aed1b558f82aa96e4ac4d0fbbb1bcc9ac36ca7f69cf8eb5a9480ae7e4cc84dd49f5c3965b548ceb1eec94c1421d0c249599d86b49f4b1c9327ae7c33789bb36f557d5dffced4d30b345e0a36bd67095c349446f51716386a2094dd90919fd0ffe8b6443a71007eeb7158e1723e56716db5525945a27dfad1cb351cd940ad98cb290e4439a86965, 0x5ba943931dc5cd016b2194fab22e323e12f91c492644e90ae497a3b1e2b7025e34a7fc570e9db9eed4d72bdbc7fbb6f0fb018f374dff797c2216fc5ffd0c140ce97c8e8168e647f106c04b7ada92a8e5eb3549c7bbf40364b805b94b645911416faff3915ee7cab1af8a219456937ef0bba904eef1bd39b55eaf657c1203a2e79c56109902b2de912184c71306cc8d4bd1798ee1d0a821b16cac5c3b2affb82b05341967b469f548667410919e2273b5aea3ba8fa93bd49c3e20aedfa6b47c53288d5c8acf5ac2546ac8cfcc9dce2d9dda4ac3bd81c9075ab82db9da43204f09acf6938b9253d9f07440dc9657b9c4545f11d1864973e8c67f6020ff7d1f0cdb4⟩,
  ⟨68147, 69709, 0x8826c41062077102d880ec40561fef0fd987dac3e8e1ef70f7987bac3dce1ed30f6187adc3d5e1ea30f3f879bc3cce1e370f198786c3c1e1e070efb876ec3b661d8b0ec18747c3a2e1d130e7f873bc39c61ccb0e538726c39261c8f0e2b870fc38761c2f0e0786ffc37d61ba30dcb86e2c369e1b4b0d9b86c9c36261b030d6386a9c34fe1a6b0d2d8693c348e1a430d1b8688c343e19ff0cd58669c3336196f0ca98651c327e191b0c878640c31e618d30c67862dc313e18970c3d8619c307e18330c0385fac2f9617af0bbf85ddc2ece17530b9b85cac2e2e17130b8385bec2de616c30b5f85adc2d56165f0b258589c2bfe15d30ad7855cc2ade154b0a8f8541c29ee14eb0a718537c292e14830a33, 0x278d956e7fc4076383c46680b1fda4cbc174594e47f9637f9ceb3dc3718d718c5b963321ecd1d7bb11b7ecb503fc2668178ed7baf5ae7d61b70800d58c96c338b8ed303a084e639c2df54160d12f33ba123f6b7ee56133cdd5980837fa6e2aba92d4c56df81846925b320cac5d07ec2c4b4186944f44280616047bd640e31237d2c713ac1ab7db61961b7b9242f889674c5e2198eae69e4c1d59bfb3a6a82b0c504ad39a5fa8b05095d7fa8d46148adee5acdd6b6ae32f77cdd1761500abe75896af115723e8fe2a4f4c43b215aacd3d460116a7a2bb75f5cda84a9d1c16d1a697b056d5fa0cec7e6747883b1a9a809a568c1967e800afd776dd89bfc67e5803ef3, 0x219c0a264312e53454bea594948522f13e58488baeb5dc0e000ae4576f7054accb95c7499f07a5a393974b834addd61eb684532be868665e1e319727735fad380b8625cc2d074c4371506635feacea2a45ec0a27a6fac4181c92937869444163278c80eda0a8cefcbddda889866904fc04cbed136a8d1d1cace369a2ef4083fb65dc783ab6c9ef615640b2924883c7cd8b36a97a4e941c9a97c3295560b4543adad5a873f5c19b8f3d5fbcf464210fd4a7174368b2d4ef1392c1e982d051bfe9df6f7c90ec75a32b07ca8e33b64e7b8689558ecba9b694eb8b5befae3160429d2bf87975258923fbed69955ea20889745bb3bf5a7d5f5ad79339eb8babd122a2728⟩,
  ⟨69737, 71089, 0x8ad8c56a62b3b15938abfc55be2ac715578aaac553e2a8b15438a9cc54b62a4f15258a8cc54262a0f15018a7ac53ae29bf14dd8a69c5316298314bb8a5cc529e2913147f8a38c51862893143d8a1ac507e281714078a00c4fbe27c713dd89edc4f3e277b13b789d6c4eae272b138989c0c4dae26cb135989abc4d46267713398999c4c9e263b1317897cc4bb625d712e58967c4ade256312a98952c4a662523127f8934c498624bb12558927c48fe247312378913c4896244312138906c47f623f711eb88f4c479623bf11d388dfc46ce235b11a388cbc460e22f3117388b8c45b622cf1147889ac44ae225311178885c43d621c710e1886bc4326218b10c3885ec42c6212710878841c420620d71069, 0x2634d0d4f176b74ab053c44110730e9d147dacc3a6658e1c5b22247e353dfc2a0dc04004ac2c03e1b3f2370fa0885fcbc4fda92a23d541e6ed1ef66bf19ca47757eafc09fab33bf352eab9c0217e324dc59f2aed2003b1b2cf67dfbc5b862f8fb8346e435206c41cbc1963c30aa80ec9e3eb8edd353db7398a7098bcbbd162d1559fec182ade465c8e21a20b6785892c62b36dd9468e90e09c504d51481273fcc7a8638acb3b0f44f12803963a2a773e3d2b49725aef25b25df7e968f9c7e911794e52c3497fa70cf4e6138a5725b39fd574d66d97b5fd1571e8b0148b4d18f8a9d66326974bd2b0ed2af3555597fbf0853de4209a675be1a10162bb04498b79b687, 0x47d63e7a4b03cb8c9872b7f59002d3c5bd84ee496c385b945150a983122eec42dd76695e753a9a552dcd6b85bff00d94e3fc0965f3fb15f9f3f4aedd53e710aec76a7ea21ad47870ec621e10c89bf5383e5133f05d0479fd8550f10e30c2073dcc085130e6be5e1b411d5e6d64df6779f183115b696776257bb3a9e7b6828b709953f1f4b321a08e7fe0ac7c7c6ec95b2eec38751e84d45b477606b80b6a847b80c04aa1a5c61e9b977583deae85f6efbbff0b06c1f334bb0dec015159d1762884ffd6a5120b7a7d8e23e8a792d44adf5c4c554a588aced2fea85fb3b605f904f44650d87d7904d3e8255adbdff8c4070d86754274087871069d5af4a6ab4ceb633⟩,
  ⟨71119, 72467, 0x8d89c6c3635df1ae58d5fc6aee355f1aa18d4ac6a4634f31a738d2fc6956349f1a4d8d1ec68ee344b1a238d0fc6876342719ed8cf4c679e33c319cb8cd6c669e334b199b8cccc6636331319758cb7c65ae32bf19538c9fc64e63267192f8c91c646e321719058c7ec63b631cb18db8c67c6326318f18bb8c5ac62a63147189d8c46c620630ff186d8c30c6146307b18278c10c607e303718138c06c5fde2fdf17df8be8c5eb62f5317918bc5c5dfe2efb17718bb3c5d3e2e7717378b98c5cbe2e3b17138b86c5c162df716f58b79c5b9e2dbb16db8b61c5afe2d7316b38b56c5aae2d4b16a18b4fc5a562cfb16778b2fc59762cb316518b22c59062c5316178b01c57fe2bf315f18af5c579e2bb315cf, 0x1b208cbb0db952175940d172f9eb98a060187d589b75f5b83610b409e8242cfb6ec4b1d136efa60cb4336789b535058de0c8128be4886c7fc0faa64386a2292bc5cdca1e828d01c17b1dbfaad544f69de711a583e31724ca1d4eb2f241bd4c124605a2d9ec0c42089b139fb56bf9ff141edb05a6aed456abeb81a568d8a5da46bfff19ae108540919de90fabafae453043e7e25c08997fcc153f66c11c30f712fc77b4f2364e192d48b57dda19f471c4ca72d79da42ddc48ba5ef17cb2960ea336f2529ef0ab491a4c06ce0ce12bb848fe36a71443cdfb53cf5069e098098a0a1e2a2462a98c910931f0028dc72eb83417b80691f6498be4464c2a7fa9c5f458e28c9, 0x89b9fb46eb363e1293f19ae5083df6c431f12bf75c21823833ae289ef7fc77fd8ade1e1d3980e1ecb03fdd2a542bfa8dbe16484d2c083c1ef5346b42090a91ff54cc537ce3a7d15f2c51797acc6507803dd69eabb8ead241c7ac51aeae02216f973c127f7e3b5b767dfb2a0a7f147bb0c40f3cbc4058ae03e92e49bbcb0523926346d6f18ca364371c0c440c1b03faf59d7b16669e6775b70bccb42be0bbfc946ac9bcf5ac9cf56335947c4c8538510994953aa10f7fbf207b4424e975bcf67fdf71d22d2146dcf490bc425d2f1f4d04a550accbac4cfbcfa684ff74af0efe5cb4e5a63042d1e809fe9e355e7f01bf81be82c86df10231caa8324fe18a7811b66a23⟩,
  ⟨72469, 73939, 0x9069c82ce4153209b904ac822e41072079903bc817e40b720379015c8076402f1fff8ffcc7fb63fc71fdd8fe8c7f3e3f931fb38fd5c7e963f1b1f898fc3c7df63eeb1f6f8fb1c7d663ea31f4b8f9cc7cce3e5b1f0b8f82c7bfe3de71eed8f6cc7b363d931eab8f51c7a663d271e918f43c79ce3cdf1e5d8f2bc792e3c7b1e2b8f0dc78563bcb1ddd8edac76b63b4f1da18ec1c75de3acf1d658ea9c753e3a9b1d3b8e9ac74c63a4b1d118e86c73fe39f31cf58e74c738e39b71ccf8e65c7316397b1cb98e59c729e394b1c9b8e3bc71c638bb1c3f8e1dc708e383b1c178e07c700e37fb1bf18df3c6f8637bf1bd58de4c6f1e37871baf8dd4c6e9637031b6f8db3c6d8e36ab1b378d98c6cb636431b15, 0x15196759b5cb436f5bb34d585707d1e5e9daa84f8499c4242b63000cf4641bc8c0a785953faae00ec92f16395fceb201caacefd94413681afb71fe3dc6c262fcf494a5ce07f46fa1f87c9a7cc4caf83782e8b742346aee5c83b55099c18dc7c61cdfa6c6002d703a2b65eda5dabc24c513fc8c7cf5c7bf3d110f64d38d15b765dfaec9616b4a34079873c4ce38be12f6f6df18747e07f51f73a2a70dfe0492f155a545faf6fd44ad4ac009ac64e1fb7952f16921a8f04bf2726f057e283348ffa288c9195c12401aba030977507b260aed326a04e22ccb2a7de7a67c671cbc55ccc85217919ffc08bdd6529ca7cc4b9a5fddd4f2934c77a569791f33ddd67a2066e10b, 0xee6fdbd0bbaa5b974c18bebfb28ad8bcd4fb564cb5419c73ecf0fc90e298a9ccc7f9d5de1e88b2868cecea59c45006c1037a447dba6533d96dec600d7517306293fb10578292051691c1518f3db0b71d59019efaa1787c64df9c8e7719dc1d9ff3ebe62670dabb8bba9793793c06b9ab2d09068f916c94cda980b2cea1c7aa15aec04548e058e5eeb09a0357ab4a89713761159a7e96cc9c4c53d5063684a13f6c405cff739e25c40d7f12057be3554775ef4ff0d4242756bdbb040a2a74cc513db3ff4263641d01022e5fe4442c13b210e97977ec51c14fa9d2e8f6b1c15bf02d5860607774336949876ead7dd49f3ab74b3f366c2581e50cbfcca046f8757297f9b⟩,
  ⟨73943, 75347, 0x9329c99264c83263b9315c98664c1b260592fac979e4bb725d792e8c972e4b9325b992d6c96864b3f259992c6c95f64acb254b92a3c94864a3b25159284c94164a0724cf925ec92d6496324ab924bc924649172487923cc91d648db2469922dc913e489724459216c906e482724099203c8fee47d723e991efc8f7647b323d391e5c8efe473b237f91b9c8dc646cb235b91a6c8d1e468323379191c8c7e4633230d9185c8be645cf22d59168c8b26456722ad9155c8a3e451b2289913dc89d644e322539126c891e447322359117c889e442321f790f5c878643b721d990eac8736438321b790d8c86be434b219f90c9c85d642e7216d90aec855e4287213f9095c84964243210f907ac83a641bf20d7, 0x1021ed6085fe1399935d5e8000388fba45e98529b378f604f4405f91c8fc8cfe3eaca2827e4a5133ee45c9609fc9d65be5bb6026d51e058b1641466f51658e84dc335cece2d8c6ab197ed2d89dd340d5493e3d4ccb2c911c19a7e1c942e90040755dfcb3a8943df2bb22e3859363a185a3ea01e70c917d7e3c6609bbde511fb7b317779f7eab517440b85ca4437f64bc9dd1dddd9fd28d0e7cb45d5ecdf2b4040dd6909fac6858fbe178e55404884cfcdc8a55714cd1006b27ea4eaedf05540e2b1ff7e653053ade0a00688f89cf7cb094779552b133a3cdfe9518afe2da899c66d5eadb5bf7e84730fe526ed91fc5d0972a5f5a251f759d9401e1ecf38a271eadb4f69, 0x6022115bef6b373fea14130a16a98eb80b89a98dd7ff168088b7467e47c609c7a5cd1d6da762a65dbe346752d34efe2573ba2fabdc2b1028765f30acf90221fe4985f9048a84080f3aa2811540a06c772cbb0ee4438ac1f8ac34a4fa3589fa44951397f65d5444f3a38e4ca0712cadef0e79170e374ca136151d674e13320b3a2e0951ff0db7a79eeeba6c4e6ea0dad8514d2ce530f4cff3b9e82592b84f22ee92409647d599014faf0a650bd1a9b563b6f29eb542bbe5113673348f9e85ba81f82b10548e7e1c05bf33d7e596892425c9ce9c3f952638598e1bebb46eec125cd1ceee07d22675943466e2867f67f8f4061994e20e493100a4f762346bde7b1f300053⟩,
  ⟨75353, 76819, 0x9609cb00657db2be995f1caf5657a32bbd95d6cae66570f2b8195bdcadae56d32b57959fcacee566b2b239588cabfe55fb2af99573cab7e55b72acd9563cab06556f2aaf954ccaa1e550b2a739531ca96e54a32a4f951bca8b6541f2a0194fdca79653c729dd94ecca74e538f29b594d7ca60e52ff297d94b9ca58652b7294794a1ca4ee5263292f9483ca3fe51c728e1946eca35e51ab28cf9465ca2fe514b28a1944dca22650d7285d9426ca0e6505b28159408ca02e500b27fd93fbc9f7e4fa727c993dec9eee4f6f27a993d1c9e7e4f17278593bcc9db64ec7276193adc9cfe4e7327339392c9c864e2b27139386c9c1e4e0326f79377c9b5e4d5b26a79347c9a2e4d13267f933ec99c64ccf2659, 0xb69805844559d544ee75b145deff7d2fb0705fdfc0b14cb6042f9bdc876028112f01b475f0f4f00b11a75d018c265f2a9dbc52495bf6a5569107a3899f711a5c758ad81240fdb79b6b2f0f8f3820d67a4a10e9de142649f1f1cf68e3c410c1da9d2f9d225c86221c161596b093027e0e8a183ab19033b773b95ccacea35907458cd3e6388b5d02138bd99aba471921847d07817a36743067bfa175b543ce7f032e2c46897e8384aa0c6540133232ac23976a81701f023b518650bbd26bd3b530ec762e28b942487ff0da5943d27eb51b7b92edb6ee682ae48abb565e99f04d7db096cd2c0336bcc64bff54266846d7c044b70f016e28022c359cf4fa374945172091579, 0x8449054b3edbf8a66c35b1f06d2d8a794cb86f36d09b3232d9e6ba6b2a4dd1e7affa7a5926c28d909228d4b88e141787938baebe2ec12d855e3779a0364345d2e67b2d2a1eef0de6f6f38bcea9b116059e8becdf3c123567c544e4ccbd91cf1ac8dcb769c609f81e61ac60d72b1978ff8aa845338413bd733ce2469875b9599ac8a208eb22549a8eb7fdcf8f9d95f72ee43700f9c4ee58f33a220eefd58b6d4727cd6b2337c292657056f98d32c355c698a2f2f90875991619f8c54071357f467c0957a14287231ac3df5138226ee697dd5eb744ebe2b545bd69aefe31f6c5f90d54d2c40e953e8692a33627ffe79a4946c2cac56f94ffa9b939c0921cd484c9799d489⟩,
  ⟨76829, 78193, 0x98b8cc5be62c7315d98abcc54e629b313b989ccc4a6622b30ff9875cc38661b330cf9860cc2de615f309f984ccc24660ff306d9834cc12e608b302b9813cc066601f2ff597f4cbf965faf2fcd97e0cbece5f5f2fa397cdcbe5e5f232f8f97c1cbde65eef2f7197adcbd3e5e932f359798cbcae5e2f2f139782cbc065df72ef59777cbbb65dcf2ed79768cbb265d8b2eb39758cba9e5d4b2e9f9743cb9de5cd72e699723cb9065c732e2f9713cb88e5c372e0b9702cb7ae5bbf2dd596e9cb73e5b9b2dc196ddcb6de5b6b2d9d96c8cb61e5ae72d6f96b0cb5565aa32d2d9692cb4665a1b2cf79678cb39659bf2cd99665cb2fe59472ca1964acb23e58ef2c719635cb14e58932c479617cb096583f2c1d, 0x7f86611877b366dd0c1adbaea14ca3ecc4b51de6228cb0be450840adc8e2d2e14213360c48b28e930a02bf438552077a4b829a481f7aecf3b7bbb641458593d229d17990a3b46e3d387c6df890903aa10b42b03b14f5a421544b1f6e0aba0326e328c4e92367fe5af21347758cdefdcb829ba385837b70d24758815813b7d573ab19a9fe448147e9fbeaed80b791a69bede0adf3789fa2f1f8706102563c0cb75cb921caa6224340531f4fe55bf7dcbab2b62958092ca632cc04c988db52f92160a399da2145a7071375f41d481be9f8878b0fa8f9f2145f7d73058719e3dc0167f039a7ef7759c446941e8d0ce389bde445e1142b1588a4dd2372755431222dc3aeb9c7, 0xff1e1fb87aca330c0e1452d42f54d12f201d4044de781bfaba6a828919dfe0cdbe98b6a6cd4b35c196d05c8880253a3a80392043edc446721f5fa9ba7a583c7bb5b1ee8787a0cc97a5e5786aa567150b4a63068c78156025e4572d087ecdb1ec21ff1f6b79ea136fb76626f8a9d1f72ae7d2e1c7edb7afc70d29933817e9a6a0012a90662720e7371e4d620ec36f8c1fd9a700756924a0dc3868622463f6df4775129649b1635e1f6a5554f6c6bb04d8b8cff32c693c62cb6bbd452aa63bdc369d08d1e2dd819e29b45a475bddefc353dc8ae5f0877979acb1b78cde086073537faf0c8b1bd019b51a73caaa3fab231409d0985efcfc1847cddedf313b1ef6aa42eb9ec⟩,
  ⟨78203, 79693, 0x9ba6cdd2e6e8f37359b94cdc466e1f370b9b82cdbf66df336f19b72cdb6e6d9336c79b5ecdac66d5736859b3ccd96e6c9336439b1fcd8ce6c4f36259b10cd84e6c0f35fd9afacd7a66bcb35d79ae6cd7166b6735af9ad4cd66e6b13357f9abecd5866ab335539aa6cd4de6a63352f9a95cd48e6a3b35079a7fcd3be69af34c39a5fcd2de691b34839a40cd17668a334479a1acd0b6685334279a0ecd026680b33f799f3ccf6667a733cd99e3ccf0e677b33bb99c8cce0666f3337399b4ccd8e667b33399999ccc7e661f3301997bccbc665d732e9996cccb36659732b59957ccab6654332979947cca0e64cf3265992dcc906643f320b9902cc7b663cf31e398eecc72e638b31b398d0cc666632b317b, 0x5769821210c152b2eb5e4f35c0a62000c8bea5b8c0da3d76e3a68c3f6f24f08053242aace557a2a2019a3858756fed390fd2cf1f9830293040d38cdf9cdcec334a0703d644009e32a767b34fe91ef9f97dde2e1279af6e4ca527917a6e4c9fe691317894be122409081d6a976e01a590b7df27b473912932b5221a511afe9e102bb799f424a65a901fe0a1c05251364fbc4435f9c42218879b84a536e042d031be998cc34cfefc61ddf0a34d215d76a1e9c273bfe71e79779fee7ae243beb1e7e2925b2804f5c3d7255dcd535ab03113f82308509be87c1f1c8212cc0a6dd9137801fd9932dac21f8fb7d0fe313d4bc72eab025f1b1c2a001fee4544ea99ce84c281d7367, 0x4e5424e34c7e7da44a5d3b549f126ee905e57a29e232999e4c8d542fed11bf3559a5efd67aceb309e1fc25a5287d0c522c33ce9dbc18dc75e1624716a9a1ad19a671064955d42abbac82cb5586ae38ccbb37f9b27fdda9eb82724d66d48461d66ff537d6eb19f2a4c7432d4922928b082809a3fecfe2390893da360009d8a17ea6bbf8fd7afcaf11cb06e306f5575f6ad7caba22147fbe3edfaa14a6c17e6e5aad818b1b2cff4cc118bf725b0566e49160b655264123ab287af358b53f5b5f622d60d9fb52a5f5aeaa709722fb48f51b9ecc61c3a9d873a10b861655f122c0ef3ecfd4bdde91f8d95cacd8184a9400e12ef6f8b2c73d3bc48ab3a44ddd661b740dce2113⟩,
  ⟨79697, 81071, 0x9e57cf266792f3c939e48cf21e78ff3c7b9e3ccf1d678d33c5d9e21cf0e6784b3c219e0dcf056781f3c0d9e00cef7e77a33bc19ddfceece77533ba39dcacee3e77173b899dbccedb676d73b619da4cecf6765f3b2b9d94cec96763f3b1d9d88cec2e75eb3af39d76ceb8e75b73ad79d5bceab675333a8f9d40ce9ae74d33a599d2bce906747f3a2d9d0bce80e73e339eb9cedce756739339bd9cdace67e732f39919cc3ce5ee72df39699cb3ce57672a3394f9c9fce4c6725b39279c8cce4567227390d9c77ce3ae719b38c79c59ce29e712b387f9c3ece1ce70d738659c2fce11e708738239c0fce076702338019bfdcdfd66fcf37e39bf0cdf566f9f37c99be2cdf0e6f7337a19bcccde366ea73751, 0x36bb5dae79ee941e0e1d0c14a10a6426e68939dbf3686d7f89605e2da0470930d7319b091485426659ffd7d4a51fea1f90f2be40eb8bf47467cafef5f29e51bbc31efe0de41af9b1c8e889e8f8c9368e2dccd714f11f63837365a2c38d41c2c1c71abe4debd04505be5fd1538760828fd9857ee323972caf37d24e8609bd836e450265fb09d6af19dbac1e1bbf5bb556a5513de57b6637ecba266a4fe0f25b0067c750c223c5bb213df723d3f9bb6923bc1896e49bf2127a9d0e6be9476f9b0f0b4994fadc242edf457d5e3c315a04d18a6a3d8755f211da3ad809fb28a6e54bdd480a00f700d08aee61c5208051212c2a1fce88c95a6d31ea933dbe82d50e786726c65735, 0x21af05077ff6692fce659d3e168b66f86eb10f0421b17c35b3099c06a39830c732ae748b7e15a5dfcd49b98e250b7ae5eb84eeca1bfb78459abd8794bb8d69c2f01748470405d682f4016f9479a60bc4c188ab0d03fa8148b6dd9719ecdc41f42ec37247ff178c0e369eb96b316616339b1e9f2dbb7d453682213b66d0cb271cf3463f61ca6771456530afbd13ddcad788903bbf6d44de29d84d082bcd5a173329228437054fffae196677ec9c9791d62188b2d7c566cbe7e1f2625302f8e783467b4eefaa7857e156614d23dbcb112b52f2d1023757760ba8a4bc75dcd18b53d3e6fe74d14f50e90805d37c4abf0a1144369c416e533dc8f9db093c7af21bec30916f308c⟩,
  ⟨81077, 82493, 0xa11ed08de84674227a112d087e843341f5a0ecd074e838b41b9a0d7d06b683474183a0bed059e82b74155a0a0d04f6826f412fa095d04a6823f4111a086d041e81f740f3a074d037681b740d1a04cd024e81074077a03ad01be80cb405da02cd015e80a74035a019d00be80434017a008d002e80133fff9ff6cffae7fb73fcd9fdecfede7f5f3f999fc3cfdb67ed33f619faacfd267e7f3f2b9f93cfc967e333f0d9f83cfc0e7de33eef9f72cfb767da73ecb9f50cfa6e7d2f3e919f47cfa2e7cfb3e779f36cf9967c6f3e319f0fcf8367c033df99eeecf76e7b9f3dc99ee2cf6fe7b673d9b9ec9cf6367b073d819eabcf5467a8f3d339e97cf4b67a3b3d159e85cf41679d73cdf9e66cf32679773cb5, 0x1e6945baa8c0eb57414e6d722c95b95aefab29cec187edc10a88e72753e9df8b840f55c07956c72a8fd15498dd8a1e47227e2b6ee2fbb146c197e8930bf68fd56e73d3da6eb869a779f055e3b0da12954c05c3726de42d03758368d318d4488b86be45da621d2cad95a3e15f00788e062ac704a16937821f30c5096a8473c4a4c4aa7b3bf7e91f87827728c3089f1ae624e1283136a74baefe2a5bedcb6e800808fa0ab1385314240afc0526cb05559db50ec746bd689c2377527b7dac15fd30f4b783bcf25dbfe3db43e37d9e9cf79529e0c62660c7f13ce4a089eeaf6d4aa6933b35d21e22c00c42a25041e80168b350677f48495b520c7f6de07e721246a704f1e680bed, 0x47271683f54f739bfec6be7b02d859f3f5f03563cc35537f2fcd4754a27a1c6f469c64e0135ae1fe97daf4573561ee1e17288403cb0ff75fb5479a5e5cc44108f5a715d628b29c6999625ef92d5275568582fae0f3649d3ae86a27bc08fa463c22857477be51b8a4299ad31332439b7c049ef0d47ce3b15e960192a6959384858cf94d8086ddc6cde7189a0d261f201a1430ff14c195dddb25684b8b1f53d4bec5f73f4ac93aa12e6ff99aec6a71e7140a8b05e92f2bce72995b6fe5d04121abbe172bccd03938acdc4eb7652096c77cdef6a4662bff9efce255bfbf7e8d7c98553649298f55140873120a3e03d315781f0b2520fc65fe5af1c10d7e0dd976c6de49a916f3⟩,
  ⟨82499, 84017, 0xa418d20ae9027480fa400d1f8e8fbb47d1a3e3d1efe8f6747a1a3ced1e468f074779a3b2d1d3e8e83473da398d1c668e0f4705a37ad1ba68d9f46c5a35cd1ade8d4b46a1a34cd1a368d0f467ba335d19a68ccb4651a314d18568c1f4603a2fcd17ce8bdb45e7a2efd17668b9f45c9a2e3d16f68b6f459da2c6d162e8adf4563a2a4d15168a874539a295d14868a3f451ba28ad144e8a0f4503a274d1306895b449da24ad1246890b447fa23bd11ce88cf444fa220d10ee886b4425a209d0fee87c343d7a1e5d0f268787439fa1cad0df686f7436fa1b4d0d8e86bb434ba1a3d0d1686534327a191d0c86861742e1a16dd0b26857742b5a158d0aa6853f428ba143d0a0684ff4275a131d098684974243, 0x11f0b7c11b6f7f472a54fd4383fd3a66b456a1d9df6d98203ae516c38c3a757ae4d78d66503320fba1b372a36097b34f9ed2c9f2879fb3e5f60bd5fb0382f4778202af085fc6875ce0ed6b4dff6192ec5fcf0e9575091a20827f84b338ceedb9a65cd82b01ac4dec348bb2e0bced200334908cc1ff6522026bc346c2457e597f5429a2063b2fafc430a7afc8240ff4489d94fa6a7f4f68bc8d7f2398a744c8b63da7c03a2cea0e5dec9734d570b7f65cc32eb913438d544fd8293e945a583272e80521179e81b2121ea94ec2b42fd6965de6812f6d95404b92775b17102b1af182243aef34604a982848847c01193700633f189bf365a96ff3b67e046c61bbefe3b4a078edd1, 0x10c87f183745523d3462f12445e22f5e9026ab4f6abee3f3622c3cd30b0123ba9f13393e1df29786bc11cf86c68e5d181d99119fc33f4aefb162cf32834d8b32827d0eabe0a8ea0e53af9741f59271ecc76352d4b406813ad4af0b9cf7e6f36114d3848697f836202a876c0edc74b102cf84e1480cf66d9a483979d643d003082da0ccd26694b1ac763a7154e88ec7e146feb45cf97506e7ca5e94e9530b9651aced7fb6c0389510cd74489dcdca9abe392b2a1b23ae859bb6ddcba3b6582c79a42315632e66a8d8d721e929273fe38e26fa190798ec8a241c7c1fe36ebc4bea22a4406f80e159ac9a88276cc0fe3fc79bdea033f6d1ac7e934e2a3cc852a1a070204fc361cb⟩,
  ⟨84047, 85469, 0xa6eed37369b974dc7a6dfd36d69b674da3a6c2d35e69ae74d71a6aad354e9a834d37a698d342e99ff4cfba67ad33b699cf4cdda668d333e99934ca7a64dd323699034c75a637d319698c74c5fa62cd311698734c2da611d307698234bffa5f9d2fc697cf4be1a5e9d2ede97634b87a5c2d2dee96f34b5ba5a5d2d2696734b33a58cd2c3e96034afba577d2ba695bb4ad9a569d2b0695674aada554d2a5e952b4a6da527d291e946b4a2ba514d2876942f4a13a500d27ce93df49e9a4f0d276e93ab49cfa4e2d26de936349a7a4d2d266692fb497ba4afd257692b34953a4a5d249e922f490fa482d23fe91fb48f3a473d237e91ab48d3a461d22be915348a3a44fd226690f34863a42ed216e90ab484f, 0xb09f213c416bf3ae9e3d4cd1e68b4057f549cb94262887c431bc9214641d0f35703f31bd875a18f95bbd652c6c47cfb68f932cb3d7b36befb9822971e6a746678c3c30878935511d80f0a01232b580cca3c85d2487357dce7360d67222acb4ddac0d0a6eeb73a159d0e7b97a60f1e8da9cbac19a93cba058bce5ff540e6f2df6cc4ba007fb3414f1a19a01f854bdca8a6dde8985db66d55354e0c37c41c0769fe9aa9fa4b3424d4c6330e9a27a523ec599efb01aaa9918b469ca784b62e376524c12b5654978d4a1a4f5afaf01f9bb60ab271f1e9d0276d43eed17b7c2dc8749b5cd5d7506ef1ab86a24625476e8768f80ee8d3e2ccdd194745ab224b25c6de3ea0090d9dcdb, 0x6170c3597cf8a9d95495b8cb5c3f86ded2b29db65dd1c135d6a28379e06dd8495537a564ad56bb3c063bbbda5be33632264fe2ac465054a254fcc03c3c8c85d6db93c31cafb31e94bbc0cf9309a12a094889aac7c24f8ccda3d89e979676d973d1dda2a4eec153babe4f5d310cfa3c4b703fad088d47a38ee061a9252578da8070000cbdeaaf6a8167bb834df54b7734dac9418c1f8a28c7332cb4fbd6f3a87f7ead074ff0a4fdeb4c7bda7f6dd5c6b0a5b1e38867b2a48e63a011d3ed140dbc7fb093f0cc89621a02adaa4be8a1687ce443c956fad72f9e07862f5438581ff9f8c833122fa19636b3dcbdccc7d830deb9309981851868465320162a03d1f80ef04a9426f60f⟩,
  ⟨85487, 86969, 0xa9dcd4ebea74f539ba9c8d4e3ea7175355a9a6d4d26a687533ba99ad4c76a5ff52f3a977d4b86a5af52c9a95fd4adea54b52a1a94ad4996a4c75247a91dd48cea45b5221a905d4816a40751eda8f2d476ea39b51c3a8ded46d6a3535197a8c6d45fea2eb516da8b1d4586a2ab5151a8a7d4516a2675127a88cd4456a227510fa87ed43dea1e350e9a871d437ea18350b9a85ad429ea147509ba848d41fea0f35073a832d4186a0bf5043a81ed40d6a01b500ba800d3fee9fdf4fe7a7d6d3eae9f2b4f8fa7c0d3d769eaf4f53a7a6d3d1e9e8b4f3ba79cd3c869e2b4ef7a772d3b569d9f4ec7a75dd3a969d474e9da745d3a1e9cf74e75a739d399e9cc34e5da724d390e9c5b4e1ba709d38369c134def, 0x64b3d0bae0dc4d1d5e44d19e2ba0f35721d48151c8085d615736f3b087f46118875f2372981db5fa5dd2c2583ef5db423c9671621d4026da5b21fc150f926a1d7d3f3e01fb7d6238cb4da81c0f94a6e55ecceee9e7a5c4c87defb6aba6cb58eb28fd140e9e1c55c725ee4e9d29b1ede8b04e2218ef15f9d73b379e32a92657850cfae298fa43beb44e8bf48eec7879ab61b1fec4b802d257baed64143a4083a9b3bbdee1d45aa78f8ad98177531a59614023f0ab268ddfe0ec397c1d4bbc5b42b7f92467e49251f40c448033a2f5251e084dca2d24c3bced04b07023091240e83daa2c16814dd0cec095bd637bd46e5ff483828ecbe73e6c99171e66094de935377bd2dfe574b, 0x5214130184807c40491da33f6c7d45b9ab616715b4ec3444aab4464bceffea6a7dad3ba0a9f93392b9e78d4b82e04d6281bf257ec658391e90df0a914f451bf21ec5c061cc71b9a07733d142f578751ebd2e71d4aede68e0f3e2c629b832d149fa6d58256b038bcb80943e1798dbfaf1a770029902620bb403e59bd1c5bbd6766bcc6ce4b219980aa3f219a34486683d02234d1b80033bd5c3bdcae82c7999ff95ca9ddb070e2263a79a5406ee4886ab0a79f95a10a035276f758e5f3f44f5019e267b7b97dc13a3daf693e98155c49636f0e69cf3193c70f576c34bb264e199f4744c3ae86284aa2546bfdb8f834a9329f9d9ff0f47e992608ccff819fab80abba4cb13210e8⟩,
  ⟨86981, 88493, 0xacd6d665eb32b598facb5d659eb2b7594dac9dd644eb2235907ac80d63b6b1c358c5ac61d62c6b15b589fac49d61c6b0d35841ac1ad6076b01f5805abf2d5f4eaf8f57c3abe0d5edeaf5357a5abccd5e5eaf0f577babb6d5d9eae9f5749aba2d5cf6ae5b5719ab81d5beeadeb56f1ab6bd5b1ead7f56bbab54d5a9ead2b5691ab45d5a0eacff5677ab30d596eacb3564fab26d591eac7b5625ab11d587eac0f5605ab00d57eeabeb55f3aaf1d5776abaf55d5aae1d56e6ab635593aac4d560eaafb556faab5d555eaa7f5529aa8dd5456aa235503aa7ed53c6a9db54d9aa6ad534ea96f54b5aa55d524ea91b548baa37d51b6a8bb5451aa27d510ea87f542baa0fd5026a80353fda9f2d4f8ea7a353c5, 0x36d9f3fca379d5a162627e56089c36448d6f1c443cc77a390f9aba7034f72f296d51f1b7560e8d81177489ae128d79d4ce4045ab827705e1ff573c67f00f7d95669fd194fa6e5e25744960ee23bc0e868e2e2a14fde24e650cbaeeb3638d3c1754f386849f537f5b0ca1fd5c874b3f1418e7d66b66ee79bced7a237681de26ad02f54591f1d90ea11b407437646cb485e551ca5344501d84814397b0de7b8b5c2ecf211ec4ab1bf734ce0dc17fd9ef23e70c23657794843e51f3447fbe33021bc8675a47904f775803421ca98b517c0719a965331049d17417d2e766b8f05ce55040dc4a6975ab0450e93cf11fa05a6baf2df83a3b0f07f1f33c60ac62ad68473cdbb0f7b09bf7, 0x343607e07ede25143ab8b107d33fdd7b309b8b669cd88f6313f781f11a8fa19ba490e89717a850a0c6db9487099c122ecb18e8298ce387c77e74b68a7ae97a34f10ea89af00a27f2bbeb1d556e79888d1c9b1069e14ac68c8cf0337c3763400882f32bd4c8d537572be8a3a7e87f71a4bb283bf8454b422d0d565381ca4f706103640ffdbcec259f6169ee0963b9ace92d766dbc72f63a0be974e720f5604b5d103be32aa2c2fb4be614447f1e5382b28e8399f328e4d9b60c75b51ec419927bef98310c4e450e62d367d8f9e5a58a46f40bf6e5227d223862ee8e4a623f0af7ab1d3cf7bd5ebb60e2a1a8073fe5b4c41c2e3ce8b9bdbc083befe9c2dcd25611fe42fa8dee9bbc⟩,
  ⟨88499, 89899, 0xaf95d7ca6be475f0baf7cd7bbebdd35eddaf6dd7b46bd8b5eb7af59d7a9ebd3f5e99af2cd7946bc8f5e45af1dd78e6bc6b5e21af0dd782ebc075dffaefed77debbbf5ddbaeecd76f6bb6f5db1aed7d76a6bb3b5d93aec2d75cebad35d63aeabd7526ba8b5d37ae98d74aeba4b5d1bae89d73c6b9cb5cd7ae66d72e6b96b5cadae4ad723eb9175c7dae3cd71ceb8cb5c41ae18d708eb83f5c19ae09d7036b7ff5bfbadf7d6fb6b7c35bdbade8d6ef6b7735bb1add5d6e96b7435b89adbbd6da6b6af5b47ada0d6cceb6535b23ad8ed6c56b6175af3ad78d6bb6b5d75ae7ad70d6b7eb5b35ad5ad61d6aaeb54b5a99ad48d69a6b4b75a57ad2ad6946b4975a43ad10d687eb41f5a0dacf1d672eb38359b3, 0x1f1372356c6775858d20153d20ea675dfc14602c9982d2872ce4e854645cdd8fe5b723d1bb838f5d239e103dbc1b204f4609dea3ebefa646f04549da0a6e69db026cfa86371d3b55229f9fa07acc24acf1c709ec005ac4a5686d1dfcd478918f46237addc9b83988d72d799570c1dd686e73b71d2a200fb9aeb9b876f2f507af2a999e54ed46b02e2c15e0259bdd965f7f90bbcfdc08282c9291f399aa83276e5e0fddf754b20a37d0de1ae425acab3c09a0b2a8c2e6a4f63905122d90d92afe0fc5d610b2a5357e004e84840a8d7575a8a14bcf311a869c1efcf84956541c5184415254b1ffdcefc86d8c7e3397cb19a30b313bfb255544ec9870035ba06deefb1358a8e56fcd7, 0x13602aefa8416cfb82af24781fccb7f9f9054531dd34bd41e6fbbf1b3b6db4cd2274345501a602e14b6ed16cd59c917f5366469aa8616e2f3e30c616093bea965a4a6b4105beadf27eeced6278e95923cafdcbed78ae5632c1c08979a2ad82b3c6315909fd2d3cb1b1871dc9b9bba7454f56f0d3fd5388e4e5214aab721fd6aec89554f7ccca6289a52460ae9eb46068abbe6545030494820cbe8d47399c3ec349d3758574dcb9c7fc5bc168de5e59f2476764bd5a37137dc3348e2ef731ee79033725827550fc53efd425deb24c6968a6e63a5a976fb7d8c4d3850a224958204538b3bee531abcbfff5dc4600cb7195f4c719372c038b17b8b99d987791d164822087a5f596538⟩,
  ⟨89909, 91331, 0xb261d92b6c94f64a1b24dd924ec8eb6471b235d9196c8bb643fb21cd90bec8376417b208d903ec80b6403b1fcd8fdec7e363dbb1ecd8f26c78f6399b1c5d8e06c6eb636db1b0d8d6ec6876333b192d8c7ec6376315b183d8bbec5bf62d9b168d8b1ec58b62b3b154d8a8ec4fb626bb12ad893ec4936237b11ad888ec42f6211b103d87eec3f361e7b0ebd86cec34b61a1b0cfd866ec31f6183b0b8d85a6c2cb6147b0a2d849ec2476121b08ed842ec20b6103b07bd83c6c19360b1b054d827ec12f6087b03fd81cec0d3605bb02bd8156c09f604bb01ed80cec04b600fb004d7feebfd35fd9afebd7f4ebf975fc5afd7d7e9ebf475fa1afcdd7e5ebf235f85afbfd7de6bed75f67afa9d7d0ebe7b5f35, 0xdedca9b4d52ead2174b59c1857b3f76169c53f6a0def6b51ddcb332d11762259d7cde9b0a2fdf00060127c7cb039ec0a9feb6eb77e0b6050b83a578475291c94cca2d2a2d1f87b657e0c65d7cbddb684b9ca4ef195d4b60c711ce0d73ed2b0993916395d97cb68eb598e17b83cbef590c836e84e55100915111e6c79dfd5f0b5f5bc808ac4ed7fc90253e2947265aebf9dbc2532c843e8e9650afd07c00b4e8775d6737da8bc8e9b26f0ff6ea8a5ae315bcaa943fe8212b166343d82f4725518e83ee58be10505a3a249f4d17a72764a84049b3c92777078ebdb44d68788f9306e03247a5d4f7dce44e0e7ed8769dd7c3f9d7eeecb31174c375e0fe2858fd5f880bf6a696ff14c7, 0x4249549894ea0e0ab6bd1f65ec40b5f4b9e45216af35a9d5e42e3320fb304fbb28f3b9e88a3a183bff08996bb87739322ac831073f0589241e8b2055e2d9c4b382efed53f8b890591f3258f22c6dc599b1f86e0abe9fcabe03c7afd762db078ad8158ffb3259e7d1f58d0a7dd79c60905033bf4b234e6633410e9008e59367a48487b5a9aab363cff5fe3009f3a4c9c1afca68a56315b640fd54b4ce2e1a283d6c54c5f1abeb2066522e543469804658fe2026c34e426afe200bf4284e2e07573dbf952b97430c87bc0f6e83adee805cd0bd372fbd3ebddb11614e6cf21b70744c99bc3e19fb763f359e5fbe4eb1c4d31d0ecee8fbb3a2b72393d6d4086852f4302da79056ba67f⟩,
  ⟨91367, 92753, 0xb528da906d4676a2db511da86ed42b6a0bb504da7fed3fb69f1b4f3da786d3bf69d3b4e7da6c6d34b6999b4cbda636d30f695bb4abda526d27f6933b496da4aed21f6903b47eda3c6d1df68e3b46fda376d1b368d1b465da316d18368bbb456da276d12f6889b436da16ed0a7684db424da10ed07b683bb415da076d0276811b406d9fe6cfdf67d7b3e7d9f2ecf6767adb3c9d9e26cf036769b3b1d9d76ce83673fb39cd9cd6ce5f6727b391d9c46ce0b66e1b36dd9b06cd7b66afb352d9a8ecd3f6699b342d99eeccdb6669b32ad98fecc6f662bb30cd97decbdf65e5b2e3d96fecb7365b5b2d9d9656cb136579b2b5d9596ca8f6543b2a0d94f6ca53651fb289d9416ca0364fbb27ad93b6c9d364e7, 0x6f43ec4b1dfcf691aa8ca15d91e10e78476697ffa972f9da333bf169dee4c344cdd3bd86ebb63f20538843312f43407b21ae5df26adb60aa0ec586d7636db5ad74b9fd641e0a38cb90498f50f630c8f04eb98832df1b3891e62b571f1edb6af2ebfe32344654ea677a16aca2adc7b236e0bceb070291fb3adb0e93b7d4f6e91dae5b94bba63d20e6c7ba6e22fc5e203ec10225242aaab420d10d2e7537e3b764e4550c58a536962d0b12ae246b3b828e327bd0369d85fb369cd51fa7d1137f6afb96bb7e78ef4c18086d8a891eb630f990377f58a865cfa5f5cb2419a149d82677df506e06fb8c9f962c4df9ea43ce9bae25fabe8fbbd586c9d280191f4b0b553ba9e0ea9686be5b, 0x51ba7fd03db71962b99be79ffdc27a7bcfa53ac776e89f4adf39d499fe7beb5e58a63d65a2766e93224e95a1a28139f9f6d2f2701a7048d231c430bb98d9bdf14cdfb1ed4d3b1da4724cdcae06b72ca2b31f409a1547119c45a5fd54bfeabca4692f1692538046bb3c135ec64e941f1dacf229734ae11e8aa4482ae3597f8b73ed49db6a969637f0336a4117de8dd83973a97f05770fca1e6c0f49b72ecc7cf623d93c65cc573f694cc0484eedf655b7ecbf2c69973f993aed91c96aa6e6bb8584314b1313b1206bad0a98b6b44d0400f9bd9fd62ebf95eee55adcf2ef3045cd300c3fc3b40874e6b28d176507245e6601fd2d45e44dfb02d0942e356b3ef7b41064b5467561d769⟩,
  ⟨92761, 94219, 0xb805dbffedff36fd9b7e4dbf1edf536fa5b7cfdbe76df276f7fb7b7dbda6dec36f51b79cdbcdede5b6f1fb78ddbc4ede1f6efdb77adbbc6ddc76ed9b76bdbb36dd8b6ec1b75fdbabedd376e83b739db9c6dcb76e43b720db8aedc2f6e07b702db7cedb8b6dbdb6d3db686db1b6d7bb6bbdb5d6dae36d59b6a9db4feda736d35b699db4beda536d27b68bdb3ced9d76cdfb663db306d9776c99b648db22ed90f6c7bb633db18ed8c36c4fb624db116d8876c39b61bdb0b6d81f6c03b5fddafc6d7bf6bd3b5e6daf2ed7736bafb5d4dae86d7376b95b5c1dadf6d6ef6b49b5a0daceed63f6b1db58bdac36d5ff6af9b571dab76d5876abfb55edaae6d5636a9fb54adaa26d5036a77b53ada9aed4bf6a59, 0x2f024cdd5abd4159ae8d53569baf41d3888e2dfcf474a2e529a8b5a70fe8329d79588c53d4d2a72d82648dbf43976f4997776074698445f45023a2476fbed5999cdea5c1ce821acbbdadfe71f1241d02df7a6e3c24dc88485891c2f67d2b33c541ed84c8a47560cf3c03814e6accf96f0b39d26e8bdcb3438972e257e791e289d656a10e2898a1553953d3ddb2a6331529dff0ec0591b4763fa861b5ee0ff4b0c09aad00ede774c8f2745113d73368aefff6b2a75a57692357219ad41593f54abbf18fbe087d462b5256d2ea2ed337116e3abd18e32ad9da80488d2b7cb728b2b55767743184f6eabdda6aca289e083682e0893acfd448acb1851459588d891e982b98772e6997981, 0x2ca6ff173640863e4f275cc5afac489bf69a93c6ef925aef5854a3d83cf1dde28c5610984d57c21ee9f0a99042dff417e01c3f62d6e31d2fc4ded758522f6adfdc05057aa2719e2ec61687a8a475c3e98c92ccfe42ddedb793317ad8fd749223c18e23bb222432efd5a15c233ace10b355d8a865b7ac209ecfc8d172155b91569c4789ac80bbc850ee6ac1b0d5559716a4b8f1947f757dff87d0cda577c81b741e18b45e9093b36e2db3d450077666386de646b035d686c1a986fd318026006e18a18d22b0277f39df8b799163bb95e1b0ef8652f8d73f2f23cf32bdb41b5ee09cf7ccafd7a932ae97cac96d54029edee60bfc1714b112ef6cbe9eaa06b39bcc73d9b26db4dfd1403⟩,
  ⟨94229, 95603, 0xbab9dd5b6eabb7551baa4dd4f6ea67752bba93dd44ee9f774f7ba77dd3aee9cb74d3ba68dd316e97774b5ba54dd286e92f7489ba35dd17ee8ab744fba1bdd0bee8537423ba0edd066e80f7401b9ffdcfcee7db73e3b9ebdcf56e79373b1b9d3dce6ee70f7383b9bedcdd6e6e3736fb9b5dcd7ee6af7333b996dcc86e6377317b988dcbc6e5cf72e5b96adcaeee56f72a9b94cdca06e4ff7279b93adc99ee4c7725bb924dc916e47b7239b919dc86ee40f7203b8fadc796e3bf71bbb8dcdc676e32b718bb8c2dc5dee2db7161b8afdc54ee29f714db8a1dc506e2637113b886dc3fee1df70e9b873dc386e1b770d5b85fdc2f6e157708fb846dc21ee0f77077b838dc196e0c77053b820dc0d6e05b7015, 0x1556e7c2f34919baee63dc834da26195fb4bd3f654065d0ed4ededdf69bfeb42d5601b4136c9af928f8ad0e1d158e0d2717e5e7cb52cc8456ecf778e7936766222ca1774e338ac3ec2f6a6690915dea33e3d5203f7453c492459b746c918ffd37adb572d06ed03042c0b25dc0dbc99a448dc98bc7c5bff2b2b1cd4cd87ea76c375a60ca012b43085d1a01c7972b22ae684dbdea2a0fd28d061d0dd3e97d57df9c3041728538fcafc4df0a13981d0e118692188e9a107d8fa2730dc51a3cdf73a22ddd532e8f11b07b985c1afd6710397ed5bcc3a7fb2c13c08184408f7dc0f9d563acf4edf256a9945a8e269062d1eb80aa09f4c77fb6dd5616f7412f3e9096f6d84d0a071c99cd9b1, 0xe6d759e3ca61effdc5ec2c3495206dfa7ba581c3f022f11579e137f0636b988b4363a4e91b9c7319b5a2519f3447b1de9fae924360a741a26fc366282b91dd9493a409cf7c444cd412af8f0a8a9fa6b5b341385e82f66eeea614d7614275f9df47d18fa55aeef7f1a6c9d06542ac4d90225c6b31f323af483b1ac2e5ff57cf7931795996b0a85f9805572e2a77ba24ac1070b358485fa1cc043eed3df814ee149d00f983c97a44e345e96ca12e682c8d7c264199dd787c187245b5d12246703b8a690eae7b52b2c7a8409b38eb450cf0d7cd611f3dddc7788f5162c7f5aedc174fa57ed5762f808e8cbf3a650deb555d27ab6e9b54ded211d5f8b8aa9038c3ce1c9fa82fd6403fcdb⟩,
  ⟨95617, 97103, 0xbda7dece6f6637b0fbd7edebbef5d77ae9bd72deb76f5a77acdbd5fdeae6f5477a8fbd45de9f6f4b37a53bd27de8eef46f7a35bd0fde876f4277a0bbd00de7eef3eb79edbcf1de786f3b779bfbcdcde67ef3377995bcc1de566f29b794bbca2de4b6f253790fbc82de3c6f1db78e7bc6fde356f19b78c9bc61de2eef15f78a3bc48de1e6f0c37851bc25de126f0877825bc10de066f01b7807bc01ddfa6efbf77ddbbe9ddf1eef6b77b3bbd3dde76ef2b7789bbb0ddd3eee777735bb95ddc46ee1b7701bb7addbceedc776d7bb6addb2eed7376b3bb56dda9eed277689bb40dd9f6ece3764bbb22dd8eeec73762fbb16dd89eec3b7603bafcdd7ceebd775e5baf0dd76eebab75a3bac8dd636eb0b7581, 0x8f41293db7cc32b5c96b6152caaf23831e804ea9346baca37ed4e0af6df1e4332022ea320946cc5741dc3cc704524d88a5a05476656c396cad95c37580bbe15a7cf5d68065678a5488f3a11683e06713157bee3ee5cf364941c87b76234a4b3c8eb913fdcc83ea94d44183a60162c46017f845656bd64ff39ab978bc9163b27baf1733240cafe365d2cb62d70bedc5acf93416e2317f056963f4a566bacbc015c3e45ea9eb9ced45020a835abb0b31a328c8a3812e9ec691e320ed24167c791994fd3ce63f02c4df8a8ebf432b715749510ba3a2a62abaa877f0c1794d3a51192d1337da0daab4f6d2261a518b743b48d3de0f4642a64481d4a53152acb95aa78a040b3fc60998a5d7, 0x15b078e835ec6b22c4b1fee477d3a498a48bdf6858ab9302415821cc7de0395a60dec8ea5cbb0ff4c9d7b2d57f247ba42ed2673f2b158c7ef4c0986cefb2d87cb62991ba5cacd972e24e9d99b8cd4fe1e1225ff3f754d38527a83a83470a6f85f19011f0b579c539f484061364948023ba8ff44ff0a98829b237c85d31e04699dabe18300d4d115969714734d57b1436fcc048f35092e66bf028a9076ad9aaf32defd27834b5d78465284b6bf673e40a9d4273dc1fe7ebdbf49b2cde4a0602147479aca5112965de46ef3522829d39dfa2d8a3ff419920ea57d31ff02712965f7bc78da0e602f6b3e1b877fb7d86073d8e627a4d1b64a6425b920366135f859517ad53a0b2185674d8⟩,
  ⟨97117, 98663, 0xc0b3e0547029f8143c09ee0497021b8103c080e03bf01cb80d7c065e02ef015f80a9c051e026f012b808bc03ee01cf00d78067c02ae014f00938041c015e005f00278011c006dffeefff37fddbfe8dff2eff677fadbfd2dfe7eff077f5fbfa8dfd2efe6b7f21bf84dfbfefdf37ee1bf6ddfb66fd877eb5bf57dfaa6fd2f7e8bbf43df9fefcb77e57bf27df916fc877e39bf1bdf8cefc637e25bf0adf7f6fbf77df1bef5df706fb5f7d97bec4df5cefae37d4dbea4df51efa5f7d2bbe94df48efa337d11be86df42ef9e77ce7be6edf36ef96f7cb3be56df286f92b7c8fbe3adf1aef8cb7c63be2edf166f8af7c2fbe0bdf056f8077bebbdecdef3ef77b7ba3bdccdee4ef7237b87bdc2dedfef6cf7b5d, 0x44986c5d5d78ebea589a829b01f334a511a31c82f87e5c7d3d69887d6a9d2ac00cccdca438ce6d5535dc630193be7b7714be4ab43dbf566da4e322230e65b830ee3d57fbfe8443e77992cac59e2db756c429964d00096df89bd878f8615c7c69f6cfecb618d6d0e1a4c3f0c359fecf8d8afda159feca12670aa56a996de600cc95e319b68d3910d3535ecdf399cfa18098848dd698a7815f12949ece09ced836a5e82871de012353258c5eed7266ef7ca4b19a92278cc2cd35a741437b7ad25b39dd5f796298fafef8deb4dfb72520b35897bae737caddd5c7370bc0db547b8451f65155d8aa26227fa9272f563e67ee126f99dd3dbd132822471a1c753e9c5066a218d397123361783, 0x2f72ecd76d66c929d8cd878630588fec581d67b88077b933b7127eb004708c5fbe39d7a9a59823196a6fa1dd6f1d2c58f8ed77d8fc3c114ec52be10b487db66a879e6ef6277e665a2440722f479a79464e44062f6391b8188332e4ff34495cb1274785e177e8a310a60d0e9dc58bfdc4259cbfa00581fcf90818659c92685aa92406b37f3cb8cbf7100fa571632d0765939d7bc0c098d99347a208a2f4b166948ec4d73cdd9d37662165daa019a152d9857aaea241661fac5a589002dde3b9c1219fea8c72c6a7b0f81590fb45b0d878fe9c03a91751d86a8194875ff9d3a5275730bacfc0008c73858fc7999acfa84927f9a082675b58bdc37453a54ac960d589f0cd46f979e3eaacc⟩,
  ⟨98669, 99991, 0xc34be1a570d078679c32ce194f0c87863dc314e18970c3f8613c2ffe17e70beb85efc2f4e17870ba385cbc2dbe16c70b2b8589c2c3e16070afb857bc2b4e157f0aa7854dc29de149f0a378517c27ee13e709e784ebc273e137f099384c7c261e12a7093f848dc237e119f08a38449c222e10ff0863842bc213e1057082783f5c1ece0f37077783b9c1d9e0ea707438397c1bbe0db706cb834dc1a1e0d07067b833bc197e0c97063f8311c185e0c1f05db82e1c167e0b27058b82b7c158e0a9705278289c141e09ef04e3826fc12fe097704a78251c126e091f04738235c119e0887042b81f9c0fbe07c703b781d5c0d8e06af0353819dc0cce065f0303816d, 0xfc02e2e043d78befd6724b5717933da8d9d8c5eb2da1dca41fb5105ac2e0972bda9ccd3fd1930d21d458e93be3df99b2bc774423022b5e41b79c14aa6487993b59b418dd54c6afb9ee2f037ce0d6f1303ec2a8ef4f3a3ffbbfdad33bb51926d859309519a17c215290dbebceec1ed72fc418d2c08873f370448ed8e1eaa744bbdbfa98f855c43e5a107c74afbd147a604025814e0220dcdce422b08e4114b3b86d9d75f5d51b76b43731810a83f395155cc757253f7fc18b2d0af7b0a7d995a66b57e25c8fda7ac0c434cc61b36941404d3bdd0734444c1a360494a382ab532d50450117e8ef22b4f106d31acdd655a0e97debab85403f35f7, 0x4c6782256c607444843b1bdd43fe3e479c5c00f4637db0e906c8c776968259beb7b52cfbbbe87e295135ca06c6e6e8eed9339175bcf104e1c8f6f7e11cb24fe656d292195a9204e932dc4bbd19e283d1e151e9ad8174c9f77227ff1448422a23e79e3624186c624450e5b2cd2b1ba5100ec039e762570e9221641898234e95a5578c202888fb1150c8e15084938aac757fbff97ca4701728e67fdd5c1b1a31b2cdb4df437d92fe4c8f2d2d73f88affe80cba25123b93f86f917b48e13721e555f8aff189fed62048fe4d8b7cc4e9816af8630aa7791151e2f4af899b11b7fb69729b332913fc2b288bd3479858274f90c92b58a71fd73ba769⟩]
private def explicitSmallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]


private def WitnessPacket.Valid (pk : WitnessPacket) : Prop :=
  pk.product = (packetPrimes pk).prod ∧ ∀ p ∈ packetPrimes pk, pk.lo ≤ p ∧ p ≤ pk.hi

private def validPacket (pk : WitnessPacket) : Bool :=
  (pk.product == (packetPrimes pk).prod) &&
    (packetPrimes pk).all (fun p => decide (pk.lo ≤ p ∧ p ≤ pk.hi))

private lemma validPacket_sound {pk : WitnessPacket} (h : validPacket pk = true) : pk.Valid := by
  simpa only [WitnessPacket.Valid, validPacket, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using h

private lemma packetPrefix_eq {pk : WitnessPacket} (h : pk.Valid) (b : ℕ) :
    packetPrefix b pk = ((packetPrimes pk).filter (fun p => decide (p ≤ b))).prod := by
  unfold packetPrefix
  split
  · rename_i hb
    have he : (packetPrimes pk).filter (fun p => decide (p ≤ b)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      simp [not_le_of_gt (hb.trans_le (h.2 p hp).1)]
    rw [he]
    rfl
  · split
    · rename_i hb
      rw [h.1]
      congr 1
      symm
      exact List.filter_eq_self.mpr (fun p hp => decide_eq_true ((h.2 p hp).2.trans hb))
    · rfl

private lemma packedPrimorial_eq (pk : List WitnessPacket) (b : ℕ) (h : ∀ p ∈ pk, p.Valid) :
    packedPrimorial pk b = ((pk.flatMap packetPrimes).filter (fun p => decide (p ≤ b))).prod := by
  rw [packedPrimorial, kernelProd_eq]
  induction pk with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.filter_append, List.prod_append]
    rw [packetPrefix_eq (h x (by simp)), ih (fun p hp => h p (by simp [hp]))]

private lemma prod_filter_eq_cond (xs : List ℕ) (pred : ℕ → Bool) (f : ℕ → ℕ) :
    ((xs.filter pred).map f).prod = (xs.map (fun p => if pred p then f p else 1)).prod := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases h : pred p <;> simp [h, ih]

private lemma prod_mul_eq (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map f).prod * (xs.map g).prod = (xs.map (fun p => f p * g p)).prod := by
  induction xs with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, ← ih]; ac_rfl

private lemma packedLcm_eq (pk : List WitnessPacket) (small : List ℕ) {b : ℕ} (hb : b ≤ 100000)
    (hpk : ∀ x ∈ pk, x.Valid) (hall : pk.flatMap packetPrimes = witnessBasePrimes)
    (hs : small = witnessBasePrimes.filter (fun p => decide (p ≤ 316))) :
    packedLcm pk small b = Nat.lcmUpto b := by
  rw [packedLcm, packedPrimorial_eq pk b hpk, hall, smallPrimePowers, kernelProd_eq, hs, ← certificateLcm_eq]
  have hbase : witnessBasePrimes.filter (fun p => decide (p ≤ b)) = certificatePrimes b := by
    rw [← Erdos1095.Effective.takeWhile_eq_filter_sorted (witnessBasePrimes_sorted.imp (fun {a b} h => h.le))]
    exact boundedWitnessPrimes_eq hb
  unfold certificateLcm
  have hprod : (witnessBasePrimes.filter (fun p => decide (p ≤ b))).prod =
      (witnessBasePrimes.map (fun p => if p ≤ b then p else 1)).prod := by
    simpa using prod_filter_eq_cond witnessBasePrimes (fun p => decide (p ≤ b)) id
  rw [← hbase, hprod, prod_filter_eq_cond, prod_filter_eq_cond, prod_mul_eq]
  congr 1
  apply List.map_congr_left
  intro p hm
  have hp : p.Prime := (witnessBasePrimes_mem.mp hm).2
  have hlog := witnessLog_eq hp.two_le hb
  simp only [decide_eq_true_eq, id_eq, hlog]
  by_cases hpb : p ≤ b
  · have hpos := Nat.log_pos hp.one_lt hpb
    by_cases hsmall : p ≤ 316
    · simp only [hpb, hsmall, if_true]
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    · have hs2 := Nat.mul_le_mul (show 317 ≤ p by omega) (show 317 ≤ p by omega)
      have hlog1 := Nat.log_eq_one_iff'.2 ⟨hpb, by omega⟩
      simp [hpb, hsmall, hlog1]
  · simp [hpb, Nat.log_of_lt (Nat.lt_of_not_ge hpb)]

private lemma packedDigitLoop_sound (a b n reduced fuel word : ℕ) {D : ℕ}
    (hq : reduced = n % (D*D)) (h : packedDigitLoop a b n reduced fuel word = true)
    (hcap : b ≤ 100000) (hpD : ∀ p ∈ decodePrimePacket fuel word, p ∣ D) :
    ∀ p ∈ decodePrimePacket fuel word, p.Prime → p ≤ b → kernelDigits a b n p = true := by
  induction fuel generalizing word with
  | zero => simp [decodePrimePacket]
  | succ f ih =>
    by_cases hz : word = 0
    · simp [decodePrimePacket, hz]
    · rw [packedDigitLoop, if_neg hz] at h
      by_cases hb : b < word &&& 131071
      · rw [if_pos hb] at h
        rw [decodePrimePacket, if_neg hz]
        intro p hm hp hpb
        rcases List.mem_cons.mp hm with rfl | hp'
        · omega
        · exact ih _ h (fun x hx => hpD x (by simp [decodePrimePacket, hz, hx])) p hp' hp hpb
      · rw [if_neg hb, Bool.and_eq_true] at h
        rw [decodePrimePacket, if_neg hz]
        intro p hm hp hpb
        rcases List.mem_cons.mp hm with rfl | hp'
        · by_cases hsmall : word &&& 131071 ≤ 316
          · simpa only [if_pos hsmall] using h.1
          · let p := word &&& 131071
            have hpbig : 317 ≤ word &&& 131071 := by omega
            have hsq := Nat.mul_le_mul hpbig hpbig
            have hed := (witnessLog_eq hp.two_le hcap).trans (Nat.log_eq_one_iff'.2 ⟨hpb, by omega⟩)
            have hdiv : p ∣ D := hpD p (by simp [decodePrimePacket, hz, p])
            have hdiv2 : p*p ∣ D*D := mul_dvd_mul hdiv hdiv
            have hd := h.1
            change (if p ≤ 316 then _ else kernelDigitLoop p 2 (max a p) b (reduced % (p*p))) = true at hd
            rw [if_neg hsmall, hq, Nat.mod_mod_of_dvd n hdiv2] at hd
            simpa only [kernelDigits, hed, show (1 : ℕ) + 1 = 2 by rfl, pow_two] using hd
        · exact ih _ h.2 (fun x hx => hpD x (by simp [decodePrimePacket, hz, hx])) p hp' hp hpb

private lemma checkWitnessPacket_sound {a b n : ℕ} {pk : WitnessPacket} (hvalid : pk.Valid)
    (h : checkWitnessPacket a b n pk = true) (hcap : b ≤ 100000) :
    ∀ p ∈ packetPrimes pk, p.Prime → p ≤ b → kernelDigits a b n p = true := by
  unfold checkWitnessPacket at h
  split at h
  · rename_i hb
    intro p hm _ hpb
    exact (Nat.not_lt_of_ge (hvalid.2 p hm).1 (hpb.trans_lt hb)).elim
  · exact packedDigitLoop_sound _ _ _ _ _ _ rfl h hcap (fun p hp => by
      rw [hvalid.1]
      exact dvd_product_of_mem _ _ hp)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitPackets_verified : explicitWitnessPackets.all validPacket = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitPackets_primes : explicitWitnessPackets.flatMap packetPrimes = witnessBasePrimes := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem explicitSmallPrimes_verified :
    explicitSmallPrimes = witnessBasePrimes.takeWhile (fun p => decide (p ≤ 316)) := by decide +kernel

private def packetCoprime (D W n q : ℕ) : Bool :=
  (0 < D) && ((n+1) % D == 0) &&
  (List.range q).all (fun i =>
    D.gcd (((((n+1) / D) % D : ℕ) : ℤ) - (((i+1)*W : ℕ) : ℤ)).natAbs == 1)

private lemma div_nested_factor {p D N : ℕ} (hD : 0 < D) (hp : p ∣ D) (hN : D ∣ N) :
    N / p = (D / p) * (N / D) := by
  obtain ⟨t, rfl⟩ := hN
  rw [Nat.mul_div_cancel_left _ hD, Nat.mul_comm D t, Nat.mul_div_assoc _ hp, Nat.mul_comm]

private lemma packetCoprime_avoid {D W n q p i : ℕ} (hc : packetCoprime D W n q = true)
    (hp : p.Prime) (hpD : p ∣ D) (hinv : (D/p)*W % p = 1)
    (hi : 1 ≤ i) (hiq : i ≤ q) : (n+1) / p % p ≠ i := by
  simp only [packetCoprime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨hD, hnD⟩, hcop⟩ := hc
  have hDdivN := Nat.dvd_iff_mod_eq_zero.mpr hnD
  have hNq := div_nested_factor hD hpD hDdivN
  let U := D / p
  let V := (n+1) / D
  have hunit : (U : ZMod p) * (W : ZMod p) = 1 := by
    have hz : (((D/p)*W : ℕ) : ZMod p) = (1 : ℕ) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rwa [Nat.mod_eq_of_lt hp.one_lt])
    simpa only [Nat.cast_mul, Nat.cast_one, U] using hz
  intro he
  have hi' : i < p := he ▸ Nat.mod_lt _ hp.pos
  have hz : (U : ZMod p) * (V : ZMod p) = (i : ZMod p) := by
    have hz' : (((((n+1) / p : ℕ)) : ZMod p)) = (i : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rwa [Nat.mod_eq_of_lt hi'])
    rw [hNq, Nat.cast_mul] at hz'
    exact hz'
  have hv : (V : ZMod p) = (i : ZMod p) * (W : ZMod p) := by
    calc
      (V : ZMod p) = ((U : ZMod p) * (W : ZMod p)) * (V : ZMod p) := by rw [hunit, one_mul]
      _ = ((U : ZMod p) * (V : ZMod p)) * (W : ZMod p) := by ring
      _ = _ := by rw [hz]
  have hv' : (((V % D : ℕ) : ZMod p)) = ((i*W : ℕ) : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff' (V % D) V p).mpr (Nat.mod_mod_of_dvd _ hpD), Nat.cast_mul]
    exact hv
  have hzmod : ((i*W : ℕ) : ℤ) ≡ ((V % D : ℕ) : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_natCast] using hv'.symm
  have hdiv := Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hzmod)
  have hgc := Nat.dvd_gcd hpD hdiv
  have hh := hcop (i-1) (List.mem_range.mpr (by omega))
  rw [show i - 1 + 1 = i by omega] at hh
  exact hp.not_dvd_one (hh ▸ hgc)

private lemma packetCoprime_digits {D W n a b p q : ℕ}
    (hp : p.Prime) (hpD : p ∣ D) (hab : a ≤ b) (hpb : p ≤ b) (hn : b + 1 < n)
    (hsq : b < p*p) (hqb : b/p ≤ q) (hc : packetCoprime D W n q = true) (hinv : (D/p)*W % p = 1) :
    ∀ j ≤ p.log b, digitCeiling p (max a p / p ^ j) (b / p ^ j) ≤ n / p ^ j % p := by
  have hnD : D ∣ n+1 := by
    have h := hc
    simp only [packetCoprime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Nat.dvd_iff_mod_eq_zero.mpr h.1.2
  have hdvd := hpD.trans hnD
  have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have he := Nat.mod_add_div (n+1) p
  rw [hmod, Nat.zero_add] at he
  have ht : (n+1)/p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at he
    omega
  have he' : p*((n+1)/p-1) + (p-1) = n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, he]
    have hp' := hp.pos
    have hpd := Nat.le_of_dvd (by omega : 0 < n+1) hdvd
    omega
  have hq : n/p = (n+1)/p-1 := by
    apply (Nat.div_eq_iff hp.pos).2
    rw [Nat.mul_comm ((n+1)/p-1) p]
    have hp' := hp.pos
    omega
  have hrem : n % p = p-1 := by
    have h := Nat.mod_add_div n p
    rw [hq] at h
    omega
  have hlog : p.log b = 1 := (Nat.log_eq_one_iff'.2 ⟨hpb, hsq⟩)
  intro j hj
  rw [hlog] at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa [hrem] using (show digitCeiling p (max a p) b ≤ p-1 by
      unfold digitCeiling
      split
      · have h := Nat.mod_lt b hp.pos; omega
      · rfl)
  · simp only [pow_one]
    have hmax : max a p ≤ b := max_le hab hpb
    have hdivb : b/p < p := (Nat.div_lt_iff_lt_mul hp.pos).2 hsq
    have hdiva : max a p/p < p := (Nat.div_le_div_right hmax).trans_lt hdivb
    rw [digitCeiling, Nat.div_eq_of_lt hdiva, Nat.div_eq_of_lt hdivb, if_pos rfl,
      Nat.mod_eq_of_lt hdivb]
    by_contra! hh
    let i := n/p%p+1
    have hi : i ≤ b/p := by dsimp [i]; omega
    have hq' : (n+1)/p = n/p+1 := by
      rw [hq, Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)]
    have hre : (n+1)/p%p = i := by
      rw [hq', Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p from hp.one_lt)]
      exact Nat.mod_eq_of_lt (hi.trans_lt hdivb)
    exact packetCoprime_avoid hc hp hpD hinv (by dsimp [i]; omega) (hi.trans hqb) hre


private def checkPacketInverse (pk : WitnessPacket) : Bool :=
  (packetPrimes pk).all (fun p => (((pk.product / p) % p) * (pk.inverse % p)) % p == 1)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessInverse_verified : explicitWitnessPackets.all checkPacketInverse = true := by decide +kernel

private lemma verifiedInverse {pk : WitnessPacket} (hpk : pk ∈ explicitWitnessPackets)
    {p : ℕ} (hp : p ∈ packetPrimes pk) : (pk.product/p)*pk.inverse % p = 1 := by
  have h := List.all_eq_true.mp witnessInverse_verified pk hpk
  have h' := beq_iff_eq.mp (List.all_eq_true.mp h p hp)
  rwa [← Nat.mul_mod] at h'

private def checkWitnessPacketCRT (a b n : ℕ) (packet : WitnessPacket) : Bool :=
  if b < packet.lo then true
  else if 316 < packet.lo ∧ packet.hi ≤ b ∧ b / packet.lo ≤ 48 then
    packetCoprime packet.product packet.inverse n (b/packet.lo) || checkWitnessPacket a b n packet
  else checkWitnessPacket a b n packet

private lemma checkWitnessPacketCRT_sound {a b n : ℕ} {pk : WitnessPacket}
    (hpk : pk ∈ explicitWitnessPackets) (hvalid : pk.Valid)
    (h : checkWitnessPacketCRT a b n pk = true) (hcap : b ≤ 100000) (hab : a ≤ b) (hn : b + 1 < n) :
    ∀ p ∈ packetPrimes pk, p.Prime → p ≤ b →
      ∀ j ≤ p.log b, digitCeiling p (max a p / p^j) (b / p^j) ≤ n / p^j % p := by
  have fallback (hh : checkWitnessPacket a b n pk = true) (p : ℕ) (hp : p ∈ packetPrimes pk)
      (hprime : p.Prime) (hpb : p ≤ b) (j : ℕ) (hj : j ≤ p.log b) :
      digitCeiling p (max a p / p^j) (b / p^j) ≤ n / p^j % p := by
    have hdig := checkWitnessPacket_sound hvalid hh hcap p hp hprime hpb
    unfold kernelDigits at hdig
    rw [witnessLog_eq hprime.two_le hcap] at hdig
    simpa only [primeDigits_digit _ _ _ _ hj] using kernelDigitLoop_sound _ _ _ _ _ hdig j (by omega)
  unfold checkWitnessPacketCRT at h
  split at h
  · rename_i hb
    intro p hp _ hpb
    exact (Nat.not_lt_of_ge (hvalid.2 p hp).1 (hpb.trans_lt hb)).elim
  · split at h
    · rename_i hg
      rw [Bool.or_eq_true] at h
      rcases h with hc | hh
      · intro p hm hp hpb
        have ⟨hlo, hhi⟩ := hvalid.2 p hm
        have hp2 := Nat.mul_le_mul (show 317 ≤ p by omega) (show 317 ≤ p by omega)
        have hdiv' : p ∣ pk.product := by rw [hvalid.1]; exact dvd_product_of_mem _ _ hm
        have hq : b / p ≤ b / pk.lo := Nat.div_le_div_left hlo ((by decide : (0 : ℕ) < 316).trans hg.1)
        have hsq : b < p*p := hcap.trans_lt ((show 100000 < 317 * 317 by decide).trans_le hp2)
        exact packetCoprime_digits hp hdiv' hab hpb hn hsq hq hc (verifiedInverse hpk hm)
      · exact fallback hh
    · exact fallback h

private def checkCRT (r : KernelWitnessRow) : Bool :=
  let n := packedWitnessValue explicitWitnessPackets explicitSmallPrimes r
  (r.lo ≤ r.hi ∧ r.hi ≤ 100000) && (r.hi + 1 < n) && (n < packedLcm explicitWitnessPackets explicitSmallPrimes r.lo) &&
    explicitWitnessPackets.all (checkWitnessPacketCRT r.lo r.hi n)

private lemma checkCRT_sound {r : KernelWitnessRow} {k : ℕ}
    (h : checkCRT r = true) (ha : r.lo ≤ k) (hb : k ≤ r.hi) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  simp only [checkCRT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hab, hcap⟩, hnlo⟩, hnhi⟩, hd⟩ := h
  have hvalid (pk : WitnessPacket) (hp : pk ∈ explicitWitnessPackets) : pk.Valid :=
    validPacket_sound (List.all_eq_true.mp explicitPackets_verified pk hp)
  have hsmall : explicitSmallPrimes = witnessBasePrimes.filter (fun p => decide (p ≤ 316)) :=
    explicitSmallPrimes_verified.trans (Erdos1095.Effective.takeWhile_eq_filter_sorted
      (witnessBasePrimes_sorted.imp (fun {a b} h => h.le)) 316)
  rw [packedLcm_eq _ _ (hab.trans hcap) hvalid explicitPackets_primes hsmall] at hnhi
  refine ⟨_, witness_interval ha hb hnlo hnhi ?_⟩
  intro p hp j hj
  obtain ⟨hpb, hprime⟩ := Nat.mem_primesLE.mp hp
  have hbase := witnessBasePrimes_mem.mpr ⟨hpb.trans hcap, hprime⟩
  rw [← explicitPackets_primes, List.mem_flatMap] at hbase
  obtain ⟨pk, hpk, hm⟩ := hbase
  exact checkWitnessPacketCRT_sound hpk (hvalid pk hpk) (hd pk hpk) hcap hab hnlo p hm hprime hpb j hj

private def checkCRTRows (finish : ℕ) : ℕ → List KernelWitnessRow → Bool
  | start, [] => decide (finish ≤ start)
  | start, r :: rs => (r.lo == start) && checkCRT r && checkCRTRows finish (r.hi + 1) rs

private lemma checkCRTRows_sound {finish start k : ℕ} {rows : List KernelWitnessRow}
    (h : checkCRTRows finish start rows = true) (hstart : start ≤ k) (hfinish : k < finish) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧ ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  induction rows generalizing start with
  | nil => simp [checkCRTRows] at h; omega
  | cons r rs ih =>
    simp only [checkCRTRows, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hk : k ≤ r.hi
    · exact checkCRT_sound h.1.2 (h.1.1 ▸ hstart) hk
    · exact ih h.2 (by omega)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk14 : checkCRTRows 49022 42513 [
  ⟨42513, 42878, 1102, 41579, 363⟩,
  ⟨42879, 43246, 1108, 41903, 314⟩,
  ⟨43247, 43616, 1115, 42197, 6082⟩,
  ⟨43617, 43988, 1121, 42463, 2429⟩,
  ⟨43989, 44362, 1127, 42787, 2620⟩,
  ⟨44363, 44738, 1134, 43189, 2199⟩,
  ⟨44739, 45117, 1140, 43613, 55⟩,
  ⟨45118, 45498, 1147, 43987, 2703⟩,
  ⟨45499, 45881, 1153, 44293, 1354⟩,
  ⟨45882, 46266, 1159, 44701, 1252⟩,
  ⟨46267, 46653, 1166, 45053, 450⟩,
  ⟨46654, 47042, 1172, 45481, 222⟩,
  ⟨47043, 47433, 1179, 45827, 4327⟩,
  ⟨47434, 47827, 1185, 46261, 891⟩,
  ⟨47828, 48223, 1192, 46679, 253⟩,
  ⟨48224, 48621, 1198, 47059, 1388⟩,
  ⟨48622, 49021, 1205, 47459, 1885⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk15 : checkCRTRows 55291 49022 [
  ⟨49022, 49423, 1212, 47819, 2877⟩,
  ⟨49424, 49828, 1218, 48271, 3458⟩,
  ⟨49829, 50235, 1225, 48677, 605⟩,
  ⟨50236, 50644, 1231, 49103, 722⟩,
  ⟨50645, 51055, 1238, 49433, 1536⟩,
  ⟨51056, 51468, 1245, 49801, 2350⟩,
  ⟨51469, 51884, 1251, 50177, 2583⟩,
  ⟨51885, 52302, 1258, 50683, 258⟩,
  ⟨52303, 52722, 1265, 51151, 71⟩,
  ⟨52723, 53144, 1272, 51481, 84⟩,
  ⟨53145, 53569, 1278, 51871, 133⟩,
  ⟨53570, 53996, 1285, 52259, 289⟩,
  ⟨53997, 54425, 1292, 52733, 973⟩,
  ⟨54426, 54856, 1299, 53147, 482⟩,
  ⟨54857, 55290, 1306, 53593, 797⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk16 : checkCRTRows 61137 55291 [
  ⟨55291, 55726, 1313, 53959, 2293⟩,
  ⟨55727, 56164, 1319, 54419, 190⟩,
  ⟨56165, 56604, 1326, 54851, 572⟩,
  ⟨56605, 57047, 1333, 55337, 2588⟩,
  ⟨57048, 57492, 1340, 55819, 750⟩,
  ⟨57493, 57939, 1347, 56263, 1182⟩,
  ⟨57940, 58389, 1354, 56687, 1241⟩,
  ⟨58390, 58841, 1361, 57097, 512⟩,
  ⟨58842, 59295, 1368, 57503, 1003⟩,
  ⟨59296, 59752, 1375, 58013, 350⟩,
  ⟨59753, 60211, 1382, 58451, 50⟩,
  ⟨60212, 60672, 1389, 58913, 427⟩,
  ⟨60673, 61136, 1396, 59273, 1799⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk17 : checkCRTRows 66887 61137 [
  ⟨61137, 61602, 1403, 59693, 906⟩,
  ⟨61603, 62070, 1410, 60149, 978⟩,
  ⟨62071, 62541, 1418, 60679, 1646⟩,
  ⟨62542, 63014, 1425, 61121, 5919⟩,
  ⟨63015, 63490, 1432, 61583, 1410⟩,
  ⟨63491, 63968, 1439, 62047, 143⟩,
  ⟨63969, 64448, 1446, 62603, 2957⟩,
  ⟨64449, 64931, 1453, 62989, 948⟩,
  ⟨64932, 65416, 1461, 63467, 715⟩,
  ⟨65417, 65904, 1468, 63857, 596⟩,
  ⟨65905, 66394, 1475, 64499, 62⟩,
  ⟨66395, 66886, 1482, 64969, 1604⟩] = true := by
  decide +kernel

theorem solution (k : ℕ) (hlo : 42513 ≤ k) (hhi : k < 66887) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  by_cases h14 : k < 49022
  · exact checkCRTRows_sound explicitWitnessChunk14 (by omega) h14
  by_cases h15 : k < 55291
  · exact checkCRTRows_sound explicitWitnessChunk15 (by omega) h15
  by_cases h16 : k < 61137
  · exact checkCRTRows_sound explicitWitnessChunk16 (by omega) h16
  exact checkCRTRows_sound explicitWitnessChunk17 (by omega) hhi

#print axioms solution

-- Prove2me | solution 1 for Prove2MeErdos1095.finite_witness_6355_42513
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T19:58:57.087635+00:00
-- url     : https://prove2.me/submissions/11f1c530-b010-4f68-852a-55fa2d779070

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
private def witnessIndices4350 : List ℕ := [20804, 20807, 20809, 20812, 20819, 20822, 20824, 20828, 20833, 20839, 20842, 20858, 20863, 20867, 20878, 20879, 20884, 20887, 20899, 20903, 20905, 20920, 20923, 20924, 20930, 20938, 20942, 20945, 20947, 20950, 20954, 20962, 20969, 20972, 20975, 20977, 20978, 20983, 20989, 20990, 20998, 21005, 21007, 21008, 21010, 21020, 21029, 21034, 21035, 21040, 21043, 21049, 21064, 21068, 21077, 21083, 21088, 21089, 21092, 21095, 21097, 21103, 21109, 21110, 21112, 21118, 21127, 21139, 21140, 21145, 21148, 21152, 21160, 21164, 21167, 21173, 21178, 21185, 21188, 21194, 21197, 21200, 21202, 21203, 21215, 21217, 21220, 21224, 21227, 21229, 21230, 21232, 21235, 21242, 21244, 21248, 21253]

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
  witnessIndices4350

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem witnessIndices_mask :
    indexBits witnessIndices = sieveKernel 0 21256 trialLarge := by decide +kernel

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
private theorem witnessIndices_bounds : witnessIndices.all (fun i => decide (i + 1 < 21256)) = true := by decide +kernel

private def witnessBasePrimes : List ℕ := 2 :: witnessIndices.map (fun i => 2 * (i + 1) + 1)

private lemma witnessBasePrimes_sorted : witnessBasePrimes.Pairwise (· < ·) := by
  unfold witnessBasePrimes
  rw [List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, (orderedIndices_sound witnessIndices_sorted).imp (fun {a b} h => by omega)⟩
  rintro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  omega

private lemma witnessBasePrimes_mem {p : ℕ} : p ∈ witnessBasePrimes ↔ p ≤ 42512 ∧ p.Prime := by
  have run_sieve (i : ℕ) (hi : i < 21256) :
      (indexBits witnessIndices).testBit i = true ↔ (2 * i + 1).Prime := by
    rw [witnessIndices_mask]
    simpa only [Nat.zero_add] using sieveKernel_spec 0 21256 trialLarge i trialLarge_sound (by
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
      have hi : i < 21256 := by dsimp [i]; omega
      have heq : 2 * i + 1 = p := by dsimp [i]; omega
      have hbit := (run_sieve i hi).2 (heq ▸ hp)
      obtain ⟨j, hj, hj'⟩ := (indexBits_get _ _).1 hbit
      exact Or.inr ⟨j, hj, by rwa [← hj']⟩

private def boundedWitnessPrimes (b : ℕ) : List ℕ := witnessBasePrimes.takeWhile (fun p => decide (p ≤ b))

private lemma boundedWitnessPrimes_eq {b : ℕ} (hb : b ≤ 42512) :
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

private lemma witnessLog_eq {p b : ℕ} (hp : 2 ≤ p) (hb : b ≤ 42512) : witnessLog p b = p.log b :=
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

private lemma kernelLcm_eq {b : ℕ} (hb : b ≤ 42512) : kernelLcm b = Nat.lcmUpto b := by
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
  (r.lo ≤ r.hi ∧ r.hi ≤ 42512) && (r.hi + 1 < n) && (n < kernelLcm r.lo) &&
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
  (r.lo ≤ r.hi ∧ r.hi ≤ 42512) && (r.hi + 1 < n) && (n < packedLcm packets small r.lo) &&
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
  ⟨41617, 42509, 0x5306a980d4bf6a5f752f4a978d4bbea5dd52eca974d4b96a5c552e0a96a54b4ea5a352cea965d4b16a58552bba95b54ac2a55b52a9a950d4a76a5355295a94a54a22a4ff5279a93bd49daa4e1526aa93454996a4c55261a92e5495aa49b5249a91d548d2a463522ca915d489aa43b5213a908d4842a41d5207a8ffd47faa3f151f3a8f9547c2a3db51eaa8f1d476ea3af51d4a8e95473ea39751c3a8ded46f2a37351aaa8d454692a3315195a8c85463ea3095180a8bdd45aea2d15162a8aed4566a2af5154a8a6d452aa291, 0x648a4da6f372f7bd83592b06578f8948eace8d0834625a262bfc23b17dddbd06cf0d2397cd9b10919a2a869f896f2677b57c00cd281e9df0f98093cda3feacfc02f0d02d10160a6bfedc11925c5279b5d9827c2df7f5013a480cae8d960be05b5cdedba3f76e7237c141a77d8a401bc7c20b5de6d3df4b1d0e74d7367f50dd81027775611e32e13963220eea8ca459eddb1c818461c8705ea42647fdfdb8de363aff189e0a01ab4a606b392f84aa11dce71a05d07bc11b9a7, 0x358f6223ecb70f0ea2faa96719fa2a7f482f557649eba49e8d973bb7ebdcbdff56885ae029a7eee72c49f19fb6a6851d07ac40e91d427e40511c5ceca892daeed048da6bb23d6061f8a20bde0c0b210cfe7d980c15d6a3c074ce7a7caa7980402b85739fba44f0b3114826e89c15431f88b51767e6b6e74411da3a28e11901b20579a8fed62136768189ca635722515288a4fa0876babdcd277f0f8ce65611d76ddcdc5814058645a84961a1f69d238d651f1bf413271b9b6⟩]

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

private lemma packedLcm_eq (pk : List WitnessPacket) (small : List ℕ) {b : ℕ} (hb : b ≤ 42512)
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
    (hcap : b ≤ 42512) (hpD : ∀ p ∈ decodePrimePacket fuel word, p ∣ D) :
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
    (h : checkWitnessPacket a b n pk = true) (hcap : b ≤ 42512) :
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
    (h : checkWitnessPacketCRT a b n pk = true) (hcap : b ≤ 42512) (hab : a ≤ b) (hn : b + 1 < n) :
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
        have hsq : b < p*p := hcap.trans_lt ((show 42512 < 317 * 317 by decide).trans_le hp2)
        exact packetCoprime_digits hp hdiv' hab hpb hn hsq hq hc (verifiedInverse hpk hm)
      · exact fallback hh
    · exact fallback h

private def checkCRT (r : KernelWitnessRow) : Bool :=
  let n := packedWitnessValue explicitWitnessPackets explicitSmallPrimes r
  (r.lo ≤ r.hi ∧ r.hi ≤ 42512) && (r.hi + 1 < n) && (n < packedLcm explicitWitnessPackets explicitSmallPrimes r.lo) &&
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
private theorem explicitWitnessChunk7 : checkCRTRows 9158 6355 [
  ⟨6355, 6457, 312, 6079, 78⟩,
  ⟨6458, 6562, 315, 6163, 94⟩,
  ⟨6563, 6668, 318, 6257, 19⟩,
  ⟨6669, 6775, 322, 6329, 10⟩,
  ⟨6776, 6883, 325, 6421, 117⟩,
  ⟨6884, 6992, 329, 6571, 74⟩,
  ⟨6993, 7102, 332, 6691, 91⟩,
  ⟨7103, 7213, 335, 6791, 58⟩,
  ⟨7214, 7326, 339, 6883, 41⟩,
  ⟨7327, 7440, 342, 6977, 423⟩,
  ⟨7441, 7555, 346, 7043, 17⟩,
  ⟨7556, 7671, 350, 7211, 32⟩,
  ⟨7672, 7788, 353, 7331, 84⟩,
  ⟨7789, 7906, 357, 7487, 30⟩,
  ⟨7907, 8026, 360, 7561, 74⟩,
  ⟨8027, 8147, 364, 7669, 8⟩,
  ⟨8148, 8269, 368, 7757, 77⟩,
  ⟨8270, 8392, 371, 7901, 163⟩,
  ⟨8393, 8516, 375, 8039, 74⟩,
  ⟨8517, 8642, 379, 8117, 33⟩,
  ⟨8643, 8769, 382, 8263, 93⟩,
  ⟨8770, 8897, 386, 8419, 121⟩,
  ⟨8898, 9026, 390, 8563, 33⟩,
  ⟨9027, 9157, 393, 8677, 239⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk8 : checkCRTRows 12680 9158 [
  ⟨9158, 9289, 397, 8761, 154⟩,
  ⟨9290, 9422, 401, 8887, 189⟩,
  ⟨9423, 9556, 405, 9043, 260⟩,
  ⟨9557, 9692, 409, 9199, 76⟩,
  ⟨9693, 9829, 412, 9319, 17⟩,
  ⟨9830, 9967, 416, 9437, 44⟩,
  ⟨9968, 10106, 420, 9601, 133⟩,
  ⟨10107, 10247, 424, 9697, 38⟩,
  ⟨10248, 10389, 428, 9829, 384⟩,
  ⟨10390, 10532, 432, 9967, 223⟩,
  ⟨10533, 10677, 436, 10111, 340⟩,
  ⟨10678, 10823, 440, 10247, 122⟩,
  ⟨10824, 10970, 444, 10337, 92⟩,
  ⟨10971, 11119, 448, 10501, 247⟩,
  ⟨11120, 11269, 452, 10663, 138⟩,
  ⟨11270, 11420, 456, 10799, 61⟩,
  ⟨11421, 11573, 460, 10939, 332⟩,
  ⟨11574, 11727, 464, 11083, 60⟩,
  ⟨11728, 11882, 468, 11213, 55⟩,
  ⟨11883, 12039, 472, 11383, 293⟩,
  ⟨12040, 12197, 476, 11551, 213⟩,
  ⟨12198, 12356, 481, 11731, 62⟩,
  ⟨12357, 12517, 485, 11903, 438⟩,
  ⟨12518, 12679, 489, 12071, 435⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk9 : checkCRTRows 17005 12680 [
  ⟨12680, 12843, 493, 12241, 256⟩,
  ⟨12844, 13008, 497, 12401, 118⟩,
  ⟨13009, 13174, 502, 12553, 140⟩,
  ⟨13175, 13342, 506, 12689, 22⟩,
  ⟨13343, 13511, 510, 12889, 41⟩,
  ⟨13512, 13682, 514, 13001, 183⟩,
  ⟨13683, 13854, 519, 13151, 19⟩,
  ⟨13855, 14028, 523, 13331, 78⟩,
  ⟨14029, 14203, 527, 13523, 147⟩,
  ⟨14204, 14379, 532, 13687, 208⟩,
  ⟨14380, 14557, 536, 13789, 72⟩,
  ⟨14558, 14736, 540, 14009, 80⟩,
  ⟨14737, 14917, 545, 14207, 174⟩,
  ⟨14918, 15099, 549, 14431, 81⟩,
  ⟨15100, 15283, 554, 14591, 844⟩,
  ⟨15284, 15468, 558, 14759, 184⟩,
  ⟨15469, 15655, 563, 14951, 58⟩,
  ⟨15656, 15843, 567, 15161, 566⟩,
  ⟨15844, 16033, 572, 15319, 132⟩,
  ⟨16034, 16224, 576, 15473, 608⟩,
  ⟨16225, 16417, 581, 15667, 32⟩,
  ⟨16418, 16611, 585, 15809, 117⟩,
  ⟨16612, 16807, 590, 16001, 60⟩,
  ⟨16808, 17004, 595, 16187, 401⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk10 : checkCRTRows 22217 17005 [
  ⟨17005, 17203, 599, 16411, 560⟩,
  ⟨17204, 17403, 604, 16619, 58⟩,
  ⟨17404, 17605, 609, 16829, 392⟩,
  ⟨17606, 17809, 613, 17027, 21⟩,
  ⟨17810, 18014, 618, 17207, 107⟩,
  ⟨18015, 18221, 623, 17417, 166⟩,
  ⟨18222, 18429, 627, 17609, 792⟩,
  ⟨18430, 18639, 632, 17863, 245⟩,
  ⟨18640, 18850, 637, 18043, 731⟩,
  ⟨18851, 19063, 642, 18191, 67⟩,
  ⟨19064, 19278, 647, 18313, 906⟩,
  ⟨19279, 19494, 651, 18523, 370⟩,
  ⟨19495, 19712, 656, 18839, 49⟩,
  ⟨19713, 19931, 661, 19069, 148⟩,
  ⟨19932, 20152, 666, 19289, 213⟩,
  ⟨20153, 20375, 671, 19507, 279⟩,
  ⟨20376, 20599, 676, 19753, 41⟩,
  ⟨20600, 20825, 681, 19961, 169⟩,
  ⟨20826, 21053, 686, 20129, 983⟩,
  ⟨21054, 21282, 691, 20353, 129⟩,
  ⟨21283, 21513, 696, 20599, 24⟩,
  ⟨21514, 21746, 701, 20849, 436⟩,
  ⟨21747, 21980, 706, 21089, 70⟩,
  ⟨21981, 22216, 711, 21317, 60⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk11 : checkCRTRows 28397 22217 [
  ⟨22217, 22454, 716, 21563, 104⟩,
  ⟨22455, 22693, 721, 21773, 612⟩,
  ⟨22694, 22934, 726, 21997, 334⟩,
  ⟨22935, 23177, 731, 22189, 442⟩,
  ⟨23178, 23421, 736, 22483, 23⟩,
  ⟨23422, 23667, 741, 22709, 746⟩,
  ⟨23668, 23915, 747, 22943, 357⟩,
  ⟨23916, 24165, 752, 23201, 331⟩,
  ⟨24166, 24416, 757, 23537, 985⟩,
  ⟨24417, 24669, 762, 23687, 76⟩,
  ⟨24670, 24924, 767, 23887, 689⟩,
  ⟨24925, 25180, 773, 24091, 289⟩,
  ⟨25181, 25438, 778, 24359, 1439⟩,
  ⟨25439, 25698, 783, 24659, 2⟩,
  ⟨25699, 25960, 789, 24923, 487⟩,
  ⟨25961, 26224, 794, 25189, 151⟩,
  ⟨26225, 26489, 799, 25447, 147⟩,
  ⟨26490, 26756, 805, 25733, 428⟩,
  ⟨26757, 27025, 810, 25999, 236⟩,
  ⟨27026, 27296, 815, 26261, 752⟩,
  ⟨27297, 27568, 821, 26501, 1415⟩,
  ⟨27569, 27842, 826, 26717, 1193⟩,
  ⟨27843, 28118, 832, 26987, 86⟩,
  ⟨28119, 28396, 837, 27299, 102⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk12 : checkCRTRows 35628 28397 [
  ⟨28397, 28676, 843, 27541, 835⟩,
  ⟨28677, 28958, 848, 27901, 999⟩,
  ⟨28959, 29241, 854, 28163, 417⟩,
  ⟨29242, 29526, 859, 28463, 709⟩,
  ⟨29527, 29813, 865, 28663, 187⟩,
  ⟨29814, 30102, 870, 28909, 871⟩,
  ⟨30103, 30393, 876, 29191, 1030⟩,
  ⟨30394, 30686, 882, 29453, 445⟩,
  ⟨30687, 30981, 887, 29753, 1353⟩,
  ⟨30982, 31277, 893, 30103, 321⟩,
  ⟨31278, 31575, 899, 30467, 452⟩,
  ⟨31576, 31875, 904, 30713, 259⟩,
  ⟨31876, 32177, 910, 30977, 1181⟩,
  ⟨32178, 32481, 916, 31237, 143⟩,
  ⟨32482, 32787, 921, 31583, 397⟩,
  ⟨32788, 33095, 927, 31963, 2240⟩,
  ⟨33096, 33405, 933, 32297, 701⟩,
  ⟨33406, 33717, 939, 32531, 439⟩,
  ⟨33718, 34031, 945, 32843, 98⟩,
  ⟨34032, 34347, 950, 33149, 361⟩,
  ⟨34348, 34664, 956, 33457, 87⟩,
  ⟨34665, 34983, 962, 33749, 317⟩,
  ⟨34984, 35304, 968, 34057, 257⟩,
  ⟨35305, 35627, 974, 34337, 1161⟩] = true := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem explicitWitnessChunk13 : checkCRTRows 42513 35628 [
  ⟨35628, 35952, 980, 34673, 381⟩,
  ⟨35953, 36279, 986, 34919, 306⟩,
  ⟨36280, 36608, 992, 35279, 1596⟩,
  ⟨36609, 36939, 998, 35593, 209⟩,
  ⟨36940, 37272, 1004, 36011, 543⟩,
  ⟨37273, 37607, 1010, 36319, 120⟩,
  ⟨37608, 37944, 1016, 36697, 190⟩,
  ⟨37945, 38283, 1022, 36919, 421⟩,
  ⟨38284, 38624, 1028, 37253, 731⟩,
  ⟨38625, 38967, 1034, 37517, 2421⟩,
  ⟨38968, 39312, 1040, 37897, 486⟩,
  ⟨39313, 39659, 1046, 38299, 1480⟩,
  ⟨39660, 40008, 1052, 38653, 2562⟩,
  ⟨40009, 40359, 1058, 38993, 97⟩,
  ⟨40360, 40712, 1065, 39293, 560⟩,
  ⟨40713, 41068, 1071, 39607, 1979⟩,
  ⟨41069, 41426, 1077, 39953, 245⟩,
  ⟨41427, 41786, 1083, 40361, 496⟩,
  ⟨41787, 42148, 1090, 40787, 1272⟩,
  ⟨42149, 42512, 1096, 41141, 457⟩] = true := by
  decide +kernel

theorem solution (k : ℕ) (hlo : 6355 ≤ k) (hhi : k < 42513) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
  by_cases h7 : k < 9158
  · exact checkCRTRows_sound explicitWitnessChunk7 (by omega) h7
  by_cases h8 : k < 12680
  · exact checkCRTRows_sound explicitWitnessChunk8 (by omega) h8
  by_cases h9 : k < 17005
  · exact checkCRTRows_sound explicitWitnessChunk9 (by omega) h9
  by_cases h10 : k < 22217
  · exact checkCRTRows_sound explicitWitnessChunk10 (by omega) h10
  by_cases h11 : k < 28397
  · exact checkCRTRows_sound explicitWitnessChunk11 (by omega) h11
  by_cases h12 : k < 35628
  · exact checkCRTRows_sound explicitWitnessChunk12 (by omega) h12
  exact checkCRTRows_sound explicitWitnessChunk13 (by omega) hhi

#print axioms solution

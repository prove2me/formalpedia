-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.stabilizer_lattice
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-02T06:52:17.656078+00:00
-- url     : https://prove2.me/submissions/1811d835-c3a3-4797-89fa-f385089367d0

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Definitions.hex_59.hex_a7.Def_QAlgorithms_Papers_Independent_Intakethird100_P03

noncomputable section

open scoped Matrix ComplexConjugate Kronecker

open QAlgorithms.Papers.Independent.Intakethird100.P03
open QAlgorithms.Papers.Independent.Renew46.P01 (cleanVector)

attribute [local instance] Classical.propDecidable

open QAlgorithms

lemma tri_basis {k : ℕ} (S : AddSubgroup (Fin k → ℤ)) (d : ℕ) (hd : 0 < d)
    (hdS : ∀ g : Fin k → ℤ, (d : ℤ) • g ∈ S) :
    ∃ b : (Fin k → ℤ) ≃+ S, ∀ i j, ((b (Pi.single i (1 : ℤ))).val j).natAbs ≤ d := by
  -- the property defining the pivot `m t`
  have hex : ∀ t : Fin k, ∃ m : ℕ, 0 < m ∧ ∃ x ∈ S, x t = (m : ℤ) ∧ ∀ j, t < j → x j = 0 := by
    intro t
    refine ⟨d, hd, (d : ℤ) • Pi.single t 1, hdS _, by simp, ?_⟩
    intro j hj
    simp [Pi.single_apply, (ne_of_lt hj).symm]
  let m : Fin k → ℕ := fun t => Nat.find (hex t)
  have hm := fun t => Nat.find_spec (hex t)
  have hm_le : ∀ t, m t ≤ d := fun t => Nat.find_min' (hex t)
    ⟨hd, (d : ℤ) • Pi.single t 1, hdS _, by simp, fun j hj => by
      simp [Pi.single_apply, (ne_of_lt hj).symm]⟩
  choose y hyS hyt hyz using fun t => (hm t).2
  have hmpos : ∀ t, 0 < m t := fun t => (hm t).1
  -- reduced pivot vectors
  let w : Fin k → Fin k → ℤ := fun t j => if j < t then y t j % d else y t j
  have hwS : ∀ t, w t ∈ S := by
    intro t
    have : w t = y t - (d : ℤ) • (fun j => if j < t then y t j / d else 0) := by
      funext j
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rw [Int.emod_def]
      · simp
    rw [this]
    exact S.sub_mem (hyS t) (hdS _)
  have hwt : ∀ t, w t t = m t := fun t => by simp [w, hyt, m]
  have hwz : ∀ t j, t < j → w t j = 0 := fun t j h => by
    simp [w, not_lt.2 h.le, hyz t j h]
  have hwb : ∀ t j, (w t j).natAbs ≤ d := by
    intro t j
    rcases lt_trichotomy j t with h | h | h
    · simp only [w, if_pos h]
      have h1 := Int.emod_nonneg (y t j) (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (y t j) (by exact_mod_cast hd : (0 : ℤ) < d)
      omega
    · subst h; rw [hwt]; simpa using hm_le j
    · rw [hwz t j h]; simp
  -- minimality and divisibility
  have hmin : ∀ t, ∀ x ∈ S, (∀ j, t < j → x j = 0) → 0 ≤ x t → x t < m t → x t = 0 := by
    intro t x hx hz h0 hlt
    by_contra hne
    have hpos : 0 < (x t).toNat := by omega
    have := Nat.find_min (hex t) (show (x t).toNat < m t by omega)
    exact this ⟨hpos, x, hx, by omega, hz⟩
  have hdiv : ∀ t, ∀ x ∈ S, (∀ j, t < j → x j = 0) → (m t : ℤ) ∣ x t := by
    intro t x hx hz
    have hmz : (0 : ℤ) < m t := by exact_mod_cast hmpos t
    have e := Int.emod_def (x t) (m t)
    have hzS : x - (x t / m t) • w t ∈ S := S.sub_mem hx (S.zsmul_mem (hwS t) _)
    have h := hmin t (x - (x t / m t) • w t) hzS (by
      intro j hj; simp [hz j hj, hwz t j hj]) (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt]
      have := Int.emod_nonneg (x t) hmz.ne'
      linarith) (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt]
      have := Int.emod_lt_of_pos (x t) hmz
      linarith)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwt] at h
    exact ⟨x t / m t, by linarith⟩
  -- the linear map
  let φ : (Fin k → ℤ) →+ (Fin k → ℤ) :=
    { toFun := fun c => ∑ i, c i • w i
      map_zero' := by simp
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib] }
  have hφS : ∀ c, φ c ∈ S := fun c => by
    show ∑ i, c i • w i ∈ S
    exact S.sum_mem fun i _ => S.zsmul_mem (hwS i) _
  let φS : (Fin k → ℤ) →+ S := AddMonoidHom.codRestrict φ S hφS
  have hφapp : ∀ c j, φ c j = ∑ i, c i * w i j := by
    intro c j; simp [φ, Finset.sum_apply]
  have hinj : Function.Injective φS := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc' : φ c = 0 := by
      have := congrArg Subtype.val hc; simpa [φS] using this
    by_contra hne
    have hne' : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
      by_contra h
      apply hne
      funext i
      by_contra hi
      exact h ⟨i, by simpa using hi⟩
    set i := (Finset.univ.filter fun i => c i ≠ 0).max' hne'
    have hi : c i ≠ 0 := by
      have := Finset.max'_mem _ hne'
      simpa using this
    have hmax : ∀ j, i < j → c j = 0 := by
      intro j hj
      by_contra hcj
      have := Finset.le_max' (Finset.univ.filter fun i => c i ≠ 0) j (by simp [hcj])
      exact absurd hj (not_lt.2 this)
    have h1 := congrFun hc' i
    rw [hφapp, Finset.sum_eq_single i] at h1
    · rw [hwt] at h1
      have : (m i : ℤ) ≠ 0 := by exact_mod_cast (hmpos i).ne'
      simp at h1
      rcases h1 with h1 | h1
      · exact hi h1
      · exact (hmpos i).ne' h1
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · rw [hwz j i h, mul_zero]
      · rw [hmax j h, zero_mul]
    · simp
  have hsurj : Function.Surjective φS := by
    have key : ∀ t : ℕ, ∀ x ∈ S, (∀ j : Fin k, t ≤ j.val → x j = 0) → ∃ c, φ c = x := by
      intro t
      induction t with
      | zero =>
        intro x _ hx
        refine ⟨0, ?_⟩
        funext j
        simp [hx j (Nat.zero_le _)]
      | succ t ih =>
        intro x hx hz
        by_cases ht : t < k
        · set T : Fin k := ⟨t, ht⟩
          obtain ⟨q, hq⟩ := hdiv T x hx (fun j hj => hz j (by
            have : t < j.val := hj
            omega))
          obtain ⟨c', hc'⟩ := ih (x - q • w T) (S.sub_mem hx (S.zsmul_mem (hwS T) q)) (by
            intro j hj
            rcases Nat.lt_or_eq_of_le hj with h | h
            · have hTj : T < j := h
              simp [hz j (by omega), hwz T j hTj]
            · have hjT : j = T := Fin.ext h.symm
              subst hjT
              simp [hwt, hq, mul_comm])
          refine ⟨c' + Pi.single T q, ?_⟩
          rw [map_add, hc']
          have : φ (Pi.single T q) = q • w T := by
            simp [φ, Pi.single_apply]
          rw [this]; abel
        · exact ih x hx (fun j hj => absurd j.isLt (by omega))
    intro x
    obtain ⟨c, hc⟩ := key k x.1 x.2 (fun j hj => absurd j.isLt (by omega))
    exact ⟨c, Subtype.ext hc⟩
  refine ⟨AddEquiv.ofBijective φS ⟨hinj, hsurj⟩, ?_⟩
  intro i j
  have : ((AddEquiv.ofBijective φS ⟨hinj, hsurj⟩) (Pi.single i 1)).val = w i := by
    show φ (Pi.single i 1) = w i
    simp [φ, Pi.single_apply]
  rw [this]
  exact hwb i j

lemma bits_le {n : ℕ} (z : ℤ) (hz : z.natAbs ≤ 2 ^ n) : integerBits z ≤ 2 * n + 5 := by
  unfold integerBits
  have : Nat.log2 (z.natAbs + 1) < n + 2 := by
    rw [Nat.log2_lt (by omega), pow_succ, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega
  omega

theorem solution :
    ∃ p : Polynomial ℕ, ∀ (k n : ℕ), 0 < k → 0 < n →
      ∀ (M : Set (Qubits n)) (A : ASPAction k n M) (a : Qubits n) (ha : a ∈ M),
        (stabilizer A a ha).FiniteIndex ∧
        (stabilizer A a ha).index ≤ Nat.card M ∧ Nat.card M ≤ 2 ^ n ∧
        ∃ b : (Fin k → ℤ) ≃+ stabilizer A a ha, latticeBasisBits b ≤ p.eval (n + k) := by
  refine ⟨2 * (Polynomial.X + 3) ^ 3, ?_⟩
  intro k n hk hn M A a ha
  set S := stabilizer A a ha
  -- orbit map on the quotient
  let f : (Fin k → ℤ) ⧸ S → M := fun q => ⟨A.run q.out a, A.preserves _ a ha⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have h' : A.run q₁.out a = A.run q₂.out a := congrArg Subtype.val h
    rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂]
    apply QuotientAddGroup.eq.2
    show A.run (-q₁.out + q₂.out) a = a
    rw [A.add _ _ a ha, ← h', ← A.add _ _ a ha, neg_add_cancel, A.zero a ha]
  haveI : Finite M := Subtype.finite
  haveI : Finite ((Fin k → ℤ) ⧸ S) := Finite.of_injective f hf
  have hfi : S.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have hidx : S.index ≤ Nat.card M := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_le_card_of_injective f hf
  have hcard : Nat.card M ≤ 2 ^ n := by
    calc Nat.card M ≤ Nat.card (Qubits n) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ n := by simp [Nat.card_eq_fintype_card]
  refine ⟨hfi, hidx, hcard, ?_⟩
  have hd : 0 < S.index := Nat.pos_of_ne_zero hfi.index_ne_zero
  obtain ⟨b, hb⟩ := tri_basis S S.index hd (fun g => by
    have := AddSubgroup.nsmul_index_mem S g
    simpa [natCast_zsmul] using this)
  refine ⟨b, ?_⟩
  have hbit : ∀ i j, integerBits ((b (Pi.single i (1 : ℤ))).val j) ≤ 2 * n + 5 :=
    fun i j => bits_le _ ((hb i j).trans (hidx.trans hcard))
  calc latticeBasisBits b ≤ ∑ _i : Fin k, ∑ _j : Fin k, (2 * n + 5) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbit i j
    _ = k * (k * (2 * n + 5)) := by simp
    _ ≤ (n + k + 3) ^ 2 * (2 * (n + k + 3)) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul (by nlinarith) (by omega)
    _ = (2 * (Polynomial.X + 3) ^ 3 : Polynomial ℕ).eval (n + k) := by
        simp; ring

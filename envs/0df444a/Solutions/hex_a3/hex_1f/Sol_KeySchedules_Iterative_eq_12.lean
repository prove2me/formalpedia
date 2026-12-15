-- Prove2me | solution 1 for KeySchedules.Iterative.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:16:00.855705+00:00
-- url     : https://prove2.me/submissions/bc55b522-56cd-47f0-82fa-b176f491a8b5

import Mathlib
import Definitions.hex_00.hex_bc.Def_KeySchedules_Iterative_Schedule

open KeySchedules.Iterative
lemma ks_path_of {S : Type} (r : ℕ) (s : S) (z : Fin r → S) (φ : Equiv.Perm S)
    (hφ : ∀ i, φ (pathInputs s z i) = z i) : statePath φ r s = z := by
  funext i
  obtain ⟨k, hk⟩ := i
  simp only [statePath]
  induction k with
  | zero =>
    have := hφ ⟨0, hk⟩
    simpa [pathInputs] using this
  | succ k ih =>
    have h1 := ih (by omega)
    have := hφ ⟨k+1, hk⟩
    simp only [pathInputs] at this
    rw [pow_succ', Equiv.Perm.mul_apply, h1]
    simpa using this

lemma ks_card_fiber {S G : Type} [Fintype G] [Fintype S] [DecidableEq S]
    (r : ℕ) (j : Fin r) (F : (Fin r → S) → S)
    (hF : ∀ z x, F (Function.update z j x) = F z) :
    (Finset.univ.filter (fun z : Fin r → S => z j = F z)).card * Fintype.card S
      = Fintype.card S ^ r := by
  have e : {z : Fin r → S // z j = F z} × S ≃ (Fin r → S) :=
    { toFun := fun p => Function.update p.1.1 j p.2
      invFun := fun y => (⟨Function.update y j (F y), by simp [hF]⟩, y j)
      left_inv := by
        rintro ⟨⟨z, hz⟩, x⟩
        simp only [Function.update_self, Prod.mk.injEq, Subtype.mk.injEq, and_true]
        rw [hF, Function.update_idem, ← hz, Function.update_eq_self]
      right_inv := by
        intro y
        simp }
  have := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at this
  simpa [Fintype.card_fun] using this

open Classical in
lemma ks_nongood {S : Type} [Fintype S] [DecidableEq S] (r : ℕ) (s : S) :
    (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card * Fintype.card S
      ≤ r * (r - 1) * Fintype.card S ^ r := by
  classical
  set n := Fintype.card S
  let A : Fin r → Fin r → Finset (Fin r → S) := fun i j =>
    Finset.univ.filter (fun z : Fin r → S => z j = z i)
  let C : Fin r → Finset (Fin r → S) := fun k =>
    Finset.univ.filter (fun z : Fin r → S => z k = (fun _ => s) z)
  let K : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => k.val + 1 < r)
  have hsub : Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z) ⊆
      (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j) ∪ K.biUnion C := by
    intro z hz
    replace hz : ¬ (Function.Injective (pathInputs s z) ∧ Function.Injective z) := by
      simpa [IsGood] using hz
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Iio,
      A, C, K, Finset.mem_filter]
    by_cases hzi : Function.Injective z
    · have ha : ¬ Function.Injective (pathInputs s z) := fun h => hz ⟨h, hzi⟩
      simp only [Function.Injective, not_forall] at ha
      obtain ⟨i, j, hij, hne⟩ := ha
      have key : ∀ i j : Fin r, i < j → pathInputs s z i = pathInputs s z j →
          (∃ j : Fin r, ∃ i, i < j ∧ z j = z i) ∨ (∃ k : Fin r, k.val + 1 < r ∧ z k = s) := by
        intro i j hlt heq
        simp only [pathInputs] at heq
        have hj : j.val ≠ 0 := by
          have : (i:ℕ) < j := hlt
          omega
        rw [dif_neg hj] at heq
        by_cases hi : i.val = 0
        · rw [dif_pos hi] at heq
          right
          exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, heq.symm⟩
        · rw [dif_neg hi] at heq
          left
          refine ⟨⟨j.val - 1, by omega⟩, ⟨i.val - 1, by omega⟩, ?_, heq.symm⟩
          show i.val - 1 < j.val - 1
          have : (i:ℕ) < j := hlt
          omega
      rcases lt_or_gt_of_ne hne with h | h
      · exact key i j h hij
      · exact key j i h hij.symm
    · simp only [Function.Injective, not_forall] at hzi
      obtain ⟨i, j, hij, hne⟩ := hzi
      left
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨j, i, h, hij.symm⟩
      · exact ⟨i, j, h, hij⟩
  have hA : ∀ i j : Fin r, i < j → (A i j).card * n = n ^ r := by
    intro i j hlt
    exact ks_card_fiber (G := S) r j (fun z => z i)
      (fun z x => by simp [Function.update_of_ne (ne_of_lt hlt)])
  have hC : ∀ k : Fin r, (C k).card * n = n ^ r := by
    intro k
    exact ks_card_fiber (G := S) r k (fun _ => s) (fun z x => rfl)
  have hK : K.card ≤ r - 1 := by
    have : K.card ≤ (Finset.range (r - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun k => k.val)
      · intro k hk
        simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
        simp; omega
      · intro x _ y _ hxy; exact Fin.ext hxy
    simpa using this
  have hsumj : (∑ j : Fin r, (j : ℕ)) * 2 = r * (r - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id_mul_two]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j) (K.biUnion C)
  have h3 : (Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j).card * n
      ≤ (∑ j : Fin r, (j : ℕ)) * n ^ r := by
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i hi => hA i j (Finset.mem_Iio.mp hi))]
    simp [Fin.card_Iio]
  have h4 : (K.biUnion C).card * n ≤ (r - 1) * n ^ r := by
    refine (Nat.mul_le_mul_right n Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ => hC k), Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hK
  have h5 : (∑ j : Fin r, (j : ℕ)) + (r - 1) ≤ r * (r - 1) := by
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r <;> simp_all
    · have : 2 * (r - 1) ≤ r * (r - 1) := Nat.mul_le_mul_right _ hr
      omega
  calc (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card * n
      ≤ ((Finset.univ.biUnion fun j => (Finset.Iio j).biUnion fun i => A i j).card
          + (K.biUnion C).card) * n := Nat.mul_le_mul_right n (h1.trans h2)
    _ ≤ (∑ j : Fin r, (j : ℕ)) * n ^ r + (r - 1) * n ^ r := by rw [add_mul]; omega
    _ ≤ r * (r - 1) * n ^ r := by rw [← add_mul]; exact Nat.mul_le_mul_right _ h5
lemma ks_sum_htilde {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    (r : ℕ) (Out : S → G) (hOut : IsBalanced Out) (h : (Fin r → G) → ℝ) :
    ∑ z : Fin r → S, htilde Out h z = (Fintype.card S : ℝ) ^ r * alphaMean h := by
  classical
  set m : ℕ := (Out ⁻¹' {(0:G)}).ncard
  have hfib : ∀ k : G, (Finset.univ.filter (fun x : S => Out x = k)).card = m := by
    intro k
    have h1 := hOut k
    have h2 := hOut 0
    have hG : 0 < Fintype.card G := Fintype.card_pos
    have : (Out ⁻¹' {k}).ncard = m := by
      have := h1.trans h2.symm
      exact Nat.eq_of_mul_eq_mul_right hG this
    rw [← this, ← Set.ncard_coe_finset]
    congr 1; ext x; simp
  have hcnt : ∀ k : Fin r → G,
      (Finset.univ.filter (fun z : Fin r → S => (fun i => Out (z i)) = k)).card = m ^ r := by
    intro k
    have : Finset.univ.filter (fun z : Fin r → S => (fun i => Out (z i)) = k)
        = Fintype.piFinset (fun i => Finset.univ.filter (fun x : S => Out x = k i)) := by
      ext z; simp [Fintype.mem_piFinset, funext_iff]
    rw [this, Fintype.card_piFinset]
    simp [hfib]
  have hsum : ∑ z : Fin r → S, htilde Out h z = (m : ℝ) ^ r * ∑ k, h k := by
    rw [← Finset.sum_fiberwise Finset.univ (fun z : Fin r → S => (fun i => Out (z i)))
      (fun z => htilde Out h z), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => h k)]
    · rw [Finset.sum_const, hcnt, nsmul_eq_mul]; push_cast; ring
    · intro z hz
      simp only [Finset.mem_filter] at hz
      simp [htilde, hz.2]
  rw [hsum, alphaMean]
  have hbal : (m : ℝ) * Fintype.card G = Fintype.card S := by exact_mod_cast hOut 0
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_fun, Fintype.card_fin, ← hbal]
  push_cast
  rw [mul_pow]
  field_simp
lemma ks_good_count {S : Type} [Fintype S] [DecidableEq S] (r : ℕ) (s : S) (z : Fin r → S)
    (hg : IsGood s z) :
    Fintype.card (Equiv.Perm S) ≤
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
        * Fintype.card S ^ r := by
  classical
  obtain ⟨ha, hz⟩ := hg
  set a := pathInputs s z
  have hr : r ≤ Fintype.card S := by
    simpa using Fintype.card_le_of_injective z hz
  let e : {x // x ∈ Set.range a} ≃ {x // x ∈ Set.range z} :=
    (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective z hz)
  let φ0 : Equiv.Perm S := e.extendSubtype
  have hφ0 : ∀ i, φ0 (a i) = z i := by
    intro i
    simp only [φ0]
    rw [Equiv.extendSubtype_apply_of_mem e (a i) ⟨i, rfl⟩]
    simp only [e, Equiv.trans_apply]
    rw [Equiv.ofInjective_symm_apply]
    rfl
  let T : Finset S := Finset.univ.image a
  have hT : T.card = r := by
    rw [Finset.card_image_of_injective _ ha]; simp
  let f : Equiv.Perm {x // x ∉ T} → Equiv.Perm S := fun σ => φ0 * Equiv.Perm.ofSubtype σ
  have hf : Function.Injective f := by
    intro σ τ hστ
    exact Equiv.Perm.ofSubtype_injective (mul_left_cancel hστ)
  have hmaps : ∀ σ, f σ ∈ Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z) := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply ks_path_of
    intro i
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem]
    · exact hφ0 i
    · simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_not]; exact ⟨i, rfl⟩
  have hcard : (Fintype.card S - r).factorial ≤
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card := by
    have h1 : Fintype.card (Equiv.Perm {x // x ∉ T}) = (Fintype.card S - r).factorial := by
      rw [Fintype.card_perm]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hT]
    rw [← h1, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn f (fun σ _ => hmaps σ) (fun x _ y _ h => hf h)
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial hr]
  calc (Fintype.card S - r).factorial * (Fintype.card S).descFactorial r
      ≤ (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
        * Fintype.card S ^ r :=
        Nat.mul_le_mul hcard (Nat.descFactorial_le_pow _ _)

theorem solution {S G : Type} [AddCommGroup G] [Fintype G] [Fintype S] [DecidableEq S]
    [Nonempty S] (r : ℕ) (hr : 1 ≤ r) (Out : S → G) (hOut : IsBalanced Out)
    (h : (Fin r → G) → ℝ) (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) :
    (∀ s : S,
      (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s)
        ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ)) ∧
    meanMu Out h ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
  classical
  have key : ∀ s : S,
      (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ∑ φ : Equiv.Perm S, h (KS Out r φ s)
        ≤ alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
    intro s
    set N : ℝ := (Fintype.card (Equiv.Perm S) : ℝ)
    set n : ℝ := (Fintype.card S : ℝ)
    set P : ℝ := n ^ r
    have hn : 0 < n := by simp [n, Fintype.card_pos]
    have hN : 0 < N := by simp [N, Fintype.card_pos]
    have hP : 0 < P := pow_pos hn r
    let c : (Fin r → S) → ℕ := fun z =>
      (Finset.univ.filter (fun φ : Equiv.Perm S => statePath φ r s = z)).card
    have hfib : ∑ φ : Equiv.Perm S, h (KS Out r φ s) = ∑ z, (c z : ℝ) * htilde Out h z := by
      rw [← Finset.sum_fiberwise Finset.univ (fun φ : Equiv.Perm S => statePath φ r s)
        (fun φ => h (KS Out r φ s))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_congr rfl (g := fun _ => htilde Out h z)]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro φ hφ
        simp only [Finset.mem_filter] at hφ
        rw [← hφ.2]; rfl
    have hcsum : ∑ z, (c z : ℝ) = N := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm S)))
        (t := Finset.univ) (f := fun φ => statePath φ r s) (by intro _ _; simp)
      simp only [N, c]
      rw [Finset.card_univ] at this
      exact_mod_cast this.symm
    have hpt : ∀ z, (c z : ℝ) * htilde Out h z ≤ N / P * htilde Out h z + ((c z : ℝ) - N / P)
        + N / P * (if IsGood s z then 0 else 1) := by
      intro z
      have hh0 : 0 ≤ htilde Out h z := h0 _
      have hh1 : htilde Out h z ≤ 1 := h1 _
      have hNP : 0 ≤ N / P := div_nonneg hN.le hP.le
      split_ifs with hg
      · have hc : N / P ≤ c z := by
          rw [div_le_iff₀ hP]
          have := ks_good_count r s z hg
          simp only [N, P, n, c]; exact_mod_cast this
        nlinarith
      · have hc : 0 ≤ (c z : ℝ) := by positivity
        nlinarith
    have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpt z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcsum,
      ← Finset.mul_sum, ← Finset.mul_sum, ks_sum_htilde r Out hOut h] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    have hng := ks_nongood r s
    have hng' : (Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card =
        ∑ z : Fin r → S, (if IsGood s z then (0:ℝ) else 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [← hng'] at hsum
    have hcastr : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]; simp
    have hng2 : ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ) * n
        ≤ (r : ℝ) * ((r : ℝ) - 1) * P := by
      rw [← hcastr]; simp only [P, n]; exact_mod_cast hng
    rw [hfib]
    replace hsum : ∑ z, (c z : ℝ) * htilde Out h z ≤ N / P * (P * alphaMean h) + (N - N)
        + N / P * ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ) := by
      refine hsum.trans (le_of_eq ?_)
      simp only [P, n, Fintype.card_fun, Fintype.card_fin]
      push_cast
      field_simp
    set M : ℝ := ((Finset.univ.filter (fun z : Fin r → S => ¬ IsGood s z)).card : ℝ)
    set A := alphaMean h
    have : N⁻¹ * (N / P * (P * A) + (N - N) + N / P * M) = A + M / P := by
      field_simp; ring
    calc N⁻¹ * ∑ z, (c z : ℝ) * htilde Out h z
        ≤ N⁻¹ * (N / P * (P * A) + (N - N) + N / P * M) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
      _ = A + M / P := this
      _ ≤ A + (r : ℝ) * ((r : ℝ) - 1) / n := by
          have : M / P ≤ (r : ℝ) * ((r : ℝ) - 1) / n := by
            rw [div_le_div_iff₀ hP hn]; exact hng2
          linarith
  refine ⟨key, ?_⟩
  have hn : (0:ℝ) < Fintype.card S := by simp [Fintype.card_pos]
  unfold meanMu avgX
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ s : S, ∑ φ : Equiv.Perm S,
        (Fintype.card (Equiv.Perm S) : ℝ)⁻¹ * ((Fintype.card S : ℝ)⁻¹ * h (KS Out r φ s))
      = ∑ s : S, (Fintype.card S : ℝ)⁻¹ * ((Fintype.card (Equiv.Perm S) : ℝ)⁻¹ *
          ∑ φ : Equiv.Perm S, h (KS Out r φ s)) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        ring
    _ ≤ ∑ s : S, (Fintype.card S : ℝ)⁻¹ *
          (alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ)) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (key s)
          (inv_nonneg.mpr hn.le))
    _ = alphaMean h + (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

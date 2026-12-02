-- Prove2me | solution 1 for LefebvreVariations.hermite_constant_four
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T19:25:20.137255+00:00
-- url     : https://prove2.me/submissions/fcea4c82-f0fe-4013-97d5-11c5a02b3a26

import Mathlib

set_option autoImplicit false
open scoped BigOperators

section Hermite4Helpers

/-- Pure polynomial core of γ₃³ ≤ 2 (3D Korkine-Zolotarev bound). -/
private lemma kz_three_algebra {a μ α β h2 : ℝ}
    (ha_pos : 0 < a) (hmu0 : 0 ≤ μ) (hmu1 : μ ≤ 1 / 2)
    (hmu_a : 1 ≤ μ ^ 2 + a) (hb0 : 0 ≤ β) (hb1 : β ≤ 1 / 2)
    (ha_lo : -(1 / 2) ≤ α) (ha_hi : α ≤ 1 / 2)
    (hproj : a ≤ β ^ 2 * a + h2)
    (h1 : 1 ≤ α ^ 2 + β ^ 2 * a + h2)
    (h2_ineq : 1 ≤ (α - μ) ^ 2 + (1 - β) ^ 2 * a + h2)
    (h3 : 1 ≤ (α - μ + 1) ^ 2 + (1 - β) ^ 2 * a + h2) :
    1 / 2 ≤ a * h2 := by
  by_cases ha_big : 2 / 3 ≤ a ^ 2
  · have hb2 : β ^ 2 ≤ 1 / 4 := by nlinarith only [hb0, hb1]
    have hba : β ^ 2 * a ≤ 1 / 4 * a := by nlinarith only [hb2, ha_pos]
    have hhb : 3 / 4 * a ≤ h2 := by linarith only [hproj, hba]
    nlinarith only [ha_pos, ha_big, hhb]
  · push Not at ha_big
    have hmu2 : μ ^ 2 ≤ 1 / 4 := by nlinarith only [hmu0, hmu1]
    have ha34 : 3 / 4 ≤ a := by linarith only [hmu_a, hmu2]
    have ha1 : a ≤ 1 := by nlinarith only [ha_pos, ha_big]
    set w := μ - μ ^ 2
    have hw_lo : 1 - a ≤ w := by nlinarith only [hmu0, hmu1, hmu_a]
    have hw_hi : w ≤ 1 / 4 := by nlinarith only [hmu0, hmu1]
    have haw : (a - w) ^ 2 ≤ 3 * a - 2 := by
      have hlo : (a - 1 / 4) ^ 2 ≤ 3 * a - 2 := by nlinarith only [ha34, ha1]
      have hhi : (2 * a - 1) ^ 2 ≤ 3 * a - 2 := by nlinarith only [ha34, ha1]
      have h1' : a - 1 / 4 ≤ a - w := by linarith only [hw_hi]
      have h2' : a - w ≤ 2 * a - 1 := by linarith only [hw_lo]
      have hprod : ((a - w) - (a - 1 / 4)) * ((2 * a - 1) - (a - w)) ≥ 0 := by nlinarith only [h1', h2']
      nlinarith only [hlo, hhi, h1', h2', hprod]
    have hmin_beta : ∀ c : ℝ, 1 ≤ c ^ 2 + (1 - β) ^ 2 * a + h2 →
        4 * a - (4 * a * α ^ 2 + (a + c ^ 2 - α ^ 2) ^ 2) ≤ 4 * a * h2 := by
      intro c hc
      set b0 := (a + c ^ 2 - α ^ 2) / (2 * a)
      have hb0_eq : 2 * a * b0 = a + c ^ 2 - α ^ 2 := mul_div_cancel₀ _ (by linarith only [ha_pos])
      by_cases hbb : β ≤ b0
      · have hb0_nn : 0 ≤ b0 := le_trans hb0 hbb
        have hsq : β ^ 2 ≤ b0 ^ 2 := by nlinarith only [hb0, hbb, hb0_nn]
        have h4a : 4 * a * (β ^ 2 * a) ≤ (2 * a * b0) ^ 2 := by
          have : (2 * a * b0) ^ 2 - 4 * a * (β ^ 2 * a) = 4 * a ^ 2 * (b0 ^ 2 - β ^ 2) := by ring
          nlinarith only [this, hsq, ha_pos]
        rw [hb0_eq] at h4a
        nlinarith only [h1, h4a, ha_pos]
      · push Not at hbb
        have h1mb : 0 ≤ 1 - β := by linarith only [hb1]
        have h1mb0 : 1 - β ≤ 1 - b0 := by linarith only [hbb]
        have hsq : (1 - β) ^ 2 ≤ (1 - b0) ^ 2 := by nlinarith only [h1mb, h1mb0]
        have hident : 4 * a * c ^ 2 + (2 * a * (1 - b0)) ^ 2 = 4 * a * α ^ 2 + (a + c ^ 2 - α ^ 2) ^ 2 := by
          have : 2 * a * (1 - b0) = 2 * a - (a + c ^ 2 - α ^ 2) := by linarith only [hb0_eq]
          rw [this]; ring
        have h4a : 4 * a * ((1 - β) ^ 2 * a) ≤ (2 * a * (1 - b0)) ^ 2 := by
          have : (2 * a * (1 - b0)) ^ 2 - 4 * a * ((1 - β) ^ 2 * a) = 4 * a ^ 2 * ((1 - b0) ^ 2 - (1 - β) ^ 2) := by ring
          nlinarith only [this, hsq, ha_pos]
        nlinarith only [hc, h4a, hident, ha_pos]
    by_cases hα : μ - 1 / 2 ≤ α
    · have hbd := hmin_beta (α - μ) h2_ineq
      have hdiff : a + (a - w) ^ 2 - (4 * a * α ^ 2 + (a + (α - μ) ^ 2 - α ^ 2) ^ 2) =
          4 * (a + μ ^ 2) * (1 / 2 - α) * (α - (μ - 1 / 2)) := by
        dsimp [w]; ring
      have hnn : 0 ≤ 4 * (a + μ ^ 2) * (1 / 2 - α) * (α - (μ - 1 / 2)) := by
        have : 0 ≤ a + μ ^ 2 := by positivity
        have : 0 ≤ 1 / 2 - α := by linarith only [ha_hi]
        have : 0 ≤ α - (μ - 1 / 2) := by linarith only [hα]
        positivity
      linarith only [hbd, hdiff, hnn, haw]
    · push Not at hα
      have hbd := hmin_beta (α - μ + 1) h3
      have hdiff : a + (a - w) ^ 2 - (4 * a * α ^ 2 + (a + (α - μ + 1) ^ 2 - α ^ 2) ^ 2) =
          4 * (a + (1 - μ) ^ 2) * (α + 1 / 2) * ((μ - 1 / 2) - α) := by
        dsimp [w]; ring
      have hnn : 0 ≤ 4 * (a + (1 - μ) ^ 2) * (α + 1 / 2) * ((μ - 1 / 2) - α) := by
        have : 0 ≤ a + (1 - μ) ^ 2 := by positivity
        have : 0 ≤ α + 1 / 2 := by linarith only [ha_lo]
        have : 0 ≤ (μ - 1 / 2) - α := by linarith only [hα]
        positivity
      linarith only [hbd, hdiff, hnn, haw]

/-- Any primitive integer vector z ∈ ℤⁿ (n ≥ 1) is the 0-th column of a unimodular matrix U ∈ GL_n(ℤ). -/
private lemma exists_unimodular_first_col {n : ℕ} [NeZero n] :
    ∀ (z : Fin n → ℤ), Finset.univ.gcd (fun i => (z i).natAbs) = 1 →
      ∃ U : Matrix (Fin n) (Fin n) ℤ, |U.det| = 1 ∧ ∀ i : Fin n, U i 0 = z i := by
  intro z hgcd
  generalize hS : (∑ i : Fin n, (z i).natAbs) = S
  induction S using Nat.strong_induction_on generalizing z with
  | _ S ih =>
    have hSpos : 1 ≤ S := by
      by_contra h0
      have hS0 : S = 0 := by omega
      rw [hS0, Finset.sum_eq_zero_iff] at hS
      have : Finset.univ.gcd (fun i : Fin n => (z i).natAbs) = 0 :=
        Finset.gcd_eq_zero_iff.mpr fun i _ => hS i (Finset.mem_univ i)
      omega
    by_cases hS1 : S = 1
    · have hex : ∃ k : Fin n, (z k).natAbs = 1 ∧ ∀ i : Fin n, i ≠ k → z i = 0 := by
        have hex1 : ∃ k : Fin n, (z k).natAbs ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ i : Fin n, (z i).natAbs = 0 := Finset.sum_eq_zero fun i _ => hall i
          omega
        obtain ⟨k, hk⟩ := hex1
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin n => (z i).natAbs) (Finset.mem_univ k)
        have hk1 : (z k).natAbs = 1 := by omega
        have hrest : ∑ i ∈ Finset.univ.erase k, (z i).natAbs = 0 := by omega
        refine ⟨k, hk1, fun i hi => Int.natAbs_eq_zero.mp ?_⟩
        exact (Finset.sum_eq_zero_iff.mp hrest) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      obtain ⟨k, hk1, hzero⟩ := hex
      let σ : Equiv.Perm (Fin n) := Equiv.swap 0 k
      have hσ_inv : ∀ x : Fin n, σ (σ x) = x := fun x => by
        dsimp [σ]; rw [← Equiv.Perm.mul_apply, Equiv.swap_mul_self, Equiv.Perm.one_apply]
      let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
        if j = 0 then z i else if i = σ j then 1 else 0
      refine ⟨U, ?_, fun i => by simp [U]⟩
      let P : Matrix (Fin n) (Fin n) ℤ := σ.permMatrix ℤ
      have hcol : U = P * Matrix.diagonal (fun j : Fin n => if j = 0 then z k else 1) := by
        ext i j
        rw [Matrix.mul_diagonal]
        have hP : P i j = if σ i = j then (1 : ℤ) else 0 := by
          by_cases h : σ i = j
          · subst h; simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
          · simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        rw [hP]
        have hiff : (if σ i = j then (1 : ℤ) else 0) = (if i = σ j then 1 else 0) := by
          by_cases h1 : σ i = j <;> by_cases h2 : i = σ j
          · rw [if_pos h1, if_pos h2]
          · exfalso; exact h2 (by rw [← h1, hσ_inv])
          · exfalso; exact h1 (by rw [h2, hσ_inv])
          · rw [if_neg h1, if_neg h2]
        rw [hiff]
        by_cases hj : j = 0
        · subst hj
          have hσ0 : σ 0 = k := Equiv.swap_apply_left 0 k
          rw [hσ0]
          by_cases hik : i = k
          · subst hik; simp [U]
          · simp [U, hik, hzero i hik]
        · by_cases hi : i = σ j
          · subst hi; simp [U, hj]
          · simp [U, hj, hi]
      have hdetU : U.det = P.det * z k := by
        rw [hcol, Matrix.det_mul, Matrix.det_diagonal]
        have hprod : (∏ j : Fin n, if j = (0 : Fin n) then z k else 1) = z k := by
          simp
        rw [hprod]
      have hdetP : |P.det| = 1 := by
        rw [Matrix.det_permutation]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      have hzk : |z k| = 1 := by
        rcases Int.natAbs_eq_iff.mp hk1 with h | h <;> simp [h]
      rw [hdetU, abs_mul, hdetP, hzk, one_mul]
    · have htwo : ∃ i j : Fin n, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 := by
        by_contra hno; push Not at hno
        have hex1 : ∃ k : Fin n, z k ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ i : Fin n, (z i).natAbs = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
          omega
        obtain ⟨k, hk⟩ := hex1
        have hother : ∀ i : Fin n, i ≠ k → z i = 0 := fun i hi => by
          by_contra hzi; exact hk (hno i k hi hzi)
        have hsum_eq : ∑ i : Fin n, (z i).natAbs = (z k).natAbs := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have : ∑ i ∈ Finset.univ.erase k, (z i).natAbs = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [hother i (Finset.mem_erase.mp hi).1]
          omega
        have hgcd_eq : (z k).natAbs ∣ 1 := by
          rw [← hgcd]
          refine Finset.dvd_gcd fun i _ => ?_
          by_cases hik : i = k
          · subst hik; exact dvd_refl _
          · simp [hother i hik]
        have : (z k).natAbs = 1 := Nat.eq_one_of_dvd_one hgcd_eq
        omega
      obtain ⟨i₀, j₀, hne₀, hi₀, hj₀⟩ := htwo
      have hpair : ∃ i j : Fin n, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 ∧ (z j).natAbs ≤ (z i).natAbs := by
        by_cases hle : (z j₀).natAbs ≤ (z i₀).natAbs
        · exact ⟨i₀, j₀, hne₀, hi₀, hj₀, hle⟩
        · exact ⟨j₀, i₀, hne₀.symm, hj₀, hi₀, by omega⟩
      obtain ⟨i, j, hne, hzi, hzj, hle⟩ := hpair
      let s : ℤ := if (0 < z i ∧ 0 < z j) ∨ (z i < 0 ∧ z j < 0) then 1 else -1
      have hlt : (z i - s * z j).natAbs < (z i).natAbs := by
        dsimp [s]; split_ifs <;> omega
      let z' : Fin n → ℤ := Function.update z i (z i - s * z j)
      have hS' : ∑ k : Fin n, (z' k).natAbs < S := by
        rw [← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i, (z' k).natAbs =
            ∑ k ∈ Finset.univ.erase i, (z k).natAbs :=
          Finset.sum_congr rfl fun k hk => by simp [z', (Finset.mem_erase.mp hk).1]
        have hzi' : (z' i).natAbs = (z i - s * z j).natAbs := by simp [z']
        omega
      have hgcd' : Finset.univ.gcd (fun k : Fin n => (z' k).natAbs) = 1 := by
        set g := Finset.univ.gcd (fun k : Fin n => (z' k).natAbs)
        have hgdvd : ∀ k : Fin n, (g : ℤ) ∣ z k := by
          intro k
          by_cases hki : k = i
          · subst hki
            have h1 : (g : ℤ) ∣ z' k := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ k))
            have h2 : (g : ℤ) ∣ z' j := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j))
            simp only [z', Function.update_self, Function.update_of_ne hne.symm] at h1 h2
            have h3 : (g : ℤ) ∣ (z k - s * z j) + s * z j := dvd_add h1 (dvd_mul_of_dvd_right h2 s)
            simpa using h3
          · have h1 : (g : ℤ) ∣ z' k := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ k))
            simpa [z', hki] using h1
        have hgdvd1 : g ∣ 1 := by
          rw [← hgcd]
          exact Finset.dvd_gcd fun k _ => Int.natCast_dvd.mp (hgdvd k)
        exact Nat.eq_one_of_dvd_one hgdvd1
      obtain ⟨U', hU'det, hU'col⟩ := ih _ hS' z' hgcd' rfl
      let E : Matrix (Fin n) (Fin n) ℤ := Matrix.transvection i j s
      have hEdet : E.det = 1 := Matrix.det_transvection_of_ne i j hne s
      refine ⟨E * U', ?_, fun k => ?_⟩
      · rw [Matrix.det_mul, hEdet, one_mul]; exact hU'det
      · have hmul : (E * U') k 0 = U' k 0 + (if k = i then s * U' j 0 else 0) := by
          rw [Matrix.mul_apply]
          simp only [E, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
          have hterm : ∀ x : Fin n,
              ((if k = x then (1 : ℤ) else 0) + (if i = k ∧ j = x then s else 0)) * U' x 0 =
              (if x = k then U' k 0 else 0) + (if x = j then (if k = i then s * U' j 0 else 0) else 0) := by
            intro x
            by_cases hxk : x = k
            · subst hxk
              by_cases hxj : x = j
              · subst hxj
                by_cases hxi : x = i
                · subst hxi; simp; ring
                · simp [hxi, Ne.symm hxi]
              · by_cases hxi : x = i
                · subst hxi; simp [hxj, Ne.symm hxj]
                · simp [hxj, Ne.symm hxi]
            · rw [if_neg (Ne.symm hxk), if_neg hxk, zero_add]
              by_cases hxj : x = j
              · subst hxj
                by_cases hki : k = i
                · subst hki; simp
                · simp [hki, Ne.symm hki]
              · simp [hxj, Ne.symm hxj]
          rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, if_true]
        rw [hmul, hU'col k, hU'col j]
        by_cases hki : k = i
        · subst hki
          rw [if_pos rfl]
          simp only [z', Function.update_self, Function.update_of_ne hne.symm]
          ring
        · simp only [z', Function.update_of_ne hki, if_neg hki, add_zero]

private lemma exists_shortest_vec {n : ℕ} [NeZero n]
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ z₀ : Fin n → ℤ, z₀ ≠ 0 ∧
      Finset.univ.gcd (fun i => (z₀ i).natAbs) = 1 ∧
      ∀ z : Fin n → ℤ, z ≠ 0 → ‖∑ i, z₀ i • b i‖ ≤ ‖∑ i, z i • b i‖ := by
  let M : ℝ := ‖b 0‖
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  set C : ℝ := ‖T‖ + 1
  have hCpos : 0 < C := by positivity
  have hC : ∀ v : EuclideanSpace ℝ (Fin n), ‖b.equivFun v‖ ≤ C * ‖v‖ := fun v =>
    (T.le_opNorm v).trans (by nlinarith [norm_nonneg v])
  let B : ℤ := ⌈C * M⌉ + 1
  let box : Finset (Fin n → ℤ) :=
    (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-B) B)).filter (fun z => z ≠ 0)
  have hmem_e0 : (Pi.single (0 : Fin n) (1 : ℤ) : Fin n → ℤ) ∈ box := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, fun h => by have := congrFun h 0; simp at this⟩
    rw [Finset.mem_Icc]
    have hB1 : 1 ≤ B := by
      have : 0 ≤ C * M := mul_nonneg hCpos.le (norm_nonneg _)
      have : 0 ≤ ⌈C * M⌉ := Int.ceil_nonneg this
      omega
    by_cases hi : i = 0
    · subst hi; simp; omega
    · simp [hi]; omega
  obtain ⟨z₀, hz₀box, hz₀min⟩ := Finset.exists_min_image box (fun z => ‖∑ i, z i • b i‖) ⟨_, hmem_e0⟩
  have hz₀ne : z₀ ≠ 0 := (Finset.mem_filter.mp hz₀box).2
  have hmin : ∀ z : Fin n → ℤ, z ≠ 0 → ‖∑ i, z₀ i • b i‖ ≤ ‖∑ i, z i • b i‖ := by
    intro z hz
    by_cases hle : ‖∑ i, z i • b i‖ ≤ M
    · refine hz₀min z ?_
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, hz⟩
      rw [Finset.mem_Icc]
      have hrepr : b.equivFun (∑ j, z j • b j) i = (z i : ℝ) := by
        have : ∑ j, z j • b j = ∑ j, (z j : ℝ) • b j := by
          refine Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℝ (z j) (b j)).symm
        rw [this, map_sum, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply,
          Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have habs : |(z i : ℝ)| ≤ C * M := by
        calc |(z i : ℝ)| = ‖b.equivFun (∑ j, z j • b j) i‖ := by rw [hrepr, Real.norm_eq_abs]
          _ ≤ ‖b.equivFun (∑ j, z j • b j)‖ := norm_le_pi_norm _ i
          _ ≤ C * ‖∑ j, z j • b j‖ := hC _
          _ ≤ C * M := mul_le_mul_of_nonneg_left hle hCpos.le
      have hCM : C * M ≤ (⌈C * M⌉ : ℝ) := Int.le_ceil _
      have i1 : -B < z i := by
        have : -((B : ℤ) : ℝ) < (z i : ℝ) := by
          have : (B : ℝ) = (⌈C * M⌉ : ℝ) + 1 := by exact_mod_cast rfl
          linarith [(abs_le.mp habs).1]
        exact_mod_cast this
      have i2 : z i < B := by
        have : (z i : ℝ) < ((B : ℤ) : ℝ) := by
          have : (B : ℝ) = (⌈C * M⌉ : ℝ) + 1 := by exact_mod_cast rfl
          linarith [(abs_le.mp habs).2]
        exact_mod_cast this
      omega
    · push Not at hle
      have h0le : ‖∑ i, z₀ i • b i‖ ≤ M := by
        have := hz₀min (Pi.single 0 1) hmem_e0
        simpa [M, Pi.single_apply] using this
      linarith
  have hgcd : Finset.univ.gcd (fun i => (z₀ i).natAbs) = 1 := by
    set g := Finset.univ.gcd (fun i => (z₀ i).natAbs)
    have hgpos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      apply hz₀ne; ext i
      have hdvd : g ∣ (z₀ i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      rw [hg0, zero_dvd_iff] at hdvd; exact Int.natAbs_eq_zero.mp hdvd
    let y : Fin n → ℤ := fun i => z₀ i / (g : ℤ)
    have hzy : ∀ i, z₀ i = (g : ℤ) * y i := fun i => by
      have hdvd : (g : ℤ) ∣ z₀ i :=
        Int.natCast_dvd.mpr (Finset.gcd_dvd (s := Finset.univ) (f := fun j => (z₀ j).natAbs) (Finset.mem_univ i))
      exact (Int.mul_ediv_cancel' hdvd).symm
    have hyne : y ≠ 0 := by
      intro h0; apply hz₀ne; ext i; rw [hzy i, congrFun h0 i]; simp
    have hnorm_eq : ‖∑ i, z₀ i • b i‖ = (g : ℝ) * ‖∑ i, y i • b i‖ := by
      have hsum : ∑ i, z₀ i • b i = (g : ℝ) • ∑ i, y i • b i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hzy i, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, Int.cast_natCast, mul_smul]
      rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hgpos)]
    have hynorm_pos : 0 < ‖∑ i, y i • b i‖ := by
      rw [norm_pos_iff]
      intro h0
      have hlin : ∑ i, (y i : ℝ) • b i = 0 := by
        simpa only [Int.cast_smul_eq_zsmul] using h0
      apply hyne; ext i
      have := congrArg (fun v => b.repr v i) hlin
      simp [map_sum, Finsupp.single_apply] at this
      rw [Pi.zero_apply]
      exact_mod_cast this
    have hle := hmin y hyne
    rw [hnorm_eq] at hle
    have hg1 : (g : ℝ) ≤ 1 := by nlinarith
    have : g ≤ 1 := by exact_mod_cast hg1
    omega
  exact ⟨z₀, hz₀ne, hgcd, hmin⟩

private lemma det_abs_orthonormal {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin n))
    (hq : Orthonormal ℝ q) :
    |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det q| = 1 := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Q : Matrix (Fin n) (Fin n) ℝ := e.toMatrix q
  have hQij : ∀ i j, Q i j = (q j) i := fun i j => by
    simp [Q, e, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have horth : Q.transpose * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hQij]
    have hinner : inner ℝ (q i) (q j) = ∑ k : Fin n, (q i) k * (q j) k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [← hinner, orthonormal_iff_ite.mp hq i j]
  have hsq : Q.det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    nlinarith
  rw [Module.Basis.det_apply]
  have : Q.det = 1 ∨ Q.det = -1 := sq_eq_one_iff.mp hsq
  rcases this with h1 | h1 <;> rw [h1] <;> norm_num

private lemma unimodular_basis_change {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1) :
    ∃ b' : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ j, b' j = ∑ i, U i j • b i) ∧
      |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b'| =
        |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| ∧
      (∀ z' : Fin n → ℤ, z' ≠ 0 → ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∑ j, z' j • b' j = ∑ i, z i • b i) ∧
      (∀ z : Fin n → ℤ, z ≠ 0 → ∃ z' : Fin n → ℤ, z' ≠ 0 ∧ ∑ j, z' j • b' j = ∑ i, z i • b i) := by
  let UR : Matrix (Fin n) (Fin n) ℝ := U.map (Int.cast : ℤ → ℝ)
  have hURdet : |UR.det| = 1 := by
    have : UR.det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
    rw [this]; exact_mod_cast hU
  have hURne : UR.det ≠ 0 := by intro h; rw [h, abs_zero] at hURdet; norm_num at hURdet
  let f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toLin b b UR).equivOfDetNeZero (by rwa [LinearMap.det_toLin])
  let b' := b.map f
  have hb'j : ∀ j, b' j = ∑ i, U i j • b i := by
    intro j
    change Matrix.toLin b b UR (b j) = ∑ i, U i j • b i
    rw [Matrix.toLin_apply, Module.Basis.repr_self]
    have hmv : Matrix.mulVec UR (Finsupp.single j 1) = fun i => UR i j := by
      ext i; simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [hmv]
    change ∑ i, UR i j • b i = ∑ i, U i j • b i
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [UR, Int.cast_smul_eq_zsmul]
  let Uinv : Matrix (Fin n) (Fin n) ℤ := U.det • U.adjugate
  have hUinv_mul : Uinv * U = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    have hsq : U.det * U.det = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU with h1 | h1 <;> simp [h1]
    rw [hsq, one_smul]
  have hU_mul_inv : U * Uinv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    have hsq : U.det * U.det = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU with h1 | h1 <;> simp [h1]
    rw [hsq, one_smul]
  refine ⟨b', hb'j, ?_, ?_, ?_⟩
  · let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    have hmat : e.toMatrix b' = e.toMatrix b * UR := by
      ext i j
      rw [Module.Basis.toMatrix_apply, hb'j j, Matrix.mul_apply]
      have hlin : ∑ k, U k j • b k = ∑ k, (U k j : ℝ) • b k :=
        Finset.sum_congr rfl fun k _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
      rw [hlin, map_sum]
      simp [Module.Basis.toMatrix_apply, UR, mul_comm]
    rw [Module.Basis.det_apply, Module.Basis.det_apply, hmat, Matrix.det_mul, abs_mul, hURdet, mul_one]
  · intro z' hz'
    let z : Fin n → ℤ := U.mulVec z'
    have hzeq : ∑ j, z' j • b' j = ∑ i, z i • b i := by
      calc ∑ j, z' j • b' j = ∑ j, z' j • ∑ i, U i j • b i := Finset.sum_congr rfl fun j _ => by rw [hb'j j]
        _ = ∑ j, ∑ i, (U i j * z' j) • b i := Finset.sum_congr rfl fun j _ => by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]
        _ = ∑ i, ∑ j, (U i j * z' j) • b i := Finset.sum_comm
        _ = ∑ i, z i • b i := Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_smul]; rfl
    have hzne : z ≠ 0 := by
      intro h0; apply hz'
      have : Uinv.mulVec z = z' := by
        dsimp [z]; rw [Matrix.mulVec_mulVec, hUinv_mul, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this; exact this.symm
    exact ⟨z, hzne, hzeq⟩
  · intro z hz
    let z' : Fin n → ℤ := Uinv.mulVec z
    have hzeq : ∑ j, z' j • b' j = ∑ i, z i • b i := by
      have hUz : U.mulVec z' = z := by
        dsimp [z']; rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
      calc ∑ j, z' j • b' j = ∑ j, z' j • ∑ i, U i j • b i := Finset.sum_congr rfl fun j _ => by rw [hb'j j]
        _ = ∑ j, ∑ i, (U i j * z' j) • b i := Finset.sum_congr rfl fun j _ => by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]
        _ = ∑ i, ∑ j, (U i j * z' j) • b i := Finset.sum_comm
        _ = ∑ i, (U.mulVec z' i) • b i := Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul]; rfl
        _ = ∑ i, z i • b i := by rw [hUz]
    have hz'ne : z' ≠ 0 := by
      intro h0; apply hz
      have : U.mulVec z' = z := by
        dsimp [z']; rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this; exact this.symm
    exact ⟨z', hz'ne, hzeq⟩

private lemma dual_basis_exists {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ b' : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i j, inner ℝ (b' i) (b j) = if i = j then 1 else 0) ∧
      |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b'| =
        |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b|⁻¹ := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B : Matrix (Fin n) (Fin n) ℝ := e.toMatrix b
  have hBdet : B.det ≠ 0 := by
    have hmul := congrArg Matrix.det (Module.Basis.toMatrix_mul_toMatrix_flip e b)
    rw [Matrix.det_mul, Matrix.det_one] at hmul
    intro h0; change B.det = 0 at h0; rw [h0, zero_mul] at hmul; norm_num at hmul
  let Bstar : Matrix (Fin n) (Fin n) ℝ := B⁻¹.transpose
  have hBs_det : Bstar.det = B.det⁻¹ := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hBs_ne : Bstar.det ≠ 0 := by rw [hBs_det]; exact inv_ne_zero hBdet
  let f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toLin e e Bstar).equivOfDetNeZero (by rwa [LinearMap.det_toLin])
  let b' := e.map f
  have hbj : ∀ j k, (b' j) k = Bstar k j := by
    intro j k
    change (Matrix.toLin e e Bstar (e j)) k = Bstar k j
    rw [Matrix.toLin_apply, Module.Basis.repr_self]
    have h1 : Matrix.mulVec Bstar (Finsupp.single j 1) = fun i => Bstar i j := by
      ext i; simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [h1]; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hbj_b : ∀ j k, (b j) k = B k j := fun j k => by
    simp [B, e, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  refine ⟨b', ?_, ?_⟩
  · intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h1 : (b j).ofLp ⬝ᵥ star (b' i).ofLp = (Bstar.transpose * B) i j := by
      rw [Matrix.mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hbj i k, hbj_b j k, mul_comm]
    rw [h1]
    have hmul : Bstar.transpose * B = 1 := by
      simp only [Bstar, Matrix.transpose_transpose]
      exact Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBdet)
    rw [hmul, Matrix.one_apply]
  · have hmat : e.toMatrix b' = Bstar := by
      ext i j; rw [Module.Basis.toMatrix_apply]
      simpa [e, EuclideanSpace.basisFun_repr] using hbj j i
    rw [Module.Basis.det_apply, Module.Basis.det_apply, hmat, hBs_det, abs_inv]

private lemma det_abs_eq_inner_matrix {n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin n)) (hq : Orthonormal ℝ q)
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| =
      |(Matrix.of fun i j : Fin n => inner ℝ (q i) (b j)).det| := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Q : Matrix (Fin n) (Fin n) ℝ := e.toMatrix q
  let B : Matrix (Fin n) (Fin n) ℝ := e.toMatrix b
  have hQij : ∀ i j, Q i j = (q j) i := fun i j => by
    simp [Q, e, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hBij : ∀ i j, B i j = (b j) i := fun i j => by
    simp [B, e, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hmul : Q.transpose * B = Matrix.of fun i j => inner ℝ (q i) (b j) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hQij, hBij, mul_comm]
  have hQdet : |Q.det| = 1 := by
    have := det_abs_orthonormal q hq
    rwa [Module.Basis.det_apply] at this
  rw [← hmul, Matrix.det_mul, Matrix.det_transpose, abs_mul, hQdet, one_mul, Module.Basis.det_apply]

private lemma norm_sq_three_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) (x y z : ℝ) :
    ‖x • u + y • v + z • w‖ ^ 2 = x ^ 2 * ‖u‖ ^ 2 + y ^ 2 * ‖v‖ ^ 2 + z ^ 2 * ‖w‖ ^ 2 := by
  have h1 : ‖x • u + y • v + z • w‖ ^ 2 = inner ℝ (x • u + y • v + z • w) (x • u + y • v + z • w) :=
    (real_inner_self_eq_norm_sq _).symm
  rw [h1]
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, huv, huw, hvw, hvu, hwu, hwv, real_inner_self_eq_norm_sq]
  ring

private lemma gram_schmidt_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 3 → E) (hv : LinearIndependent ℝ v) :
    ∃ (q0 q1 q2 : E) (a00 a01 a11 a02 a12 a22 : ℝ),
      ‖q0‖ = 1 ∧ ‖q1‖ = 1 ∧ ‖q2‖ = 1 ∧
      inner ℝ q0 q1 = 0 ∧ inner ℝ q0 q2 = 0 ∧ inner ℝ q1 q2 = 0 ∧
      0 < a00 ∧ 0 < a11 ∧ 0 < a22 ∧
      v 0 = a00 • q0 ∧
      v 1 = a01 • q0 + a11 • q1 ∧
      v 2 = a02 • q0 + a12 • q1 + a22 • q2 := by
  have hv0 : v 0 ≠ 0 := hv.ne_zero 0
  set a00 := ‖v 0‖
  have ha00 : 0 < a00 := norm_pos_iff.mpr hv0
  let q0 := a00⁻¹ • v 0
  have hq0n : ‖q0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha00), inv_mul_cancel₀ ha00.ne']
  have hq0i : inner ℝ q0 q0 = 1 := by rw [real_inner_self_eq_norm_sq, hq0n]; norm_num
  have hv0eq : v 0 = a00 • q0 := by simp [q0, smul_smul, mul_inv_cancel₀ ha00.ne']
  set a01 := inner ℝ q0 (v 1)
  let u1 := v 1 - a01 • q0
  have hu1ne : u1 ≠ 0 := by
    intro h0
    have hv1 : v 1 = a01 • q0 := sub_eq_zero.mp h0
    let c : Fin 3 → ℝ := fun i => match i with | 0 => a01 * a00⁻¹ | 1 => -1 | 2 => 0
    have hcomb : ∑ i : Fin 3, c i • v i = 0 := by
      rw [Fin.sum_univ_three]
      change (a01 * a00⁻¹) • v 0 + (-1 : ℝ) • v 1 + (0 : ℝ) • v 2 = 0
      rw [zero_smul, add_zero, hv1, hv0eq, smul_smul, mul_assoc, inv_mul_cancel₀ ha00.ne', mul_one]
      module
    have hzero := Fintype.linearIndependent_iff.mp hv c hcomb 1
    change (-1 : ℝ) = 0 at hzero
    norm_num at hzero
  set a11 := ‖u1‖
  have ha11 : 0 < a11 := norm_pos_iff.mpr hu1ne
  let q1 := a11⁻¹ • u1
  have hq1n : ‖q1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha11), inv_mul_cancel₀ ha11.ne']
  have hq1i : inner ℝ q1 q1 = 1 := by rw [real_inner_self_eq_norm_sq, hq1n]; norm_num
  have hq0q1 : inner ℝ q0 q1 = 0 := by
    simp only [q1, u1, inner_smul_right, inner_sub_right, hq0i, mul_one, a01, sub_self, mul_zero]
  have hv1eq : v 1 = a01 • q0 + a11 • q1 := by
    have : a11 • q1 = u1 := by simp [q1, smul_smul, mul_inv_cancel₀ ha11.ne']
    rw [this]; simp [u1]
  set a02 := inner ℝ q0 (v 2)
  set a12 := inner ℝ q1 (v 2)
  let u2 := v 2 - a02 • q0 - a12 • q1
  have hu2ne : u2 ≠ 0 := by
    intro h0
    have hv2 : v 2 = a02 • q0 + a12 • q1 := by
      have hsub : v 2 - (a02 • q0 + a12 • q1) = 0 := by rw [sub_add_eq_sub_sub]; exact h0
      exact sub_eq_zero.mp hsub
    let c : Fin 3 → ℝ := fun i =>
      match i with | 0 => (a02 - a12 * a11⁻¹ * a01) * a00⁻¹ | 1 => a12 * a11⁻¹ | 2 => -1
    have hcomb : ∑ i : Fin 3, c i • v i = 0 := by
      rw [Fin.sum_univ_three]
      change ((a02 - a12 * a11⁻¹ * a01) * a00⁻¹) • v 0 + (a12 * a11⁻¹) • v 1 + (-1 : ℝ) • v 2 = 0
      rw [hv2, hv1eq, hv0eq]
      have h1 : ((a02 - a12 * a11⁻¹ * a01) * a00⁻¹) • (a00 • q0) = (a02 - a12 * a11⁻¹ * a01) • q0 := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha00.ne', mul_one]
      have h2a : (a12 * a11⁻¹) • (a11 • q1) = a12 • q1 := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha11.ne', mul_one]
      have h2 : (a12 * a11⁻¹) • (a01 • q0 + a11 • q1) = (a12 * a11⁻¹ * a01) • q0 + a12 • q1 := by
        rw [smul_add, smul_smul, h2a]
      rw [h1, h2]; module
    have hzero := Fintype.linearIndependent_iff.mp hv c hcomb 2
    change (-1 : ℝ) = 0 at hzero
    norm_num at hzero
  set a22 := ‖u2‖
  have ha22 : 0 < a22 := norm_pos_iff.mpr hu2ne
  let q2 := a22⁻¹ • u2
  have hq2n : ‖q2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha22), inv_mul_cancel₀ ha22.ne']
  have hq0q2 : inner ℝ q0 q2 = 0 := by
    simp only [q2, u2, inner_smul_right, inner_sub_right, hq0i, hq0q1, a02, mul_one, mul_zero, sub_self]
  have hq1q0 : inner ℝ q1 q0 = 0 := by rw [real_inner_comm]; exact hq0q1
  have hq1q2 : inner ℝ q1 q2 = 0 := by
    simp only [q2, u2, inner_smul_right, inner_sub_right, hq1i, hq1q0, a12, mul_one, mul_zero, sub_zero, sub_self]
  have hv2eq : v 2 = a02 • q0 + a12 • q1 + a22 • q2 := by
    have : a22 • q2 = u2 := by simp [q2, smul_smul, mul_inv_cancel₀ ha22.ne']
    rw [this]; simp [u2]
  exact ⟨q0, q1, q2, a00, a01, a11, a02, a12, a22, hq0n, hq1n, hq2n, hq0q1, hq0q2, hq1q2, ha00, ha11, ha22,
    hv0eq, hv1eq, hv2eq⟩

private lemma hermite_three (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ z : Fin 3 → ℤ, z ≠ 0 ∧
      ‖∑ i, z i • b i‖ ^ 6 ≤
        2 * |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det b| ^ 2 := by
  obtain ⟨z₀, hz₀ne, hz₀gcd, hz₀min⟩ := exists_shortest_vec b
  obtain ⟨U₁, hU₁det, hU₁col⟩ := exists_unimodular_first_col z₀ hz₀gcd
  obtain ⟨b₁, hb₁eq, hb₁det, hb₁to, _⟩ := unimodular_basis_change b U₁ hU₁det
  have hb₁0 : b₁ 0 = ∑ i, z₀ i • b i := by
    rw [hb₁eq 0]; exact Finset.sum_congr rfl fun i _ => by rw [hU₁col i]
  set L := ‖b₁ 0‖
  have hLpos : 0 < L := norm_pos_iff.mpr (b₁.ne_zero 0)
  have hmin1 : ∀ z : Fin 3 → ℤ, z ≠ 0 → L ≤ ‖∑ i, z i • b₁ i‖ := by
    intro z hz; obtain ⟨w, hwne, hweq⟩ := hb₁to z hz
    rw [hweq, show L = ‖∑ i, z₀ i • b i‖ by rw [← hb₁0]]; exact hz₀min w hwne
  obtain ⟨p0, p1, p2, r00, r01, r11, r02, r12, r22, hp0n, hp1n, hp2n, hp01, hp02, hp12,
    hr00, hr11, hr22, hb10, hb11, hb12⟩ := gram_schmidt_3 b₁ b₁.linearIndependent
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := ![![r11, r12], ![0, r22]]
  have hM2det : M2.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [M2, hr11.ne', hr22.ne']
  let e2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    e2.map ((Matrix.toLin e2 e2 M2).equivOfDetNeZero (by rwa [LinearMap.det_toLin]))
  have hb2_coord : ∀ j i : Fin 2, (b2 j) i = M2 i j := by
    intro j i; change (Matrix.toLin e2 e2 M2 (e2 j)) i = M2 i j
    rw [Matrix.toLin_apply, Module.Basis.repr_self]
    have h1 : Matrix.mulVec M2 (Finsupp.single j 1) = fun k => M2 k j := by
      ext k; simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [h1]
    change (∑ k : Fin 2, M2 k j • e2 k) i = M2 i j
    have hsum : ∀ (S : Finset (Fin 2)) (g : Fin 2 → EuclideanSpace ℝ (Fin 2)),
        (∑ k ∈ S, g k) i = ∑ k ∈ S, (g k) i := by
      intro S g; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]
    rw [hsum Finset.univ (fun k => M2 k j • e2 k)]
    simp [e2, EuclideanSpace.basisFun_apply]
  obtain ⟨m₀, hm₀ne, hm₀gcd, hm₀min⟩ := exists_shortest_vec b2
  obtain ⟨W, hWdet, hWcol⟩ := exists_unimodular_first_col m₀ hm₀gcd
  let U₂ : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, W 0 0, W 0 1], ![0, W 1 0, W 1 1]]
  have hU₂det : |U₂.det| = 1 := by
    have : U₂.det = W.det := by rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp [U₂]
    rwa [this]
  obtain ⟨w, hweq, hwdet, hwto, _⟩ := unimodular_basis_change b₁ U₂ hU₂det
  have hw0 : w 0 = b₁ 0 := by rw [hweq 0, Fin.sum_univ_three]; simp [U₂]
  have hmin_w : ∀ z : Fin 3 → ℤ, z ≠ 0 → L ≤ ‖∑ i, z i • w i‖ := by
    intro z hz; obtain ⟨z', hz'ne, hz'eq⟩ := hwto z hz; rw [hz'eq]; exact hmin1 z' hz'ne
  obtain ⟨q0, q1, q2, a00, a01, a11, a02, a12, a22, hq0n, hq1n, hq2n, hq01, hq02, hq12,
    ha00, ha11, ha22, hw0_gs, hw1_gs, hw2_gs⟩ := gram_schmidt_3 w w.linearIndependent
  have ha00_eq : a00 = L := by
    have : ‖w 0‖ = a00 := by rw [hw0_gs, norm_smul, Real.norm_eq_abs, abs_of_pos ha00, hq0n, mul_one]
    rw [← this, hw0]
  have hq0i : inner ℝ q0 q0 = 1 := by rw [real_inner_self_eq_norm_sq, hq0n]; norm_num
  have hq1i : inner ℝ q1 q1 = 1 := by rw [real_inner_self_eq_norm_sq, hq1n]; norm_num
  have hq2i : inner ℝ q2 q2 = 1 := by rw [real_inner_self_eq_norm_sq, hq2n]; norm_num
  have hq10 : inner ℝ q1 q0 = 0 := by rw [real_inner_comm]; exact hq01
  have hq20 : inner ℝ q2 q0 = 0 := by rw [real_inner_comm]; exact hq02
  have hq21 : inner ℝ q2 q1 = 0 := by rw [real_inner_comm]; exact hq12
  let q : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![q0, q1, q2]
  have hq_orth : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [q, hq0n, hq1n, hq2n, hq01, hq10, hq02, hq20, hq12, hq21]
  have hdet_w : |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w| = L * a11 * a22 := by
    rw [det_abs_eq_inner_matrix q hq_orth w, Matrix.det_fin_three]
    have h00 : inner ℝ q0 (w 0) = a00 := by rw [hw0_gs, inner_smul_right, hq0i, mul_one]
    have h10 : inner ℝ q1 (w 0) = 0 := by rw [hw0_gs, inner_smul_right, hq10, mul_zero]
    have h20 : inner ℝ q2 (w 0) = 0 := by rw [hw0_gs, inner_smul_right, hq20, mul_zero]
    have h11 : inner ℝ q1 (w 1) = a11 := by rw [hw1_gs, inner_add_right, inner_smul_right, inner_smul_right, hq10, hq1i]; ring
    have h21 : inner ℝ q2 (w 1) = 0 := by rw [hw1_gs, inner_add_right, inner_smul_right, inner_smul_right, hq20, hq21]; ring
    have h22 : inner ℝ q2 (w 2) = a22 := by
      rw [hw2_gs, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hq20, hq21, hq2i]; ring
    change |inner ℝ q0 (w 0) * inner ℝ q1 (w 1) * inner ℝ q2 (w 2) -
            inner ℝ q0 (w 0) * inner ℝ q1 (w 2) * inner ℝ q2 (w 1) -
            inner ℝ q0 (w 1) * inner ℝ q1 (w 0) * inner ℝ q2 (w 2) +
            inner ℝ q0 (w 1) * inner ℝ q1 (w 2) * inner ℝ q2 (w 0) +
            inner ℝ q0 (w 2) * inner ℝ q1 (w 0) * inner ℝ q2 (w 1) -
            inner ℝ q0 (w 2) * inner ℝ q1 (w 1) * inner ℝ q2 (w 0)| = L * a11 * a22
    rw [h00, h10, h20, h11, h21, h22, ha00_eq]
    have : L * a11 * a22 - L * inner ℝ q1 (w 2) * 0 - inner ℝ q0 (w 1) * 0 * a22 +
        inner ℝ q0 (w 1) * inner ℝ q1 (w 2) * 0 + inner ℝ q0 (w 2) * 0 * 0 - inner ℝ q0 (w 2) * a11 * 0 =
        L * a11 * a22 := by ring
    rw [this, abs_of_pos (mul_pos (mul_pos hLpos ha11) ha22)]
  have hproj_min : ∀ (c1 c2 : ℤ), c2 ≠ 0 →
      a11 ^ 2 ≤ ((c1 : ℝ) * a11 + (c2 : ℝ) * a12) ^ 2 + ((c2 : ℝ) * a22) ^ 2 := by
    intro c1 c2 hc2
    have hq0p0 : q0 = p0 := by
      have h1 : r00 • p0 = a00 • q0 := by rw [← hb10, ← hw0, hw0_gs]
      have hnr : r00 = a00 := by
        have hr : ‖r00 • p0‖ = r00 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr00, hp0n, mul_one]
        have ha : ‖a00 • q0‖ = a00 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha00, hq0n, mul_one]
        rw [← hr, h1, ha]
      rw [hnr] at h1
      exact smul_right_injective _ ha00.ne' h1.symm
    have hproj_b2 : ∀ (m : Fin 2 → ℤ) (x0 y1 y2 : ℝ),
        m 0 • b₁ 1 + m 1 • b₁ 2 = x0 • p0 + y1 • q1 + y2 • q2 →
        ‖∑ j : Fin 2, m j • b2 j‖ ^ 2 = y1 ^ 2 + y2 ^ 2 := by
      intro m x0 y1 y2 hdec
      have hLHS_vec : m 0 • b₁ 1 + m 1 • b₁ 2 =
          ((m 0 : ℝ) * r01 + (m 1 : ℝ) * r02) • p0 +
          ((m 0 : ℝ) * r11 + (m 1 : ℝ) * r12) • p1 +
          ((m 1 : ℝ) * r22) • p2 := by
        rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hb11, hb12]; module
      have hx0 : x0 = (m 0 : ℝ) * r01 + (m 1 : ℝ) * r02 := by
        have h1 := congrArg (inner ℝ p0) (hdec.symm.trans hLHS_vec)
        have hp0i : inner ℝ p0 p0 = 1 := by rw [real_inner_self_eq_norm_sq, hp0n]; norm_num
        simp only [← hq0p0, inner_add_right, inner_smul_right, hq0i, hq01, hq02] at h1
        rw [hq0p0] at h1
        simp only [hp01, hp02, mul_one, mul_zero, add_zero] at h1
        exact h1
      have horth_eq : y1 • q1 + y2 • q2 =
          ((m 0 : ℝ) * r11 + (m 1 : ℝ) * r12) • p1 + ((m 1 : ℝ) * r22) • p2 := by
        have h1 := hdec.symm.trans hLHS_vec
        rw [hx0] at h1
        have h2 : x0 • p0 + (y1 • q1 + y2 • q2) =
            x0 • p0 + (((m 0 : ℝ) * r11 + (m 1 : ℝ) * r12) • p1 + ((m 1 : ℝ) * r22) • p2) := by
          rw [← add_assoc, ← add_assoc, hx0]; exact h1
        exact add_left_cancel h2
      have hnorm_p : ‖((m 0 : ℝ) * r11 + (m 1 : ℝ) * r12) • p1 + ((m 1 : ℝ) * r22) • p2‖ ^ 2 =
          ((m 0 : ℝ) * r11 + (m 1 : ℝ) * r12) ^ 2 + ((m 1 : ℝ) * r22) ^ 2 := by
        have := norm_sq_three_orth hp12 (by rw [real_inner_comm]; exact hp01) (by rw [real_inner_comm]; exact hp02)
          ((m 0 : ℝ) * r11 + (m 1 : ℝ) * r12) ((m 1 : ℝ) * r22) 0
        rw [zero_smul, add_zero, hp1n, hp2n] at this; linarith only [this]
      have hnorm_q : ‖y1 • q1 + y2 • q2‖ ^ 2 = y1 ^ 2 + y2 ^ 2 := by
        have := norm_sq_three_orth hq12 hq10 hq20 y1 y2 0
        rw [zero_smul, add_zero, hq1n, hq2n] at this; linarith only [this]
      have hnorm_b2 : ‖∑ j : Fin 2, m j • b2 j‖ ^ 2 =
          ((m 0 : ℝ) * r11 + (m 1 : ℝ) * r12) ^ 2 + ((m 1 : ℝ) * r22) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (∑ j : Fin 2, m j • b2 j) 0 = (m 0 : ℝ) * r11 + (m 1 : ℝ) * r12 := by
          rw [Fin.sum_univ_two, PiLp.add_apply, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
            PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hb2_coord 0 0, hb2_coord 1 0]
          simp [M2]
        have h1 : (∑ j : Fin 2, m j • b2 j) 1 = (m 1 : ℝ) * r22 := by
          rw [Fin.sum_univ_two, PiLp.add_apply, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
            PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hb2_coord 0 1, hb2_coord 1 1]
          simp [M2]
        rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]
      rw [hnorm_b2, ← hnorm_p, ← horth_eq, hnorm_q]
    have hw1_b1 : m₀ 0 • b₁ 1 + m₀ 1 • b₁ 2 = a01 • p0 + a11 • q1 + (0 : ℝ) • q2 := by
      have h1 : w 1 = m₀ 0 • b₁ 1 + m₀ 1 • b₁ 2 := by
        rw [hweq 1, Fin.sum_univ_three]
        have hU01 : U₂ 0 1 = 0 := rfl
        have hU11 : U₂ 1 1 = W 0 0 := rfl
        have hU21 : U₂ 2 1 = W 1 0 := rfl
        rw [hU01, hU11, hU21, zero_smul, zero_add, hWcol 0, hWcol 1]
      simp [← h1, hw1_gs, hq0p0]
    have hnorm_m0 : ‖∑ j : Fin 2, m₀ j • b2 j‖ ^ 2 = a11 ^ 2 := by
      simpa using hproj_b2 m₀ a01 a11 0 hw1_b1
    let m' : Fin 2 → ℤ := W.mulVec ![c1, c2]
    have hm'ne : m' ≠ 0 := by
      intro h0
      let Winv := W.det • W.adjugate
      have hWsq : W.det * W.det = 1 := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hWdet with h1 | h1 <;> simp [h1]
      have hmul : Winv * W = 1 := by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hWsq, one_smul]
      have hrec : Winv.mulVec m' = ![c1, c2] := by dsimp [m']; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at hrec
      have := congrFun hrec 1; simp at this; exact hc2 this.symm
    have hcomb_b1 : m' 0 • b₁ 1 + m' 1 • b₁ 2 =
        ((c1 : ℝ) * a01 + (c2 : ℝ) * a02) • p0 + ((c1 : ℝ) * a11 + (c2 : ℝ) * a12) • q1 + ((c2 : ℝ) * a22) • q2 := by
      have h1 : c1 • w 1 + c2 • w 2 = m' 0 • b₁ 1 + m' 1 • b₁ 2 := by
        rw [hweq 1, hweq 2, Fin.sum_univ_three, Fin.sum_univ_three]
        have hU01 : U₂ 0 1 = 0 := rfl
        have hU11 : U₂ 1 1 = W 0 0 := rfl
        have hU21 : U₂ 2 1 = W 1 0 := rfl
        have hU02 : U₂ 0 2 = 0 := rfl
        have hU12 : U₂ 1 2 = W 0 1 := rfl
        have hU22 : U₂ 2 2 = W 1 1 := rfl
        rw [hU01, hU11, hU21, hU02, hU12, hU22, zero_smul, zero_add]
        have hm0 : m' 0 = W 0 0 * c1 + W 0 1 * c2 := by
          change (W.mulVec ![c1, c2]) 0 = _; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp
        have hm1 : m' 1 = W 1 0 * c1 + W 1 1 * c2 := by
          change (W.mulVec ![c1, c2]) 1 = _; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp
        rw [hm0, hm1]; simp only [add_smul, mul_smul, smul_add, zero_add]
        rw [smul_comm c1 (W 0 0), smul_comm c1 (W 1 0), smul_comm c2 (W 0 1), smul_comm c2 (W 1 1)]
        abel
      rw [← h1, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hw1_gs, hw2_gs, hq0p0]; module
    have hnorm_m' := hproj_b2 m' ((c1 : ℝ) * a01 + (c2 : ℝ) * a02) ((c1 : ℝ) * a11 + (c2 : ℝ) * a12) ((c2 : ℝ) * a22) hcomb_b1
    have hle := hm₀min m' hm'ne
    have hsq : ‖∑ j : Fin 2, m₀ j • b2 j‖ ^ 2 ≤ ‖∑ j : Fin 2, m' j • b2 j‖ ^ 2 := by
      nlinarith only [hle, norm_nonneg (∑ j : Fin 2, m₀ j • b2 j), norm_nonneg (∑ j : Fin 2, m' j • b2 j)]
    linarith only [hnorm_m0, hnorm_m', hsq]
  set a : ℝ := (a11 / L) ^ 2
  set h2 : ℝ := (a22 / L) ^ 2
  have ha_pos : 0 < a := pow_pos (div_pos ha11 hLpos) 2
  let r1 : ℝ := a01 / L
  let k1 : ℤ := ⌊r1 + 1 / 2⌋
  let r1' : ℝ := r1 - (k1 : ℝ)
  have hr1'_lo : -(1 / 2) ≤ r1' := by linarith only [Int.floor_le (r1 + 1 / 2)]
  have hr1'_hi : r1' ≤ 1 / 2 := by linarith only [Int.lt_floor_add_one (r1 + 1 / 2)]
  let s1 : ℤ := if 0 ≤ r1' then 1 else -1
  have hs1_sq : (s1 : ℝ) ^ 2 = 1 := by dsimp [s1]; split_ifs <;> norm_num
  have hs1_ne : s1 ≠ 0 := by dsimp [s1]; split_ifs <;> decide
  set μ : ℝ := (s1 : ℝ) * r1'
  have hmu0 : 0 ≤ μ := by dsimp [μ, s1]; split_ifs with h <;> push_cast <;> linarith only [hr1'_lo, hr1'_hi, h]
  have hmu1 : μ ≤ 1 / 2 := by dsimp [μ, s1]; split_ifs with h <;> push_cast <;> linarith only [hr1'_lo, hr1'_hi, h]
  let t2 : ℝ := a12 / ((s1 : ℝ) * a11)
  let k2 : ℤ := ⌊t2 + 1 / 2⌋
  let t2' : ℝ := t2 - (k2 : ℝ)
  have ht2'_lo : -(1 / 2) ≤ t2' := by linarith only [Int.floor_le (t2 + 1 / 2)]
  have ht2'_hi : t2' ≤ 1 / 2 := by linarith only [Int.lt_floor_add_one (t2 + 1 / 2)]
  let s2 : ℤ := if 0 ≤ t2' then 1 else -1
  have hs2_sq : (s2 : ℝ) ^ 2 = 1 := by dsimp [s2]; split_ifs <;> norm_num
  have hs2_ne : s2 ≠ 0 := by dsimp [s2]; split_ifs <;> decide
  set β : ℝ := (s2 : ℝ) * t2'
  have hb0 : 0 ≤ β := by dsimp [β, s2]; split_ifs with h <;> push_cast <;> linarith only [ht2'_lo, ht2'_hi, h]
  have hb1 : β ≤ 1 / 2 := by dsimp [β, s2]; split_ifs with h <;> push_cast <;> linarith only [ht2'_lo, ht2'_hi, h]
  let r2 : ℝ := (s2 : ℝ) * (a02 - (k2 : ℝ) * (μ * L)) / L
  let k3 : ℤ := ⌊r2 + 1 / 2⌋
  set α : ℝ := r2 - (k3 : ℝ)
  have ha_lo : -(1 / 2) ≤ α := by linarith only [Int.floor_le (r2 + 1 / 2)]
  have ha_hi : α ≤ 1 / 2 := by linarith only [Int.lt_floor_add_one (r2 + 1 / 2)]
  have hs1R_ne : (s1 : ℝ) ≠ 0 := by exact_mod_cast hs1_ne
  have hmu_a : 1 ≤ μ ^ 2 + a := by
    let z1 : Fin 3 → ℤ := fun i => match i with | 0 => -s1 * k1 | 1 => s1 | 2 => 0
    have hge := hmin_w z1 (fun h => hs1_ne (by simpa [z1] using congrFun h 1))
    have hvec : ∑ i : Fin 3, z1 i • w i = (μ * L) • q0 + ((s1 : ℝ) * a11) • q1 + (0 : ℝ) • q2 := by
      rw [Fin.sum_univ_three]; simp only [← Int.cast_smul_eq_zsmul ℝ]
      dsimp [z1]
      rw [Int.cast_zero, zero_smul, add_zero, hw0_gs, hw1_gs, ha00_eq]
      have ha01_eq : a01 = r1 * L := (div_mul_cancel₀ a01 hLpos.ne').symm
      rw [ha01_eq]; simp only [μ, r1']; push_cast; module
    have hsq := norm_sq_three_orth hq01 hq02 hq12 (μ * L) ((s1 : ℝ) * a11) 0
    rw [← hvec, hq0n, hq1n, hq2n] at hsq
    have hL2 : L ^ 2 ≤ ‖∑ i : Fin 3, z1 i • w i‖ ^ 2 := by nlinarith only [hge, hLpos]
    have hR : (μ * L) ^ 2 * 1 ^ 2 + ((s1 : ℝ) * a11) ^ 2 * 1 ^ 2 + 0 ^ 2 * 1 ^ 2 = (μ ^ 2 + a) * L ^ 2 := by
      simp only [a, div_pow, mul_pow, hs1_sq]; field_simp [hLpos.ne']; ring
    have hL2' : L ^ 2 ≤ (μ ^ 2 + a) * L ^ 2 := by linarith only [hL2, hsq, hR]
    have hL2pos : 0 < L ^ 2 := pow_pos hLpos 2
    nlinarith only [hL2', hL2pos]
  have hproj_ineq : a ≤ β ^ 2 * a + h2 := by
    have hle := hproj_min (-(s2 * k2 * s1)) s2 hs2_ne
    have ha12_eq : a12 = t2 * ((s1 : ℝ) * a11) := (div_mul_cancel₀ _ (mul_ne_zero hs1R_ne ha11.ne')).symm
    have h1 : ((-(s2 * k2 * s1) : ℤ) : ℝ) * a11 + (s2 : ℝ) * a12 = β * ((s1 : ℝ) * a11) := by
      rw [ha12_eq]; simp only [β, t2']; push_cast; ring
    rw [h1] at hle
    have hL : a * L ^ 2 = a11 ^ 2 := by simp only [a, div_pow]; field_simp [hLpos.ne']
    have hR : (β ^ 2 * a + h2) * L ^ 2 = (β * ((s1 : ℝ) * a11)) ^ 2 + ((s2 : ℝ) * a22) ^ 2 := by
      simp only [a, h2, div_pow, mul_pow, hs1_sq, hs2_sq]; field_simp [hLpos.ne']
    have hL2' : a * L ^ 2 ≤ (β ^ 2 * a + h2) * L ^ 2 := by linarith only [hle, hL, hR]
    have hL2pos : 0 < L ^ 2 := pow_pos hLpos 2
    nlinarith only [hL2', hL2pos]
  have hnorm_comb : ∀ (c0 c1 : ℤ),
      1 ≤ (α + (c1 : ℝ) * μ + (c0 : ℝ)) ^ 2 + (β + (c1 : ℝ)) ^ 2 * a + h2 := by
    intro c0 c1
    let z : Fin 3 → ℤ := fun i =>
      match i with
      | 0 => s2 * k2 * s1 * k1 - k3 - c1 * s1 * k1 + c0
      | 1 => -s2 * k2 * s1 + c1 * s1
      | 2 => s2
    have hge := hmin_w z (fun h => hs2_ne (by simpa [z] using congrFun h 2))
    have hvec : ∑ i : Fin 3, z i • w i =
        ((α + (c1 : ℝ) * μ + (c0 : ℝ)) * L) • q0 +
        ((β + (c1 : ℝ)) * ((s1 : ℝ) * a11)) • q1 + ((s2 : ℝ) * a22) • q2 := by
      rw [Fin.sum_univ_three]; simp only [← Int.cast_smul_eq_zsmul ℝ]
      rw [hw0_gs, hw1_gs, hw2_gs, ha00_eq]
      have ha01_eq : a01 = r1 * L := (div_mul_cancel₀ a01 hLpos.ne').symm
      have ha12_eq : a12 = t2 * ((s1 : ℝ) * a11) := (div_mul_cancel₀ _ (mul_ne_zero hs1R_ne ha11.ne')).symm
      have hr2_eq : r2 * L = (s2 : ℝ) * (a02 - (k2 : ℝ) * (μ * L)) := div_mul_cancel₀ _ hLpos.ne'
      have hcoef0 : (z 0 : ℝ) * L + (z 1 : ℝ) * a01 + (z 2 : ℝ) * a02 =
          (α + (c1 : ℝ) * μ + (c0 : ℝ)) * L := by
        dsimp [z]; rw [ha01_eq]; simp only [α, μ, r1']; push_cast; linarith only [hr2_eq]
      have hcoef1 : (z 1 : ℝ) * a11 + (z 2 : ℝ) * a12 =
          (β + (c1 : ℝ)) * ((s1 : ℝ) * a11) := by
        dsimp [z]; rw [ha12_eq]; simp only [β, t2']; push_cast; ring
      calc (z 0 : ℝ) • (L • q0) + (z 1 : ℝ) • (a01 • q0 + a11 • q1) +
           (z 2 : ℝ) • (a02 • q0 + a12 • q1 + a22 • q2)
          = ((z 0 : ℝ) * L + (z 1 : ℝ) * a01 + (z 2 : ℝ) * a02) • q0 +
            ((z 1 : ℝ) * a11 + (z 2 : ℝ) * a12) • q1 + ((z 2 : ℝ) * a22) • q2 := by module
        _ = _ := by rw [hcoef0, hcoef1]
    have hsq := norm_sq_three_orth hq01 hq02 hq12
      ((α + (c1 : ℝ) * μ + (c0 : ℝ)) * L) ((β + (c1 : ℝ)) * ((s1 : ℝ) * a11)) ((s2 : ℝ) * a22)
    rw [← hvec, hq0n, hq1n, hq2n] at hsq
    have hL2 : L ^ 2 ≤ ‖∑ i : Fin 3, z i • w i‖ ^ 2 := by nlinarith only [hge, hLpos]
    have hR : ((α + (c1 : ℝ) * μ + (c0 : ℝ)) ^ 2 + (β + (c1 : ℝ)) ^ 2 * a + h2) * L ^ 2 =
        ((α + (c1 : ℝ) * μ + (c0 : ℝ)) * L) ^ 2 * 1 ^ 2 +
        ((β + (c1 : ℝ)) * ((s1 : ℝ) * a11)) ^ 2 * 1 ^ 2 + ((s2 : ℝ) * a22) ^ 2 * 1 ^ 2 := by
      simp only [a, h2, div_pow, mul_pow, hs1_sq, hs2_sq]; field_simp [hLpos.ne']
    have hL2' : L ^ 2 ≤ ((α + (c1 : ℝ) * μ + (c0 : ℝ)) ^ 2 + (β + (c1 : ℝ)) ^ 2 * a + h2) * L ^ 2 := by
      linarith only [hL2, hsq, hR]
    have hL2pos : 0 < L ^ 2 := pow_pos hLpos 2
    nlinarith only [hL2', hL2pos]
  have hineq1 : 1 ≤ α ^ 2 + β ^ 2 * a + h2 := by simpa using hnorm_comb 0 0
  have hineq2 : 1 ≤ (α - μ) ^ 2 + (1 - β) ^ 2 * a + h2 := by
    have := hnorm_comb 0 (-1)
    push_cast at this
    have heq : (α + (-1 : ℝ) * μ + 0) ^ 2 + (β + (-1 : ℝ)) ^ 2 * a + h2 =
        (α - μ) ^ 2 + (1 - β) ^ 2 * a + h2 := by ring
    linarith only [this, heq]
  have hineq3 : 1 ≤ (α - μ + 1) ^ 2 + (1 - β) ^ 2 * a + h2 := by
    have := hnorm_comb 1 (-1)
    push_cast at this
    have heq : (α + (-1 : ℝ) * μ + 1) ^ 2 + (β + (-1 : ℝ)) ^ 2 * a + h2 =
        (α - μ + 1) ^ 2 + (1 - β) ^ 2 * a + h2 := by ring
    linarith only [this, heq]
  have hah2 : 1 / 2 ≤ a * h2 :=
    kz_three_algebra ha_pos hmu0 hmu1 hmu_a hb0 hb1 ha_lo ha_hi hproj_ineq hineq1 hineq2 hineq3
  refine ⟨z₀, hz₀ne, ?_⟩
  have hLdet : L = ‖∑ i, z₀ i • b i‖ := by dsimp only [L]; rw [hb₁0]
  have hdet_eq : |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w| =
      |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det b| := hwdet.trans hb₁det
  rw [← hLdet, ← hdet_eq, hdet_w]
  have hah2_eq : a * h2 * L ^ 6 = (L * a11 * a22) ^ 2 := by
    simp only [a, h2, div_pow]; field_simp [hLpos.ne']
  nlinarith only [hah2, hah2_eq, pow_nonneg hLpos.le 6]

private lemma mordell_step (b bstar : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (hdual : ∀ i j, inner ℝ (bstar i) (b j) = if i = j then 1 else 0)
    (z_star : Fin 4 → ℤ)
    (hz_star_gcd : Finset.univ.gcd (fun i => (z_star i).natAbs) = 1) :
    ∃ z : Fin 4 → ℤ, z ≠ 0 ∧
      ‖∑ i, z i • b i‖ ^ 6 ≤
        2 * ‖∑ i, z_star i • bstar i‖ ^ 2 * |(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det b| ^ 2 := by
  obtain ⟨U, hUdet, hUcol⟩ := exists_unimodular_first_col z_star hz_star_gcd
  obtain ⟨cstar, hcstar_eq, _, _, _⟩ := unimodular_basis_change bstar U hUdet
  let Uinv : Matrix (Fin 4) (Fin 4) ℤ := U.det • U.adjugate
  have hUsq : U.det * U.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hUdet with h1 | h1 <;> simp [h1]
  have hUinv_mul : Uinv * U = 1 := by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hUsq, one_smul]
  let V : Matrix (Fin 4) (Fin 4) ℤ := Uinv.transpose
  have hVdet : |V.det| = 1 := by
    have h1 : Uinv.det * U.det = 1 := by rw [← Matrix.det_mul, hUinv_mul, Matrix.det_one]
    have h2 : |Uinv.det| * |U.det| = 1 := by rw [← abs_mul, h1]; simp
    rw [hUdet, mul_one] at h2; rw [Matrix.det_transpose]; exact h2
  obtain ⟨c, hceq, hcdet, hcto, _⟩ := unimodular_basis_change b V hVdet
  have hc_dual : ∀ i j : Fin 4, inner ℝ (cstar i) (c j) = if i = j then 1 else 0 := by
    intro i j
    rw [hcstar_eq i, hceq j]
    have h1 : ∑ k, U k i • bstar k = ∑ k, (U k i : ℝ) • bstar k :=
      Finset.sum_congr rfl fun k _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
    have h2 : ∑ l, V l j • b l = ∑ l, (V l j : ℝ) • b l :=
      Finset.sum_congr rfl fun l _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
    rw [h1, h2, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, hdual]
    have hsum : (∑ k : Fin 4, ∑ l : Fin 4, (U k i : ℝ) * ((V l j : ℝ) * (if k = l then (1 : ℝ) else 0))) =
        ((Uinv * U) j i : ℝ) := by
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Matrix.mul_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [V, mul_comm]
    rw [hsum, hUinv_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  set w := cstar 0
  have hw_eq : w = ∑ i, z_star i • bstar i := by
    change cstar 0 = _; rw [hcstar_eq 0]; exact Finset.sum_congr rfl fun i _ => by rw [hUcol i]
  have hw_ne : w ≠ 0 := cstar.ne_zero 0
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let q0 : EuclideanSpace ℝ (Fin 4) := ‖w‖⁻¹ • w
  have hq0n : ‖q0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm_pos), inv_mul_cancel₀ hwnorm_pos.ne']
  have hq0_cj : ∀ j : Fin 3, inner ℝ q0 (c j.succ) = 0 := fun j => by
    have h0 : inner ℝ w (c j.succ) = 0 := by
      have := hc_dual 0 j.succ
      rwa [if_neg (Ne.symm (Fin.succ_ne_zero j))] at this
    simp only [q0, inner_smul_left, conj_trivial, h0, mul_zero]
  have hq0_c0 : inner ℝ q0 (c 0) = ‖w‖⁻¹ := by
    have h0 : inner ℝ w (c 0) = 1 := by simpa [w] using hc_dual 0 0
    simp only [q0, inner_smul_left, conj_trivial, h0, mul_one]
  have hli3 : LinearIndependent ℝ (fun j : Fin 3 => c j.succ) :=
    c.linearIndependent.comp Fin.succ (Fin.succ_injective _)
  obtain ⟨q1, q2, q3, a00, a01, a11, a02, a12, a22, hq1n, hq2n, hq3n, hq12, hq13, hq23,
    ha00, ha11, ha22, hc1, hc2, hc3⟩ := gram_schmidt_3 (fun j : Fin 3 => c j.succ) hli3
  change c 1 = a00 • q1 at hc1
  change c 2 = a01 • q1 + a11 • q2 at hc2
  change c 3 = a02 • q1 + a12 • q2 + a22 • q3 at hc3
  have hq01 : inner ℝ q0 q1 = 0 := by
    have h1 : inner ℝ q0 (a00 • q1) = 0 := by rw [← hc1]; exact hq0_cj 0
    rw [inner_smul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha00.ne'
  have hq02 : inner ℝ q0 q2 = 0 := by
    have h1 : inner ℝ q0 (a01 • q1 + a11 • q2) = 0 := by rw [← hc2]; exact hq0_cj 1
    rw [inner_add_right, inner_smul_right, inner_smul_right, hq01, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha11.ne'
  have hq03 : inner ℝ q0 q3 = 0 := by
    have h1 : inner ℝ q0 (a02 • q1 + a12 • q2 + a22 • q3) = 0 := by rw [← hc3]; exact hq0_cj 2
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hq01, hq02, mul_zero, mul_zero, add_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha22.ne'
  have hq10 : inner ℝ q1 q0 = 0 := by rw [real_inner_comm]; exact hq01
  have hq20 : inner ℝ q2 q0 = 0 := by rw [real_inner_comm]; exact hq02
  have hq30 : inner ℝ q3 q0 = 0 := by rw [real_inner_comm]; exact hq03
  have hq21 : inner ℝ q2 q1 = 0 := by rw [real_inner_comm]; exact hq12
  have hq31 : inner ℝ q3 q1 = 0 := by rw [real_inner_comm]; exact hq13
  have hq32 : inner ℝ q3 q2 = 0 := by rw [real_inner_comm]; exact hq23
  have hq1i : inner ℝ q1 q1 = 1 := by rw [real_inner_self_eq_norm_sq, hq1n]; norm_num
  have hq2i : inner ℝ q2 q2 = 1 := by rw [real_inner_self_eq_norm_sq, hq2n]; norm_num
  have hq3i : inner ℝ q3 q3 = 1 := by rw [real_inner_self_eq_norm_sq, hq3n]; norm_num
  let q : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![q0, q1, q2, q3]
  have hq_orth : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [q, hq0n, hq1n, hq2n, hq3n, hq01, hq10, hq02, hq20, hq03, hq30, hq12, hq21, hq13, hq31, hq23, hq32]
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![a00, a01, a02], ![0, a11, a12], ![0, 0, a22]]
  have hAdet : A.det = a00 * a11 * a22 := by rw [Matrix.det_fin_three]; simp [A]
  have hAne : A.det ≠ 0 := by rw [hAdet]; exact mul_ne_zero (mul_ne_zero ha00.ne' ha11.ne') ha22.ne'
  have hA_inner : ∀ i j : Fin 3, inner ℝ (q i.succ) (c j.succ) = A i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · change inner ℝ q1 (c 1) = a00; rw [hc1, inner_smul_right, hq1i, mul_one]
    · change inner ℝ q1 (c 2) = a01; rw [hc2, inner_add_right, inner_smul_right, inner_smul_right, hq1i, hq12]; ring
    · change inner ℝ q1 (c 3) = a02; rw [hc3, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hq1i, hq12, hq13]; ring
    · change inner ℝ q2 (c 1) = 0; rw [hc1, inner_smul_right, hq21, mul_zero]
    · change inner ℝ q2 (c 2) = a11; rw [hc2, inner_add_right, inner_smul_right, inner_smul_right, hq21, hq2i]; ring
    · change inner ℝ q2 (c 3) = a12; rw [hc3, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hq21, hq2i, hq23]; ring
    · change inner ℝ q3 (c 1) = 0; rw [hc1, inner_smul_right, hq31, mul_zero]
    · change inner ℝ q3 (c 2) = 0; rw [hc2, inner_add_right, inner_smul_right, inner_smul_right, hq31, hq32]; ring
    · change inner ℝ q3 (c 3) = a22; rw [hc3, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hq31, hq32, hq3i]; ring
  have hdet_rel : |A.det| = ‖w‖ * |(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det b| := by
    rw [← hcdet, det_abs_eq_inner_matrix q hq_orth c]
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => inner ℝ (q i) (c j)
    have hMdet : M.det = ‖w‖⁻¹ * A.det := by
      rw [Matrix.det_succ_row_zero M, Fin.sum_univ_four]
      have h0 : M 0 0 = ‖w‖⁻¹ := hq0_c0
      have h1 : M 0 1 = 0 := hq0_cj 0
      have h2 : M 0 2 = 0 := hq0_cj 1
      have h3 : M 0 3 = 0 := hq0_cj 2
      have hsub : M.submatrix Fin.succ (Fin.succAbove 0) = A := by
        ext i j; simp [M, hA_inner i j]
      rw [h0, h1, h2, h3, hsub]
      simp
    rw [hMdet, abs_mul, abs_of_pos (inv_pos.mpr hwnorm_pos), ← mul_assoc, mul_inv_cancel₀ hwnorm_pos.ne', one_mul]
  let e3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    e3.map ((Matrix.toLin e3 e3 A).equivOfDetNeZero (by rwa [LinearMap.det_toLin]))
  have hb3_coord : ∀ j i : Fin 3, (b3 j) i = A i j := by
    intro j i; change (Matrix.toLin e3 e3 A (e3 j)) i = A i j
    rw [Matrix.toLin_apply, Module.Basis.repr_self]
    have h1 : Matrix.mulVec A (Finsupp.single j 1) = fun k => A k j := by
      ext k; simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [h1]
    change (∑ k : Fin 3, A k j • e3 k) i = A i j
    have hsum : ∀ (S : Finset (Fin 3)) (g : Fin 3 → EuclideanSpace ℝ (Fin 3)),
        (∑ k ∈ S, g k) i = ∑ k ∈ S, (g k) i := by
      intro S g; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]
    rw [hsum Finset.univ (fun k => A k j • e3 k)]
    simp [e3, EuclideanSpace.basisFun_apply]
  have hb3_det : |e3.det b3| = |A.det| := by
    have hmat : e3.toMatrix b3 = A := by
      ext i j; rw [Module.Basis.toMatrix_apply]
      simpa [e3, EuclideanSpace.basisFun_repr] using hb3_coord j i
    rw [Module.Basis.det_apply, hmat]
  obtain ⟨z3, hz3ne, hz3bd⟩ := hermite_three b3
  let z4 : Fin 4 → ℤ := Fin.cons 0 z3
  have hz4ne : z4 ≠ 0 := by
    intro h0; apply hz3ne; ext j; have := congrFun h0 j.succ; simpa [z4] using this
  have hnorm_eq : ‖∑ i : Fin 4, z4 i • c i‖ = ‖∑ j : Fin 3, z3 j • b3 j‖ := by
    set s0 : ℝ := (z3 0 : ℝ) * a00 + (z3 1 : ℝ) * a01 + (z3 2 : ℝ) * a02
    set s1 : ℝ := (z3 1 : ℝ) * a11 + (z3 2 : ℝ) * a12
    set s2 : ℝ := (z3 2 : ℝ) * a22
    have hLHS : ∑ i : Fin 4, z4 i • c i = s0 • q1 + s1 • q2 + s2 • q3 := by
      rw [Fin.sum_univ_four]
      have hz0 : z4 0 = 0 := rfl
      have hz1 : z4 1 = z3 0 := rfl
      have hz2 : z4 2 = z3 1 := rfl
      have hz3 : z4 3 = z3 2 := rfl
      rw [hz0, hz1, hz2, hz3, zero_smul, zero_add]
      simp only [← Int.cast_smul_eq_zsmul ℝ]
      rw [hc1, hc2, hc3]; simp only [s0, s1, s2]; module
    have hRHS0 : (∑ j : Fin 3, z3 j • b3 j) 0 = s0 := by
      rw [Fin.sum_univ_three]
      simp only [PiLp.add_apply, ← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul, hb3_coord]
      simp [A, s0]
    have hRHS1 : (∑ j : Fin 3, z3 j • b3 j) 1 = s1 := by
      rw [Fin.sum_univ_three]
      simp only [PiLp.add_apply, ← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul, hb3_coord]
      simp [A, s1]
    have hRHS2 : (∑ j : Fin 3, z3 j • b3 j) 2 = s2 := by
      rw [Fin.sum_univ_three]
      simp only [PiLp.add_apply, ← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul, hb3_coord]
      simp [A, s2]
    have hsq_eq : ‖∑ i : Fin 4, z4 i • c i‖ ^ 2 = ‖∑ j : Fin 3, z3 j • b3 j‖ ^ 2 := by
      rw [hLHS, norm_sq_three_orth hq12 hq13 hq23, hq1n, hq2n, hq3n]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hRHS0, hRHS1, hRHS2]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    nlinarith only [hsq_eq, norm_nonneg (∑ i : Fin 4, z4 i • c i), norm_nonneg (∑ j : Fin 3, z3 j • b3 j)]
  obtain ⟨z, hzne, hzeq⟩ := hcto z4 hz4ne
  refine ⟨z, hzne, ?_⟩
  rw [← hzeq, hnorm_eq, ← hw_eq]
  rw [hb3_det, hdet_rel] at hz3bd
  linarith only [hz3bd, mul_pow ‖w‖ |(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det b| 2]

end Hermite4Helpers

theorem solution :
    ∀ b : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)),
      ∃ z : Fin 4 → ℤ, z ≠ 0 ∧
        ‖∑ i, z i • b i‖ ^ 8 ≤
          (4 : ℝ) * |(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det b| ^ 2 := by
  intro b
  obtain ⟨bstar, hdual, hstar_det⟩ := dual_basis_exists b
  obtain ⟨z0, hz0_ne, hz0_gcd, hz0_min⟩ := exists_shortest_vec b
  obtain ⟨zs, hzs_ne, hzs_gcd, hzs_min⟩ := exists_shortest_vec bstar
  set L := ‖∑ i, z0 i • b i‖
  set Ls := ‖∑ i, zs i • bstar i‖
  set D := |(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det b|
  have hDpos : 0 < D := by
    let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    have hne : e.det b ≠ 0 := by
      have hmul := congrArg Matrix.det (Module.Basis.toMatrix_mul_toMatrix_flip e b)
      rw [Matrix.det_mul, Matrix.det_one] at hmul
      intro h0; rw [Module.Basis.det_apply] at h0; rw [h0, zero_mul] at hmul; norm_num at hmul
    exact abs_pos.mpr hne
  have hLpos : 0 < L := by
    rw [norm_pos_iff]; intro h0; apply hz0_ne; ext i
    have hlin : ∑ j, (z0 j : ℝ) • b j = 0 := by simpa only [Int.cast_smul_eq_zsmul] using h0
    have h1 := congrArg (fun v => b.repr v i) hlin
    simp [map_sum, Finsupp.single_apply] at h1; exact_mod_cast h1
  have hLspos : 0 < Ls := by
    rw [norm_pos_iff]; intro h0; apply hzs_ne; ext i
    have hlin : ∑ j, (zs j : ℝ) • bstar j = 0 := by simpa only [Int.cast_smul_eq_zsmul] using h0
    have h1 := congrArg (fun v => bstar.repr v i) hlin
    simp [map_sum, Finsupp.single_apply] at h1; exact_mod_cast h1
  obtain ⟨z1, hz1_ne, hz1_bd⟩ := mordell_step b bstar hdual zs hzs_gcd
  have h1 : L ^ 6 ≤ 2 * Ls ^ 2 * D ^ 2 :=
    (pow_le_pow_left₀ hLpos.le (hz0_min z1 hz1_ne) 6).trans hz1_bd
  have hdual_symm : ∀ i j, inner ℝ (b i) (bstar j) = if i = j then 1 else 0 := fun i j => by
    rw [real_inner_comm, hdual j i]; by_cases hij : i = j <;> simp [hij, Ne.symm]
  obtain ⟨z2, hz2_ne, hz2_bd⟩ := mordell_step bstar b hdual_symm z0 hz0_gcd
  have h2 : Ls ^ 6 ≤ 2 * L ^ 2 * D⁻¹ ^ 2 := by
    have hle := (pow_le_pow_left₀ hLspos.le (hzs_min z2 hz2_ne) 6).trans hz2_bd
    rwa [hstar_det] at hle
  have h18 : L ^ 18 ≤ 16 * L ^ 2 * D ^ 4 := by
    have hcube : (L ^ 6) ^ 3 ≤ (2 * Ls ^ 2 * D ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hstep1 : L ^ 18 ≤ 8 * Ls ^ 6 * D ^ 6 := by nlinarith only [hcube]
    have hstep2 : 8 * Ls ^ 6 * D ^ 6 ≤ 8 * (2 * L ^ 2 * D⁻¹ ^ 2) * D ^ 6 := by
      have : 0 ≤ 8 * D ^ 6 := by positivity
      nlinarith only [h2, this]
    have hsimp : 8 * (2 * L ^ 2 * D⁻¹ ^ 2) * D ^ 6 = 16 * L ^ 2 * D ^ 4 := by
      field_simp [hDpos.ne']; ring
    linarith only [hstep1, hstep2, hsimp]
  have h16 : (L ^ 8) ^ 2 ≤ (4 * D ^ 2) ^ 2 := by
    have hL2pos : 0 < L ^ 2 := pow_pos hLpos 2
    have : L ^ 2 * (L ^ 8) ^ 2 ≤ L ^ 2 * (4 * D ^ 2) ^ 2 := by linarith only [h18]
    exact le_of_mul_le_mul_left this hL2pos
  have h8 : L ^ 8 ≤ 4 * D ^ 2 := by nlinarith only [h16, pow_nonneg hLpos.le 8, pow_nonneg hDpos.le 2]
  exact ⟨z0, hz0_ne, h8⟩

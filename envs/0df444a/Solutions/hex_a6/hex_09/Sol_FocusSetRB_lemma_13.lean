-- Prove2me | solution 1 for FocusSetRB.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:04:16.474474+00:00
-- url     : https://prove2.me/submissions/dea70d19-23b2-41ee-90b8-b2029bf557bb

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_b2.hex_8e.Def_FocusSetRB_scaledCount
import Theorems.hex_73.hex_0d.Thm_FocusSetRB_lemma_12

open FocusSetRB Matrix Finset

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma piBar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    0 ≤ piBar y s a := by
  unfold piBar
  split_ifs with h
  · exact div_nonneg (hy0 s a) h.le
  · norm_num

private lemma piBar_sum_one {y : S → Bool → ℝ} (s : S) :
    ∑ a : Bool, piBar y s a = 1 := by
  rw [Fintype.sum_bool]
  unfold piBar
  split_ifs with h
  · rw [← add_div, add_comm (y s true), div_self h.ne']
  · norm_num

private lemma muStar_mul_piBar {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    muStar y s * piBar y s a = y s a := by
  unfold muStar piBar
  split_ifs with h
  · field_simp [h.ne']
  · have hf : y s false = 0 := by linarith [hy0 s false, hy0 s true]
    have ht : y s true = 0 := by linarith [hy0 s false, hy0 s true]
    cases a <;> simp [hf, ht]

private lemma muStar_vecMul_Ppi {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : muStar y ᵥ* Ppi M y = muStar y := by
  ext s
  have hy0 := hF.2.2.2
  calc (muStar y ᵥ* Ppi M y) s
      = ∑ s', ∑ a : Bool, (muStar y s' * piBar y s' a) * M.P s' a s := by
          simp only [vecMul, dotProduct, Ppi, of_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ s', ∑ a : Bool, y s' a * M.P s' a s := by
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a _ => ?_
          rw [muStar_mul_piBar hy0]
    _ = ∑ a : Bool, y s a := hF.2.1 s
    _ = muStar y s := by simp [muStar, add_comm]

private lemma Ppi_nonneg (M : SingleArmMDP S) {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a) (s s' : S) : 0 ≤ Ppi M y s s' := by
  unfold Ppi
  simp only [of_apply]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (piBar_nonneg hy0 s a) (M.P_nonneg s a s')

private lemma Ppi_row_sum (M : SingleArmMDP S) (y : S → Bool → ℝ) (s : S) :
    ∑ s', Ppi M y s s' = 1 := by
  unfold Ppi
  simp only [of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.P_sum_one, mul_one]
  exact piBar_sum_one s

private lemma sum_scaledCount {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) :
    ∑ s : S, scaledCount x D s = frac D := by
  simp only [scaledCount, frac, ← Finset.sum_div]
  congr 1
  have hcard : ∑ s : S, (D.filter fun i => x i = s).card = D.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := x) (s := D) (t := Finset.univ)
      (fun i _ => Finset.mem_univ (x i))
    exact this.symm
  exact_mod_cast hcard

private lemma scaledCount_nonneg {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) (s : S) :
    0 ≤ scaledCount x D s := by
  unfold scaledCount
  positivity

private lemma scaledCount_eq_sum_ind {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) (s : S) :
    scaledCount x D s = ∑ i ∈ D, if x i = s then (1 : ℝ) / N else 0 := by
  simp [scaledCount, Finset.sum_ite, div_eq_mul_inv]

private lemma scaledCount_vecMul_Ppi {N : ℕ} (M : SingleArmMDP S) (y : S → Bool → ℝ)
    (x : Fin N → S) (D : Finset (Fin N)) (s : S) :
    (scaledCount x D ᵥ* Ppi M y) s = ∑ i ∈ D, Ppi M y (x i) s / N := by
  simp only [vecMul, dotProduct, scaledCount_eq_sum_ind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_div_mul_eq_div]

private lemma sum_prod_single {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : ι → α → ℝ) (hq : ∀ k, ∑ a, q k a = 1) (i : ι) (f : α → ℝ) :
    ∑ x : ι → α, (∏ k, q k (x k)) * f (x i) = ∑ a, q i a * f a := by
  let F : ι → α → ℝ := fun k a => q k a * if k = i then f a else 1
  have hterm : ∀ x : ι → α, (∏ k, q k (x k)) * f (x i) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm]
  rw [← Fintype.prod_sum F]
  have hfactor : ∀ k : ι, ∑ a : α, F k a = if k = i then ∑ a, q i a * f a else 1 := by
    intro k
    dsimp [F]
    split_ifs with h
    · subst h; rfl
    · simp [hq k]
  simp_rw [hfactor]
  simp

private lemma sum_prod_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : ι → α → ℝ) (hq : ∀ k, ∑ a, q k a = 1) {i j : ι} (hij : i ≠ j) (f g : α → ℝ) :
    ∑ x : ι → α, (∏ k, q k (x k)) * (f (x i) * g (x j)) =
      (∑ a, q i a * f a) * (∑ a, q j a * g a) := by
  let F : ι → α → ℝ := fun k a => q k a * (if k = i then f a else 1) * (if k = j then g a else 1)
  have hterm : ∀ x : ι → α, (∏ k, q k (x k)) * (f (x i) * g (x j)) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum F]
  have hfactor : ∀ k : ι, ∑ a : α, F k a =
        if k = i then ∑ a, q i a * f a else if k = j then ∑ a, q j a * g a else 1 := by
    intro k
    dsimp [F]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj, hq k]
  simp_rw [hfactor]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  have hji : j ≠ i := hij.symm
  simp only [hji, ↓reduceIte]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
      (if k = i then ∑ a, q i a * f a else if k = j then ∑ a, q j a * g a else 1) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  rw [hrest, mul_one]

private lemma expected_l2_noise_le {N : ℕ} (hN : 1 ≤ N)
    (M : SingleArmMDP S) {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    (x : Fin N → S) (D : Finset (Fin N)) (aOut : Fin N → Bool) :
    ∑ Ahat, idealLaw y x Ahat *
      ∑ x', stepProb M x (followOn D Ahat aOut) x' *
        ∑ s : S, (scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2 ≤
      4 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let q : Fin N → S → ℝ := fun i s' =>
    ∑ a : Bool, piBar y (x i) a * M.P (x i) (if i ∈ D then a else aOut i) s'
  have hq_nonneg : ∀ i s', 0 ≤ q i s' := fun i s' =>
    Finset.sum_nonneg fun a _ => mul_nonneg (piBar_nonneg hy0 (x i) a) (M.P_nonneg _ _ _)
  have hq_sum : ∀ i, ∑ s', q i s' = 1 := by
    intro i
    simp only [q]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.P_sum_one, mul_one]
    exact piBar_sum_one (x i)
  have hq_D : ∀ i ∈ D, ∀ s', q i s' = Ppi M y (x i) s' := by
    intro i hi s'
    simp [q, hi, Ppi]
  have hmarg : ∀ x' : Fin N → S,
      ∑ Ahat, idealLaw y x Ahat * stepProb M x (followOn D Ahat aOut) x' = ∏ i, q i (x' i) := by
    intro x'
    have hprod : ∀ Ahat : Fin N → Bool,
        idealLaw y x Ahat * stepProb M x (followOn D Ahat aOut) x' =
          ∏ i, (piBar y (x i) (Ahat i) * M.P (x i) (if i ∈ D then Ahat i else aOut i) (x' i)) := by
      intro Ahat
      simp only [idealLaw, stepProb, followOn, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    exact (Fintype.prod_sum fun i a =>
      piBar y (x i) a * M.P (x i) (if i ∈ D then a else aOut i) (x' i)).symm
  let Z : Fin N → S → S → ℝ := fun i s' s =>
    (if s' = s then (1 : ℝ) / N else 0) - Ppi M y (x i) s / N
  have hdiff_eq : ∀ (x' : Fin N → S) (s : S),
      scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s = ∑ i ∈ D, Z i (x' i) s := by
    intro x' s
    simp only [scaledCount_eq_sum_ind, scaledCount_vecMul_Ppi, ← Finset.sum_sub_distrib, Z]
  have hmean0 : ∀ i ∈ D, ∀ s : S, ∑ s' : S, q i s' * Z i s' s = 0 := by
    intro i hi s
    simp only [Z, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hq_sum i, one_mul, hq_D i hi s,
      mul_one_div, sub_self]
  have hLHS :
      ∑ Ahat, idealLaw y x Ahat *
        ∑ x', stepProb M x (followOn D Ahat aOut) x' *
          ∑ s : S, (scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2 =
      ∑ s : S, ∑ i ∈ D, ∑ s' : S, q i s' * (Z i s' s) ^ 2 := by
    calc ∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut) x' *
            ∑ s : S, (scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2
        = ∑ Ahat, ∑ x' : Fin N → S,
            idealLaw y x Ahat * stepProb M x (followOn D Ahat aOut) x' *
              ∑ s : S, (scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2 := by
            refine Finset.sum_congr rfl fun Ahat _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x' _ => by ring
      _ = ∑ x' : Fin N → S, (∑ Ahat, idealLaw y x Ahat * stepProb M x (followOn D Ahat aOut) x') *
            ∑ s : S, (scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ x' : Fin N → S, (∏ k, q k (x' k)) * ∑ s : S, (∑ i ∈ D, Z i (x' i) s) ^ 2 := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [hmarg x']
            congr 1
            refine Finset.sum_congr rfl fun s _ => by rw [hdiff_eq]
      _ = ∑ s : S, ∑ x' : Fin N → S, (∏ k, q k (x' k)) * (∑ i ∈ D, Z i (x' i) s) ^ 2 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ s : S, ∑ i ∈ D, ∑ j ∈ D,
            ∑ x' : Fin N → S, (∏ k, q k (x' k)) * (Z i (x' i) s * Z j (x' j) s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hexp : ∀ x' : Fin N → S,
                (∏ k, q k (x' k)) * (∑ i ∈ D, Z i (x' i) s) ^ 2 =
                  ∑ i ∈ D, ∑ j ∈ D, (∏ k, q k (x' k)) * (Z i (x' i) s * Z j (x' j) s) := by
              intro x'
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
            simp_rw [hexp]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ s : S, ∑ i ∈ D, ∑ s' : S, q i s' * (Z i s' s) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.add_sum_erase _ _ hi]
            have hzero : ∑ j ∈ D.erase i,
                ∑ x' : Fin N → S, (∏ k, q k (x' k)) * (Z i (x' i) s * Z j (x' j) s) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              rw [sum_prod_pair q hq_sum hji.symm (fun a => Z i a s) (fun a => Z j a s),
                hmean0 i hi s, zero_mul]
            rw [hzero, add_zero]
            simp_rw [← sq]
            exact sum_prod_single q hq_sum i (fun a => (Z i a s) ^ 2)
  rw [hLHS, Finset.sum_comm]
  have hsingle : ∀ i ∈ D, ∑ s : S, ∑ s' : S, q i s' * (Z i s' s) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
    intro i _
    rw [Finset.sum_comm]
    calc ∑ s' : S, ∑ s : S, q i s' * (Z i s' s) ^ 2
        = ∑ s' : S, q i s' * ∑ s : S, (Z i s' s) ^ 2 := by simp_rw [← Finset.mul_sum]
      _ ≤ ∑ s' : S, q i s' * (4 / (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (hq_nonneg i s')
          have hl1 : ∑ s : S, |Z i s' s| ≤ 2 / (N : ℝ) := by
            calc ∑ s : S, |Z i s' s|
                ≤ ∑ s : S, (|if s' = s then (1 : ℝ) / N else 0| + |Ppi M y (x i) s / N|) :=
                  Finset.sum_le_sum fun s _ => abs_sub _ _
              _ = (∑ s : S, if s' = s then (1 : ℝ) / N else 0) +
                    ∑ s : S, Ppi M y (x i) s / N := by
                  rw [Finset.sum_add_distrib]
                  congr 1
                  · refine Finset.sum_congr rfl fun s _ => ?_
                    split_ifs <;> simp [abs_of_nonneg, hN_pos.le]
                  · refine Finset.sum_congr rfl fun s _ =>
                      abs_of_nonneg (div_nonneg (Ppi_nonneg M hy0 (x i) s) hN_pos.le)
              _ = 1 / (N : ℝ) + 1 / (N : ℝ) := by
                  simp [Finset.sum_ite_eq, ← Finset.sum_div, Ppi_row_sum]
              _ = 2 / (N : ℝ) := by ring
          calc ∑ s : S, (Z i s' s) ^ 2
              = ∑ s : S, |Z i s' s| ^ 2 := Finset.sum_congr rfl fun s _ => (sq_abs _).symm
            _ ≤ (∑ s : S, |Z i s' s|) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun s _ => abs_nonneg _
            _ ≤ (2 / (N : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1 2
            _ = 4 / (N : ℝ) ^ 2 := by ring
      _ = 4 / (N : ℝ) ^ 2 := by rw [← Finset.sum_mul, hq_sum i, one_mul]
  calc ∑ i ∈ D, ∑ s : S, ∑ s' : S, q i s' * (Z i s' s) ^ 2
      ≤ ∑ _i ∈ D, (4 / (N : ℝ) ^ 2) := Finset.sum_le_sum hsingle
    _ = (D.card : ℝ) * (4 / (N : ℝ) ^ 2) := by simp
    _ ≤ (N : ℝ) * (4 / (N : ℝ) ^ 2) := by
        have hDN : (D.card : ℝ) ≤ (N : ℝ) := by
          have : D.card ≤ Fintype.card (Fin N) := Finset.card_le_univ D
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        exact mul_le_mul_of_nonneg_right hDN (by positivity)
    _ = 4 / (N : ℝ) := by field_simp [hN_pos.ne']

private lemma idealLaw_nonneg {N : ℕ} {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    (x : Fin N → S) (Ahat : Fin N → Bool) : 0 ≤ idealLaw y x Ahat :=
  Finset.prod_nonneg fun i _ => piBar_nonneg hy0 (x i) (Ahat i)

private lemma idealLaw_sum_one {N : ℕ} (y : S → Bool → ℝ) (x : Fin N → S) :
    ∑ Ahat, idealLaw y x Ahat = 1 := by
  unfold idealLaw
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => piBar_sum_one (x i)

private lemma stepProb_nonneg {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S) (A : Fin N → Bool)
    (x' : Fin N → S) : 0 ≤ stepProb M x A x' :=
  Finset.prod_nonneg fun i _ => M.P_nonneg (x i) (A i) (x' i)

private lemma stepProb_sum_one {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S) (A : Fin N → Bool) :
    ∑ x', stepProb M x A x' = 1 := by
  unfold stepProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => M.P_sum_one (x i) (A i)

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N : ℕ} (hN : 1 ≤ N) (x : Fin N → S) (D : Finset (Fin N)) (aOut : Fin N → Bool) :
    ∑ Ahat, idealLaw y x Ahat *
        ∑ x', stepProb M x (followOn D Ahat aOut) x' * max (l1Dev y x' D - l1Dev y x D) 0 ≤
      2 * Real.sqrt (Fintype.card S) / Real.sqrt N := by
  have hF := hy.1
  have hy0 := hF.2.2.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card S : ℝ) := by positivity
  have hnonexp :
      ∑ s : S, |(scaledCount x D ᵥ* Ppi M y) s - frac D * muStar y s| ≤ l1Dev y x D := by
    by_cases hD : D = ∅
    · subst hD
      have hsc0 : scaledCount x ∅ = 0 := by ext s; simp [scaledCount]
      have hfr0 : frac (∅ : Finset (Fin N)) = 0 := by simp [frac]
      simp [l1Dev, hsc0, hfr0]
    · have hDpos : 0 < frac D := by
        unfold frac
        have hcard : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
        exact div_pos (by exact_mod_cast hcard) hN_pos
      let v : S → ℝ := (frac D)⁻¹ • scaledCount x D
      have hv0 : ∀ s, 0 ≤ v s := fun s => mul_nonneg (inv_nonneg.mpr hDpos.le) (scaledCount_nonneg x D s)
      have hv1 : ∑ s, v s = 1 := by
        simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_scaledCount,
          inv_mul_cancel₀ hDpos.ne']
      have h12 := FocusSetRB.lemma_12 M hα0 hα1 hy hU v hv0 hv1
      have hscaled := mul_le_mul_of_nonneg_left h12 hDpos.le
      have hL : frac D * ∑ s, |((v - muStar y) ᵥ* Ppi M y) s| =
          ∑ s, |(scaledCount x D ᵥ* Ppi M y) s - frac D * muStar y s| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← abs_of_nonneg hDpos.le, ← abs_mul, abs_of_nonneg hDpos.le]
        rw [sub_vecMul, muStar_vecMul_Ppi hF, Pi.sub_apply]
        congr 1
        simp only [v, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_sub]
        rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
      have hR : frac D * ∑ s, |v s - muStar y s| = l1Dev y x D := by
        rw [Finset.mul_sum]
        unfold l1Dev
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← abs_of_nonneg hDpos.le, ← abs_mul, abs_of_nonneg hDpos.le]
        congr 1
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_sub]
        rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
      rwa [hL, hR] at hscaled
  have hpoint : ∀ x' : Fin N → S,
      max (l1Dev y x' D - l1Dev y x D) 0 ≤
        ∑ s : S, |scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s| := by
    intro x'
    refine max_le ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have htri : l1Dev y x' D - ∑ s, |(scaledCount x D ᵥ* Ppi M y) s - frac D * muStar y s| ≤
        ∑ s : S, |scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s| := by
      unfold l1Dev
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have h := abs_sub_abs_le_abs_sub (scaledCount x' D s - frac D * muStar y s)
        ((scaledCount x D ᵥ* Ppi M y) s - frac D * muStar y s)
      simpa [sub_sub_sub_cancel_right] using h
    linarith
  let w : (Fin N → Bool) × (Fin N → S) → ℝ := fun p =>
    idealLaw y x p.1 * stepProb M x (followOn D p.1 aOut) p.2
  let f : (Fin N → Bool) × (Fin N → S) → ℝ := fun p =>
    ∑ s : S, |scaledCount p.2 D s - (scaledCount x D ᵥ* Ppi M y) s|
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (idealLaw_nonneg hy0 x p.1) (stepProb_nonneg M x _ p.2)
  have hw_sum : ∑ p, w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [w, ← Finset.mul_sum, stepProb_sum_one, mul_one]
    exact idealLaw_sum_one y x
  have hcs : (∑ p, w p * f p) ^ 2 ≤ ∑ p, w p * (f p) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * f p)
    have h1 : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * f p) = w p * f p := by
      intro p; rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p)]
    have h2 : ∀ p, (Real.sqrt (w p)) ^ 2 = w p := fun p => Real.sq_sqrt (hw_nn p)
    have h3 : ∀ p, (Real.sqrt (w p) * f p) ^ 2 = w p * (f p) ^ 2 := by
      intro p; rw [mul_pow, Real.sq_sqrt (hw_nn p)]
    simp_rw [h1, h2, h3, hw_sum, one_mul] at h
    exact h
  have hf_sq : ∀ p, (f p) ^ 2 ≤ (Fintype.card S : ℝ) *
      ∑ s : S, (scaledCount p.2 D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2 := by
    intro p
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun s : S => |scaledCount p.2 D s - (scaledCount x D ᵥ* Ppi M y) s|)
    simpa [f, sq_abs] using h
  have hsq_bound : ∑ p, w p * (f p) ^ 2 ≤ 4 * (Fintype.card S : ℝ) / (N : ℝ) := by
    calc ∑ p, w p * (f p) ^ 2
        ≤ ∑ p, w p * ((Fintype.card S : ℝ) *
            ∑ s : S, (scaledCount p.2 D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hf_sq p) (hw_nn p)
      _ = (Fintype.card S : ℝ) *
          (∑ Ahat, idealLaw y x Ahat *
            ∑ x', stepProb M x (followOn D Ahat aOut) x' *
              ∑ s : S, (scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s) ^ 2) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Ahat _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => by dsimp [w]; ring
      _ ≤ (Fintype.card S : ℝ) * (4 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (expected_l2_noise_le hN M hy0 x D aOut) hcard_nn
      _ = 4 * (Fintype.card S : ℝ) / (N : ℝ) := by ring
  have hwf_le : ∑ p, w p * f p ≤ 2 * Real.sqrt (Fintype.card S) / Real.sqrt N := by
    have hsq_final : (∑ p, w p * f p) ^ 2 ≤ (2 * Real.sqrt (Fintype.card S) / Real.sqrt N) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hcard_nn, Real.sq_sqrt hN_pos.le]
      norm_num
      exact le_trans hcs hsq_bound
    have h1 : 0 ≤ ∑ p, w p * f p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hw_nn p) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h2 : 0 ≤ 2 * Real.sqrt (Fintype.card S) / Real.sqrt N := by positivity
    nlinarith
  calc ∑ Ahat, idealLaw y x Ahat *
        ∑ x', stepProb M x (followOn D Ahat aOut) x' * max (l1Dev y x' D - l1Dev y x D) 0
      ≤ ∑ Ahat, idealLaw y x Ahat *
          ∑ x', stepProb M x (followOn D Ahat aOut) x' *
            ∑ s : S, |scaledCount x' D s - (scaledCount x D ᵥ* Ppi M y) s| :=
        Finset.sum_le_sum fun Ahat _ =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x' _ =>
              mul_le_mul_of_nonneg_left (hpoint x') (stepProb_nonneg M x _ x'))
            (idealLaw_nonneg hy0 x Ahat)
    _ = ∑ p, w p * f p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun Ahat _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => by dsimp [w, f]; ring
    _ ≤ 2 * Real.sqrt (Fintype.card S) / Real.sqrt N := hwf_le

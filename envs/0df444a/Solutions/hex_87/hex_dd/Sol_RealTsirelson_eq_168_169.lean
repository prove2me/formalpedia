-- Prove2me | solution 1 for RealTsirelson.eq_168_169
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:32:14.341435+00:00
-- url     : https://prove2.me/submissions/86fa6b72-f9a4-4815-a005-299d0b3d9821

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion

open scoped Kronecker Matrix

open RealTsirelson

private lemma rtc_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rtc_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rtc_apply, RealQT.I2, RealQT.J2]

private lemma rtc_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rtc_apply, RealQT.I2, RealQT.J2]

private lemma rtc_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rtc_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rtc_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rtc_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rtc_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rtc_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rtc_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rtc_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rtc_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rtc_apply, rtc_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rtc_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rtc_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rtc_10] using this

/-- The Jordan–Wigner sign `∏_{k<j} (-1)^{n_k}`. -/
private def rtcSg {m : ℕ} (j : Fin m) (n : Fock m) : ℂ :=
  ∏ k ∈ Finset.univ.filter (fun k => k < j), (-1 : ℂ) ^ (n k).val

private lemma rtcSg_congr {m : ℕ} (j : Fin m) (n n' : Fock m) (h : ∀ k, k < j → n k = n' k) :
    rtcSg j n = rtcSg j n' := by
  unfold rtcSg
  apply Finset.prod_congr rfl
  intro k hk
  rw [h k (Finset.mem_filter.mp hk).2]

private lemma rtcSg_sq {m : ℕ} (j : Fin m) (n : Fock m) : rtcSg j n * rtcSg j n = 1 := by
  unfold rtcSg
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  rw [← mul_pow]
  norm_num

private lemma rtcSg_star {m : ℕ} (j : Fin m) (n : Fock m) : star (rtcSg j n) = rtcSg j n := by
  unfold rtcSg
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp

private lemma rtcSg_update_lt {m : ℕ} (i j : Fin m) (hij : i < j) (n : Fock m) (b : Fin 2) :
    rtcSg j (Function.update n i b) * (-1 : ℂ) ^ (n i).val = rtcSg j n * (-1 : ℂ) ^ b.val := by
  unfold rtcSg
  have hi : i ∈ Finset.univ.filter (fun k => k < j) := by simp [hij]
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  have : ∏ k ∈ (Finset.univ.filter (fun k => k < j)).erase i,
      (-1 : ℂ) ^ ((Function.update n i b) k).val =
      ∏ k ∈ (Finset.univ.filter (fun k => k < j)).erase i, (-1 : ℂ) ^ (n k).val := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  ring

private lemma rtcSg_update_ge {m : ℕ} (i j : Fin m) (hij : j ≤ i) (n : Fock m) (b : Fin 2) :
    rtcSg j (Function.update n i b) = rtcSg j n :=
  rtcSg_congr j _ _ (fun k hk => Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hk hij)) _ _)

private lemma rtc_ann_apply {m : ℕ} (j : Fin m) (n n' : Fock m) :
    annihilation m j n n' = if n' j = 1 ∧ n = Function.update n' j 0 then rtcSg j n' else 0 := by
  simp only [annihilation, Matrix.of_apply]
  by_cases h : n' j = 1 ∧ n = Function.update n' j 0
  · rw [if_pos h]
    obtain ⟨h1, rfl⟩ := h
    rw [if_pos ⟨fun k hk => Function.update_of_ne hk _ _, Function.update_self .., h1⟩]
    exact rtcSg_congr j _ _ (fun k hk => Function.update_of_ne (ne_of_lt hk) _ _)
  · rw [if_neg h, if_neg]
    rintro ⟨hk, h0, h1⟩
    apply h ⟨h1, ?_⟩
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [h0]
    · rw [Function.update_of_ne hkj]; exact hk k hkj

private lemma rtc_annH_apply {m : ℕ} (j : Fin m) (n n' : Fock m) :
    (annihilation m j)ᴴ n n' = if n j = 1 ∧ n' = Function.update n j 0 then rtcSg j n else 0 := by
  rw [Matrix.conjTranspose_apply, rtc_ann_apply]
  split_ifs <;> simp [rtcSg_star]

private lemma rtc_mul_ann {m : ℕ} (M : Matrix (Fock m) (Fock m) ℂ) (j : Fin m) (n n'' : Fock m) :
    (M * annihilation m j) n n'' =
      if n'' j = 1 then M n (Function.update n'' j 0) * rtcSg j n'' else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [rtc_ann_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update n'' j 0)]
    · simp [h]
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    simp [h]

private lemma rtc_annH_mul {m : ℕ} (M : Matrix (Fock m) (Fock m) ℂ) (j : Fin m) (n n'' : Fock m) :
    ((annihilation m j)ᴴ * M) n n'' =
      if n j = 1 then rtcSg j n * M (Function.update n j 0) n'' else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [rtc_annH_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update n j 0)]
    · simp [h]
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    simp [h]

private lemma rtc_mul_annH {m : ℕ} (M : Matrix (Fock m) (Fock m) ℂ) (j : Fin m) (n n'' : Fock m) :
    (M * (annihilation m j)ᴴ) n n'' =
      if n'' j = 0 then M n (Function.update n'' j 1) * rtcSg j (Function.update n'' j 1)
      else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [rtc_annH_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update n'' j 1)]
    · rw [if_pos]
      refine ⟨Function.update_self .., ?_⟩
      rw [Function.update_idem]
      exact (Function.update_eq_self_iff.mpr h.symm).symm
    · intro b _ hb
      rw [if_neg, mul_zero]
      rintro ⟨hb1, hb2⟩
      apply hb
      rw [hb2, Function.update_idem]
      exact (Function.update_eq_self_iff.mpr hb1.symm).symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg, mul_zero]
    rintro ⟨_, hb2⟩
    apply h
    rw [hb2, Function.update_self]

/-- `{a_i, a_j} = 0`. -/
private lemma rtc_car1 {m : ℕ} (i j : Fin m) :
    annihilation m i * annihilation m j + annihilation m j * annihilation m i = 0 := by
  ext n n''
  rw [Matrix.add_apply, rtc_mul_ann, rtc_mul_ann, rtc_ann_apply, rtc_ann_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
      Function.update_comm (Ne.symm hij)]
    by_cases hi : n'' i = 1 <;> by_cases hj : n'' j = 1 <;>
      by_cases hn : n = Function.update (Function.update n'' i 0) j 0 <;> simp [hi, hj, hn]
    -- remaining: the sign identity
    rcases lt_or_gt_of_ne hij with h | h
    · have e1 := rtcSg_update_ge j i h.le n'' 0
      have e2 := rtcSg_update_lt i j h n'' 0
      rw [hi] at e2
      simp at e2
      rw [e1]
      linear_combination (-(rtcSg i n'')) * e2
    · have e1 := rtcSg_update_ge i j h.le n'' 0
      have e2 := rtcSg_update_lt j i h n'' 0
      rw [hj] at e2
      simp at e2
      rw [e1]
      linear_combination (-(rtcSg j n'')) * e2

/-- `{a_i, a_j†} = δ_ij`. -/
private lemma rtc_car2 {m : ℕ} (i j : Fin m) :
    annihilation m i * (annihilation m j)ᴴ + (annihilation m j)ᴴ * annihilation m i =
      if i = j then 1 else 0 := by
  ext n n''
  rw [Matrix.add_apply, rtc_mul_annH, rtc_annH_mul, rtc_ann_apply, rtc_ann_apply]
  have fin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Matrix.one_apply, Function.update_idem, Function.update_self]
    simp only [true_and]
    by_cases h0 : n'' i = 0
    · have hu : Function.update n'' i 0 = n'' := Function.update_eq_self_iff.mpr h0.symm
      rw [if_pos h0, hu]
      have h1' : ¬ n'' i = 1 := by rw [h0]; decide
      by_cases hnn : n = n''
      · subst hnn; simp [h1', rtcSg_sq]
      · simp [hnn, h1']
    · have h1' : n'' i = 1 := by
        rcases fin2 (n'' i) with h | h
        · exact absurd h h0
        · exact h
      rw [if_neg h0, zero_add]
      by_cases hn1 : n i = 1
      · rw [if_pos hn1]
        by_cases hnn : n = n''
        · subst hnn; simp [rtcSg_sq, hn1]
        · have : ¬ (Function.update n i 0 = Function.update n'' i 0) := by
            intro h; apply hnn; funext k
            by_cases hk : k = i
            · subst hk; rw [hn1, h1']
            · have := congrFun h k
              simpa [Function.update_of_ne hk] using this
          simp [hnn, this]
      · rw [if_neg hn1]
        have hnn : n ≠ n'' := by intro h; subst h; exact hn1 h1'
        simp [hnn]
  · rw [if_neg hij, Matrix.zero_apply, Function.update_of_ne hij]
    by_cases hC : n'' j = 0 ∧ n'' i = 1 ∧ n = Function.update (Function.update n'' j 1) i 0
    · obtain ⟨h0, h1, rfl⟩ := hC
      have hnj : (Function.update (Function.update n'' j 1) i 0) j = 1 := by
        rw [Function.update_of_ne (Ne.symm hij), Function.update_self]
      have hupd : Function.update (Function.update (Function.update n'' j 1) i 0) j 0 =
          Function.update n'' i 0 := by
        funext k
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_self, Function.update_of_ne (Ne.symm hij), h0]
        · by_cases hki : k = i
          · subst hki
            rw [Function.update_of_ne hkj, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hkj, Function.update_of_ne hki, Function.update_of_ne hkj,
              Function.update_of_ne hki]
      rw [if_pos h0, if_pos ⟨h1, rfl⟩, if_pos hnj, if_pos ⟨h1, hupd⟩]
      have ejj : rtcSg j (Function.update n'' j 1) = rtcSg j n'' :=
        rtcSg_update_ge j j le_rfl n'' 1
      rcases lt_or_gt_of_ne hij with h | h
      · have e1 : rtcSg i (Function.update n'' j 1) = rtcSg i n'' :=
          rtcSg_update_ge j i h.le n'' 1
        have e2 := rtcSg_update_lt i j h (Function.update n'' j 1) 0
        rw [Function.update_of_ne hij, h1] at e2
        simp only [Fin.val_one, Fin.val_zero] at e2
        rw [e1, ejj]
        rw [ejj] at e2
        linear_combination (-(rtcSg i n'')) * e2
      · have e1 := rtcSg_update_lt j i h n'' 1
        rw [h0] at e1
        simp only [Fin.val_one, Fin.val_zero] at e1
        have e3 : rtcSg j (Function.update (Function.update n'' j 1) i 0) =
            rtcSg j (Function.update n'' j 1) := rtcSg_update_ge i j h.le _ 0
        rw [e3, ejj]
        linear_combination (rtcSg j n'') * e1
    · have hA : ∀ (_ : n'' j = 0),
          ¬ (n'' i = 1 ∧ n = Function.update (Function.update n'' j 1) i 0) :=
        fun h0 h => hC ⟨h0, h⟩
      have hB : ∀ (_ : n j = 1),
          ¬ (n'' i = 1 ∧ Function.update n j 0 = Function.update n'' i 0) := by
        rintro hn1 ⟨h1, h⟩
        apply hC
        have h0 : n'' j = 0 := by
          have := congrFun h j
          rw [Function.update_self, Function.update_of_ne (Ne.symm hij)] at this
          exact this.symm
        refine ⟨h0, h1, ?_⟩
        funext k
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_of_ne (Ne.symm hij), Function.update_self, hn1]
        · by_cases hki : k = i
          · subst hki
            have := congrFun h k
            rw [Function.update_of_ne hkj, Function.update_self] at this
            rw [Function.update_self, this]
          · have := congrFun h k
            rw [Function.update_of_ne hkj, Function.update_of_ne hki] at this
            rw [Function.update_of_ne hki, Function.update_of_ne hkj, this]
      by_cases h0 : n'' j = 0
      · rw [if_pos h0, if_neg (hA h0), zero_mul, zero_add]
        by_cases hn1 : n j = 1
        · rw [if_pos hn1, if_neg (hB hn1), mul_zero]
        · rw [if_neg hn1]
      · rw [if_neg h0, zero_add]
        by_cases hn1 : n j = 1
        · rw [if_pos hn1, if_neg (hB hn1), mul_zero]
        · rw [if_neg hn1]

/-- **Equations (168)–(169)** (Section 4.3.2, arXiv:2610.06767v1, p. 38). For the annihilation
operators `a_j` of `m` fermionic modes and their realifications `ã_j = Γ(a_j)`: the realified
creation operator is the transpose, `Γ(a_j†) = ã_jᵀ` (168), and the CAR hold over the reals,
`{ã_i, ã_j} = 0`, `{ã_iᵀ, ã_jᵀ} = 0`, `{ã_i, ã_jᵀ} = δ_ij 1_{2d_m}` (169). -/
theorem solution (m : ℕ) :
    (∀ j, RealQT.stdMap (annihilation m j)ᴴ = (RealQT.stdMap (annihilation m j))ᵀ) ∧
      (∀ i j, RealQT.stdMap (annihilation m i) * RealQT.stdMap (annihilation m j) +
        RealQT.stdMap (annihilation m j) * RealQT.stdMap (annihilation m i) = 0) ∧
      (∀ i j, (RealQT.stdMap (annihilation m i))ᵀ * (RealQT.stdMap (annihilation m j))ᵀ +
        (RealQT.stdMap (annihilation m j))ᵀ * (RealQT.stdMap (annihilation m i))ᵀ = 0) ∧
      ∀ i j, RealQT.stdMap (annihilation m i) * (RealQT.stdMap (annihilation m j))ᵀ +
        (RealQT.stdMap (annihilation m j))ᵀ * RealQT.stdMap (annihilation m i) =
          if i = j then 1 else 0 := by
  have hzero : RealQT.stdMap (0 : Matrix (Fock m) (Fock m) ℂ) = 0 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [rtc_apply]
  refine ⟨fun j => rtc_conjTranspose _, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [← rtc_mul, ← rtc_mul, ← rtc_add, rtc_car1, hzero]
  · rw [← rtc_conjTranspose, ← rtc_conjTranspose,
      ← rtc_mul, ← rtc_mul, ← rtc_add, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
      ← Matrix.conjTranspose_add, rtc_car1 j i, Matrix.conjTranspose_zero, hzero]
  · rw [← rtc_conjTranspose, ← rtc_mul, ← rtc_mul, ← rtc_add, rtc_car2]
    split_ifs
    · exact rtc_one
    · exact hzero

-- Prove2me | solution 1 for FourBlockIP.Thm2.augment_nfold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:38.443348+00:00
-- url     : https://prove2.me/submissions/8ec2f98e-c0c8-47d6-b210-0126c9818b41

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance
namespace FourBlockIP.Thm2Aux.N
open FourBlockIP.FPT FourBlockIP.Thm2
def width (I : Instance) (i : Fin I.n) : ℕ := I.t + I.s + if i.val + 1 = I.n then I.r else 0
theorem width_le (I : Instance) (i : Fin I.n) : width I i ≤ I.t + I.s + I.r := by
  unfold width; split_ifs <;> omega
theorem width_of_lt (I : Instance) (i : Fin I.n) (h : i.val + 1 < I.n) :
    width I i = I.t + I.s := by
  unfold width; rw [if_neg (by omega)]; rfl
def Bm (I : Instance) (i : Fin I.n) : Matrix (Fin I.r) (Fin (width I i)) ℤ := fun q j =>
  if h : j.val < I.t then I.B i q ⟨j.val, h⟩
  else if j.val < I.t + I.s then 0 else if j.val - I.t - I.s = q.val then 1 else 0
def Dm (I : Instance) (i : Fin I.n) : Matrix (Fin I.s) (Fin (width I i)) ℤ := fun q j =>
  if h : j.val < I.t then I.D i q ⟨j.val, h⟩
  else if j.val < I.t + I.s then (if j.val - I.t = q.val then 1 else 0) else 0
def er (I : Instance) : Fin I.r ⊕ (Fin I.n × Fin I.s) ≃ Fin (I.r + I.n * I.s) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
theorem rowIdx_er (I : Instance) (row : Fin I.r ⊕ (Fin I.n × Fin I.s)) :
    rowIdx I (er I row) = row := by
  cases row <;> simp [rowIdx, er]
theorem er_inl (I : Instance) (q : Fin I.r) : (er I (.inl q)).val = q.val := by
  simp [er]
theorem er_inr (I : Instance) (i : Fin I.n) (q : Fin I.s) :
    (er I (.inr (i, q))).val = I.r + i.val * I.s + q.val := by
  simp [er, finProdFinEquiv_apply_val]; ring
theorem sum_width (I : Instance) (hn : 1 ≤ I.n) :
    ∑ i, width I i = I.n * I.t + (I.r + I.n * I.s) := by
  unfold width
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨I.n - 1, by omega⟩ : Fin I.n)]
  · rw [if_pos (by simp; omega)]; ring
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; ext; simp; omega
  · intro h; exact absurd (Finset.mem_univ _) h
def ec (I : Instance) (hn : 1 ≤ I.n) :
    (Σ i, Fin (width I i)) ≃ Fin (I.n * I.t + (I.r + I.n * I.s)) :=
  finSigmaFinEquiv.trans (finCongr (sum_width I hn))
theorem ec_val (I : Instance) (hn : 1 ≤ I.n) (i : Fin I.n) (j : Fin (width I i)) :
    (ec I hn ⟨i, j⟩).val =
      (∑ h ∈ Finset.univ.filter (fun h : Fin I.n => h < i), width I h) + j.val := by
  simp only [ec, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  congr 1
  have e1 : ∑ i' : Fin i.val, width I (Fin.castLE i.2.le i') = ∑ _i' : Fin i.val, (I.t + I.s) :=
    Finset.sum_congr rfl fun i' _ => width_of_lt I _ (by simp; omega)
  have e2 : ∑ h ∈ Finset.univ.filter (fun h : Fin I.n => h < i), width I h =
      ∑ _h ∈ Finset.univ.filter (fun h : Fin I.n => h < i), (I.t + I.s) := by
    refine Finset.sum_congr rfl fun h hh => width_of_lt I _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have := Fin.lt_def.1 hh; omega
  rw [e1, e2, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have : (Finset.univ.filter (fun h : Fin I.n => h < i)) =
      (Finset.univ.filter (fun h : Fin I.n => h.val < i.val)) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def
  rw [this, Fin.card_filter_val_lt]; omega
def phi (I : Instance) (c : Σ i, Fin (width I i)) : Fin (I.n * I.t + (I.r + I.n * I.s)) :=
  if h1 : c.2.val < I.t then
    ⟨(finProdFinEquiv (c.1, (⟨c.2.val, h1⟩ : Fin I.t))).val,
      by have := (finProdFinEquiv (c.1, (⟨c.2.val, h1⟩ : Fin I.t))).isLt; omega⟩
  else if h2 : c.2.val < I.t + I.s then
    ⟨I.n * I.t + I.r + (finProdFinEquiv (c.1, (⟨c.2.val - I.t, by omega⟩ : Fin I.s))).val,
      by have := (finProdFinEquiv (c.1, (⟨c.2.val - I.t, by omega⟩ : Fin I.s))).isLt; omega⟩
  else ⟨I.n * I.t + (c.2.val - I.t - I.s),
      by have := c.2.isLt; have := width_le I c.1; omega⟩
theorem last_of_big (I : Instance) (i : Fin I.n) (j : Fin (width I i)) (h : ¬ j.val < I.t + I.s) :
    i.val + 1 = I.n := by
  have := j.isLt; unfold width at this; split_ifs at this with hh
  · exact hh
  · omega
theorem fp_lt (a b : ℕ) (x : Fin a) (y : Fin b) :
    y.val + b * x.val < a * b := by
  have := (finProdFinEquiv (x, y)).isLt
  rwa [finProdFinEquiv_apply_val] at this
theorem fp_inj (a b : ℕ) (x x' : Fin a) (y y' : Fin b)
    (h : y.val + b * x.val = y'.val + b * x'.val) : x = x' ∧ y = y' := by
  have : finProdFinEquiv (x, y) = finProdFinEquiv (x', y') := by
    ext; simp only [finProdFinEquiv_apply_val]; exact h
  have := finProdFinEquiv.injective this
  simpa using this
theorem phi_val1 (I : Instance) (i : Fin I.n) (j : Fin (width I i)) (h1 : j.val < I.t) :
    (phi I ⟨i, j⟩).val = j.val + I.t * i.val := by
  simp [phi, h1, finProdFinEquiv_apply_val]
theorem phi_val2 (I : Instance) (i : Fin I.n) (j : Fin (width I i)) (h1 : ¬ j.val < I.t)
    (h2 : j.val < I.t + I.s) :
    (phi I ⟨i, j⟩).val = I.n * I.t + I.r + ((j.val - I.t) + I.s * i.val) := by
  simp [phi, h1, h2, finProdFinEquiv_apply_val]
theorem phi_val3 (I : Instance) (i : Fin I.n) (j : Fin (width I i))
    (h2 : ¬ j.val < I.t + I.s) :
    (phi I ⟨i, j⟩).val = I.n * I.t + (j.val - I.t - I.s) := by
  have h1 : ¬ j.val < I.t := by omega
  simp [phi, h1, h2]
theorem phi_injective (I : Instance) : Function.Injective (phi I) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hv := congrArg Fin.val h
  have hw := width_le I i; have hw' := width_le I i'
  have hj := j.isLt; have hj' := j'.isLt
  have key : i = i' ∧ j.val = j'.val := by
    by_cases h1 : j.val < I.t <;> by_cases h1' : j'.val < I.t
    · rw [phi_val1 I i j h1, phi_val1 I i' j' h1'] at hv
      obtain ⟨e1, e2⟩ := fp_inj I.n I.t i i' ⟨j, h1⟩ ⟨j', h1'⟩ hv
      exact ⟨e1, congrArg Fin.val e2⟩
    · have b1 := fp_lt I.n I.t i ⟨j, h1⟩
      simp only at b1
      rw [phi_val1 I i j h1] at hv
      by_cases h2' : j'.val < I.t + I.s
      · rw [phi_val2 I i' j' h1' h2'] at hv; omega
      · rw [phi_val3 I i' j' h2'] at hv; omega
    · have b1 := fp_lt I.n I.t i' ⟨j', h1'⟩
      simp only at b1
      rw [phi_val1 I i' j' h1'] at hv
      by_cases h2 : j.val < I.t + I.s
      · rw [phi_val2 I i j h1 h2] at hv; omega
      · rw [phi_val3 I i j h2] at hv; omega
    · by_cases h2 : j.val < I.t + I.s <;> by_cases h2' : j'.val < I.t + I.s
      · rw [phi_val2 I i j h1 h2, phi_val2 I i' j' h1' h2'] at hv
        obtain ⟨e1, e2⟩ := fp_inj I.n I.s i i' ⟨j.val - I.t, by omega⟩ ⟨j'.val - I.t, by omega⟩
          (by simp only; omega)
        have := congrArg Fin.val e2
        simp only at this
        exact ⟨e1, by omega⟩
      · rw [phi_val2 I i j h1 h2, phi_val3 I i' j' h2'] at hv; omega
      · rw [phi_val3 I i j h2, phi_val2 I i' j' h1' h2'] at hv; omega
      · rw [phi_val3 I i j h2, phi_val3 I i' j' h2'] at hv
        have a := last_of_big I i j h2
        have b := last_of_big I i' j' h2'
        exact ⟨Fin.ext (by omega), by omega⟩
  obtain ⟨rfl, hj⟩ := key
  rw [Fin.ext hj]
theorem phi_bijective (I : Instance) (hn : 1 ≤ I.n) : Function.Bijective (phi I) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨phi_injective I, ?_⟩
  rw [Fintype.card_sigma]
  simp [sum_width I hn]
end FourBlockIP.Thm2Aux.N
namespace FourBlockIP.Thm2Aux.N
open FourBlockIP.FPT FourBlockIP.Thm2
theorem aug_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m) (c : Fin (n + m))
    (h : c.val < n) : augment A a c = A a ⟨c.val, h⟩ := by
  simp [augment, h]
theorem aug_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m) (c : Fin (n + m))
    (h : ¬ c.val < n) : augment A a c = if c.val - n = a.val then 1 else 0 := by
  simp [augment, h]
theorem augment_nfold (I : Instance) (hn : 1 ≤ I.n) :
    ∃ σ : Equiv.Perm (Fin (I.n * I.t + (I.r + I.n * I.s))),
      (⟨I.r + I.n * I.s, I.n * I.t + (I.r + I.n * I.s), (augment (fwA I)).submatrix id σ⟩ :
        SizedMatrix) ∈ nfold I.r I.s (max I.delta 1) := by
  classical
  let σ : Equiv.Perm (Fin (I.n * I.t + (I.r + I.n * I.s))) :=
    (ec I hn).symm.trans (Equiv.ofBijective (phi I) (phi_bijective I hn))
  have hσ : ∀ col, σ (ec I hn col) = phi I col := by
    intro col; simp [σ]
  have hδ : (I.delta : ℤ) ≤ ((max I.delta 1 : ℕ) : ℤ) := by exact_mod_cast le_max_left _ _
  have h1δ : (1 : ℤ) ≤ ((max I.delta 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right _ _
  refine ⟨σ, I.n, width I, Bm I, Dm I, ?_, ?_, er I, ec I hn, fun q => er_inl I q,
    fun i q => er_inr I i q, fun i j => ec_val I hn i j, ?_⟩
  · intro i q j
    simp only [Bm]
    split_ifs
    · exact (I.B_bound i q _).trans hδ
    · simp
    · simp
    · simp
  · intro i q j
    simp only [Dm]
    split_ifs
    · exact (I.D_bound i q _).trans hδ
    · simp
    · simp
    · simp
  · intro row col
    obtain ⟨i, j⟩ := col
    show augment (fwA I) (er I row) (σ (ec I hn ⟨i, j⟩)) = _
    rw [hσ]
    have hw := width_le I i
    have hj := j.isLt
    by_cases h1 : j.val < I.t
    · have b1 := fp_lt I.n I.t i ⟨j, h1⟩
      simp only at b1
      have hlt : (phi I ⟨i, j⟩).val < I.n * I.t := by rw [phi_val1 I i j h1]; omega
      rw [aug_lt _ _ _ hlt]
      have he : (⟨(phi I ⟨i, j⟩).val, hlt⟩ : Fin (I.n * I.t)) = finProdFinEquiv (i, ⟨j, h1⟩) :=
        Fin.ext (by rw [phi_val1 I i j h1, finProdFinEquiv_apply_val])
      rw [he]
      rcases row with q | ⟨i0, q⟩
      · simp [fwA, rowIdx_er, colIdx, Bm, h1]
      · simp only [fwA, rowIdx_er, colIdx, Equiv.symm_apply_apply]
        by_cases hi : i = i0
        · subst hi; simp [Dm, h1]
        · simp [hi, Ne.symm hi]
    · by_cases h2 : j.val < I.t + I.s
      · have hge : ¬ (phi I ⟨i, j⟩).val < I.n * I.t := by rw [phi_val2 I i j h1 h2]; omega
        rw [aug_ge _ _ _ hge, phi_val2 I i j h1 h2]
        rcases row with q | ⟨i0, q⟩
        · rw [er_inl]
          have := q.isLt
          simp only [Bm, dif_neg h1, if_pos h2]
          rw [if_neg (by omega)]
        · rw [er_inr]
          have hq := q.isLt
          have hc : i0.val * I.s = I.s * i0.val := Nat.mul_comm _ _
          by_cases hi : i = i0
          · subst hi
            simp only [dif_pos, Dm, dif_neg h1, if_pos h2]
            by_cases hq' : j.val - I.t = q.val
            · rw [if_pos (by omega), if_pos hq']
            · rw [if_neg (by omega), if_neg hq']
          · simp only [dif_neg hi]
            rw [if_neg]
            intro hh
            have := (fp_inj I.n I.s i i0 ⟨j.val - I.t, by omega⟩ q (by simp only; omega)).1
            exact hi this
      · have hge : ¬ (phi I ⟨i, j⟩).val < I.n * I.t := by rw [phi_val3 I i j h2]; omega
        rw [aug_ge _ _ _ hge, phi_val3 I i j h2]
        rcases row with q | ⟨i0, q⟩
        · rw [er_inl]
          simp only [Bm, dif_neg h1, if_neg h2]
          by_cases hq' : j.val - I.t - I.s = q.val
          · rw [if_pos (by omega), if_pos hq']
          · rw [if_neg (by omega), if_neg hq']
        · rw [er_inr]
          rw [if_neg (by omega)]
          by_cases hi : i = i0
          · subst hi; simp [Dm, h1, h2]
          · simp [hi]
end FourBlockIP.Thm2Aux.N
open FourBlockIP.FPT FourBlockIP.Thm2 in
theorem solution (I : Instance) (hn : 1 ≤ I.n) :
    ∃ σ : Equiv.Perm (Fin (I.n * I.t + (I.r + I.n * I.s))),
      (⟨I.r + I.n * I.s, I.n * I.t + (I.r + I.n * I.s), (augment (fwA I)).submatrix id σ⟩ :
        SizedMatrix) ∈ nfold I.r I.s (max I.delta 1) :=
  FourBlockIP.Thm2Aux.N.augment_nfold I hn

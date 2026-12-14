-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.fact_4_14
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:42:45.539648+00:00
-- url     : https://prove2.me/submissions/48c92bb1-6cd5-4323-a907-0bd9a716e8ad

import Definitions.hex_8f.hex_34.Def_LabelSymmetricCollision215_Collision_Specht
import Mathlib.RepresentationTheory.Maschke

open LabelSymmetricCollision215.Collision

namespace P2M_4726f5d6

open QAlgorithms.Schur MonoidAlgebra

variable {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n)

noncomputable def rowOf (i : Fin n) : ℕ := ((cellNumbering lam).symm i).val.1
noncomputable def colOf (i : Fin n) : ℕ := ((cellNumbering lam).symm i).val.2

theorem mem_rowPerm (π : Equiv.Perm (Fin n)) :
    π ∈ rowPermutations lam ↔ ∀ i, rowOf lam (π i) = rowOf lam i := by
  simp [rowPermutations, rowOf]

theorem mem_colPerm (π : Equiv.Perm (Fin n)) :
    π ∈ columnPermutations lam ↔ ∀ i, colOf lam (π i) = colOf lam i := by
  simp [columnPermutations, colOf]

theorem rowPerm_inv {p : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam) :
    p⁻¹ ∈ rowPermutations lam := by
  rw [mem_rowPerm] at *
  intro i
  have := hp (p⁻¹ i)
  simp at this
  exact this.symm

theorem rowcol_mem (i : Fin n) : (rowOf lam i, colOf lam i) ∈ lam.val := by
  have := ((cellNumbering lam).symm i).property
  rw [YoungDiagram.mem_cells] at this
  exact this

theorem eq_of_rowcol {i j : Fin n} (hr : rowOf lam i = rowOf lam j)
    (hc : colOf lam i = colOf lam j) : i = j := by
  have : (cellNumbering lam).symm i = (cellNumbering lam).symm j := by
    apply Subtype.ext
    exact Prod.ext hr hc
  exact (cellNumbering lam).symm.injective this

noncomputable def cellIdx (r c : ℕ) (h : (r, c) ∈ lam.val) : Fin n :=
  cellNumbering lam ⟨(r, c), (YoungDiagram.mem_cells _).mpr h⟩

theorem rowOf_cellIdx (r c : ℕ) (h : (r, c) ∈ lam.val) : rowOf lam (cellIdx lam r c h) = r := by
  simp [rowOf, cellIdx]

theorem colOf_cellIdx (r c : ℕ) (h : (r, c) ∈ lam.val) : colOf lam (cellIdx lam r c h) = c := by
  simp [colOf, cellIdx]

theorem card_rowOf (r : ℕ) :
    (Finset.univ.filter (fun i => rowOf lam i = r)).card = lam.val.rowLen r := by
  rw [YoungDiagram.rowLen_eq_card]
  refine Finset.card_bij' (fun i _ => (rowOf lam i, colOf lam i))
    (fun c hc => cellIdx lam c.1 c.2 (YoungDiagram.mem_row_iff.mp hc).1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [YoungDiagram.mem_row_iff]
    exact ⟨rowcol_mem lam i, hi⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rowOf_cellIdx]
    exact (YoungDiagram.mem_row_iff.mp hc).2
  · intro i _
    exact eq_of_rowcol lam (rowOf_cellIdx _ _ _ _) (colOf_cellIdx _ _ _ _)
  · intro c _
    simp [rowOf_cellIdx, colOf_cellIdx]

theorem card_colOf (c : ℕ) :
    (Finset.univ.filter (fun i => colOf lam i = c)).card = lam.val.colLen c := by
  rw [YoungDiagram.colLen_eq_card]
  refine Finset.card_bij' (fun i _ => (rowOf lam i, colOf lam i))
    (fun x hx => cellIdx lam x.1 x.2 (YoungDiagram.mem_col_iff.mp hx).1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [YoungDiagram.mem_col_iff]
    exact ⟨rowcol_mem lam i, hi⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [colOf_cellIdx]
    exact (YoungDiagram.mem_col_iff.mp hx).2
  · intro i _
    exact eq_of_rowcol lam (rowOf_cellIdx _ _ _ _) (colOf_cellIdx _ _ _ _)
  · intro x _
    simp [rowOf_cellIdx, colOf_cellIdx]

theorem key_count (f : Fin n → ℕ)
    (hfib : ∀ c, (Finset.univ.filter (fun i => f i = c)).card = lam.val.colLen c)
    (hinj : ∀ i j, rowOf lam i = rowOf lam j → f i = f j → i = j) :
    ∀ i, f i < lam.val.rowLen (rowOf lam i) := by
  suffices h : ∀ r, ∀ i, rowOf lam i = r → f i < lam.val.rowLen r by
    intro i
    exact h _ i rfl
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro i hi
  by_contra hcon
  push Not at hcon
  have hnotmem : (r, f i) ∉ lam.val := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    omega
  have hμr : lam.val.colLen (f i) ≤ r := by
    by_contra h
    push Not at h
    exact hnotmem (YoungDiagram.mem_iff_lt_colLen.mpr h)
  have hex : ∀ r' < lam.val.colLen (f i), ∃ k, rowOf lam k = r' ∧ f k = f i := by
    intro r' hr'
    have hmem : (r', f i) ∈ lam.val := YoungDiagram.mem_iff_lt_colLen.mpr hr'
    have hclt : f i < lam.val.rowLen r' := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hmaps : ∀ k ∈ Finset.univ.filter (fun k => rowOf lam k = r'),
        f k ∈ Finset.range (lam.val.rowLen r') := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr (ih r' (by omega) k hk)
    have hinjOn : ∀ k₁ (hk₁ : k₁ ∈ Finset.univ.filter (fun k => rowOf lam k = r'))
        k₂ (hk₂ : k₂ ∈ Finset.univ.filter (fun k => rowOf lam k = r')),
        f k₁ = f k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact hinj k₁ k₂ (hk₁.trans hk₂.symm) hf
    have hcard : (Finset.range (lam.val.rowLen r')).card ≤
        (Finset.univ.filter (fun k => rowOf lam k = r')).card := by
      rw [Finset.card_range, card_rowOf]
    obtain ⟨k, hk, hfk⟩ := Finset.surj_on_of_inj_on_of_card_le (fun k _ => f k) hmaps
      (fun a₁ a₂ ha₁ ha₂ h => hinjOn a₁ ha₁ a₂ ha₂ h) hcard (f i) (Finset.mem_range.mpr hclt)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨k, hk, hfk.symm⟩
  have hsub : insert r (Finset.range (lam.val.colLen (f i))) ⊆
      (Finset.univ.filter (fun k => f k = f i)).image (rowOf lam) := by
    intro r'' hr''
    rw [Finset.mem_insert] at hr''
    rcases hr'' with rfl | hr''
    · exact Finset.mem_image.mpr ⟨i, by simp, hi⟩
    · obtain ⟨k, hk1, hk2⟩ := hex r'' (Finset.mem_range.mp hr'')
      exact Finset.mem_image.mpr ⟨k, by simp [hk2], hk1⟩
  have h1 : (insert r (Finset.range (lam.val.colLen (f i)))).card =
      lam.val.colLen (f i) + 1 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_image_le (s := Finset.univ.filter (fun k => f k = f i)) (f := rowOf lam)
  have h4 := hfib (f i)
  omega

theorem KL (g : Equiv.Perm (Fin n)) :
    (∃ p ∈ rowPermutations lam, ∃ q ∈ columnPermutations lam, g = p * q) ∨
    (∃ i j, i ≠ j ∧ rowOf lam i = rowOf lam j ∧ colOf lam (g⁻¹ i) = colOf lam (g⁻¹ j)) := by
  by_cases hinj : ∀ i j, rowOf lam i = rowOf lam j → colOf lam (g⁻¹ i) = colOf lam (g⁻¹ j) → i = j
  · left
    have hfib : ∀ c, (Finset.univ.filter (fun i => colOf lam (g⁻¹ i) = c)).card =
        lam.val.colLen c := by
      intro c
      rw [← card_colOf lam c]
      refine Finset.card_bij' (fun i _ => g⁻¹ i) (fun j _ => g j) ?_ ?_ ?_ ?_
      · intro i hi
        simpa using hi
      · intro j hj
        simpa using hj
      · intro i _
        simp
      · intro j _
        simp
    have hlt := key_count lam (fun i => colOf lam (g⁻¹ i)) hfib hinj
    have hmem : ∀ i, (rowOf lam i, colOf lam (g⁻¹ i)) ∈ lam.val :=
      fun i => YoungDiagram.mem_iff_lt_rowLen.mpr (hlt i)
    let πf : Fin n → Fin n := fun i => cellIdx lam (rowOf lam i) (colOf lam (g⁻¹ i)) (hmem i)
    have hπinj : Function.Injective πf := by
      intro i j h
      have h1 := congrArg (rowOf lam) h
      have h2 := congrArg (colOf lam) h
      simp only [πf, rowOf_cellIdx, colOf_cellIdx] at h1 h2
      exact hinj i j h1 h2
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective πf (Finite.injective_iff_bijective.mp hπinj)
    have hπR : π ∈ rowPermutations lam := by
      rw [mem_rowPerm]
      intro i
      simp [π, πf, rowOf_cellIdx]
    have hπcol : ∀ i, colOf lam (π i) = colOf lam (g⁻¹ i) := by
      intro i
      simp [π, πf, colOf_cellIdx]
    refine ⟨π⁻¹, rowPerm_inv lam hπR, π * g, ?_, by group⟩
    rw [mem_colPerm]
    intro k
    simp only [Equiv.Perm.mul_apply]
    rw [hπcol]
    simp
  · right
    push Not at hinj
    obtain ⟨i, j, h1, h2, h3⟩ := hinj
    exact ⟨i, j, h3, h1, h2⟩

theorem rowPerm_mul {p p' : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam)
    (hp' : p' ∈ rowPermutations lam) : p * p' ∈ rowPermutations lam := by
  rw [mem_rowPerm] at *
  intro i
  simp [Equiv.Perm.mul_apply, hp, hp']

theorem colPerm_mul {p p' : Equiv.Perm (Fin n)} (hp : p ∈ columnPermutations lam)
    (hp' : p' ∈ columnPermutations lam) : p * p' ∈ columnPermutations lam := by
  rw [mem_colPerm] at *
  intro i
  simp [Equiv.Perm.mul_apply, hp, hp']

theorem colPerm_inv {p : Equiv.Perm (Fin n)} (hp : p ∈ columnPermutations lam) :
    p⁻¹ ∈ columnPermutations lam := by
  rw [mem_colPerm] at *
  intro i
  have := hp (p⁻¹ i)
  simp at this
  exact this.symm

abbrev GA (n : ℕ) := MonoidAlgebra ℂ (Equiv.Perm (Fin n))

noncomputable def Ra : GA n := ∑ p ∈ rowPermutations lam, single p (1 : ℂ)
noncomputable def Cb : GA n :=
  ∑ q ∈ columnPermutations lam, single q (((Equiv.Perm.sign q : ℤˣ) : ℤ) : ℂ)
noncomputable def eY : GA n := Ra lam * Cb lam

theorem Ra_mul_single {p : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam) :
    Ra lam * single p 1 = Ra lam := by
  unfold Ra
  rw [Finset.sum_mul]
  simp only [single_mul_single, mul_one]
  refine Finset.sum_nbij' (fun a => a * p) (fun a => a * p⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact rowPerm_mul lam ha hp
  · intro a ha; exact rowPerm_mul lam ha (rowPerm_inv lam hp)
  · intro a _; simp
  · intro a _; simp
  · intro a _; rfl

theorem single_mul_Cb {q : Equiv.Perm (Fin n)} (hq : q ∈ columnPermutations lam) :
    single q 1 * Cb lam = (((Equiv.Perm.sign q : ℤˣ) : ℤ) : ℂ) • Cb lam := by
  unfold Cb
  rw [Finset.mul_sum, Finset.smul_sum]
  simp only [single_mul_single, one_mul, smul_single']
  refine Finset.sum_nbij' (fun a => q * a) (fun a => q⁻¹ * a) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact colPerm_mul lam hq ha
  · intro a ha; exact colPerm_mul lam (colPerm_inv lam hq) ha
  · intro a _; simp
  · intro a _; simp
  · intro a _
    congr 1
    simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have h1 : ((Equiv.Perm.sign q : ℤˣ) : ℤ) * ((Equiv.Perm.sign q : ℤˣ) : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have h2 : (((Equiv.Perm.sign q : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign q : ℤˣ) : ℤ) : ℂ) = 1 := by
      exact_mod_cast h1
    rw [← mul_assoc, h2, one_mul]

theorem swap_mem_rowPerm {i j : Fin n} (h : rowOf lam i = rowOf lam j) :
    Equiv.swap i j ∈ rowPermutations lam := by
  rw [mem_rowPerm]
  intro k
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

theorem swap_mem_colPerm {i j : Fin n} (h : colOf lam i = colOf lam j) :
    Equiv.swap i j ∈ columnPermutations lam := by
  rw [mem_colPerm]
  intro k
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

theorem vonNeumann_single (g : Equiv.Perm (Fin n)) :
    Ra lam * single g 1 * Cb lam ∈ Submodule.span ℂ {eY lam} := by
  rcases KL lam g with ⟨p, hp, q, hq, rfl⟩ | ⟨i, j, hij, hrow, hcol⟩
  · rw [← mul_one (1 : ℂ), ← single_mul_single, ← mul_assoc, Ra_mul_single lam hp, mul_assoc,
      single_mul_Cb lam hq, mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · have ht : Equiv.swap i j ∈ rowPermutations lam := swap_mem_rowPerm lam hrow
    have hs : Equiv.swap (g⁻¹ i) (g⁻¹ j) ∈ columnPermutations lam := swap_mem_colPerm lam hcol
    have hts : Equiv.swap i j * g = g * Equiv.swap (g⁻¹ i) (g⁻¹ j) :=
      Equiv.swap_mul_eq_mul_swap g i j
    have hne : g⁻¹ i ≠ g⁻¹ j := fun h => hij (g⁻¹.injective h)
    have hsign : (((Equiv.Perm.sign (Equiv.swap (g⁻¹ i) (g⁻¹ j)) : ℤˣ) : ℤ) : ℂ) = -1 := by
      rw [Equiv.Perm.sign_swap hne]
      simp
    have key : Ra lam * single g 1 * Cb lam = -(Ra lam * single g 1 * Cb lam) := by
      calc Ra lam * single g 1 * Cb lam
          = Ra lam * single (Equiv.swap i j) 1 * single g 1 * Cb lam := by
            rw [Ra_mul_single lam ht]
        _ = Ra lam * single g 1 * (single (Equiv.swap (g⁻¹ i) (g⁻¹ j)) 1 * Cb lam) := by
            rw [mul_assoc (Ra lam) (single (Equiv.swap i j) 1), single_mul_single, hts,
              ← mul_one (1 : ℂ), ← single_mul_single]
            simp only [mul_assoc]
        _ = -(Ra lam * single g 1 * Cb lam) := by
            rw [single_mul_Cb lam hs, hsign, mul_smul_comm]
            simp
    have h0 : Ra lam * single g 1 * Cb lam = 0 := by
      have h2 : (2 : ℂ) • (Ra lam * single g 1 * Cb lam) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [key]
        simp
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [h0]
    exact Submodule.zero_mem _

theorem vonNeumann (x : GA n) : Ra lam * x * Cb lam ∈ Submodule.span ℂ {eY lam} := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hx hy
  | single m r =>
    have : (single m r : GA n) = r • single m 1 := by
      rw [smul_single']
      simp
    rw [this, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (vonNeumann_single lam m)

theorem e_mul_e (x : GA n) : eY lam * x * eY lam ∈ Submodule.span ℂ {eY lam} := by
  have : eY lam * x * eY lam = Ra lam * (Cb lam * x * Ra lam) * Cb lam := by
    simp only [eY, mul_assoc]
  rw [this]
  exact vonNeumann lam _

theorem eq_zero_of_mul_mul (w : GA n) (h : ∀ y : GA n, w * y * w = 0) : w = 0 := by
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  set U : Submodule (GA n) (GA n) := Submodule.span (GA n) {w} with hU
  obtain ⟨U', hU'⟩ := MonoidAlgebra.Submodule.exists_isCompl U
  have h1 : (1 : GA n) ∈ U ⊔ U' := by rw [hU'.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, u', hu', hsum⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hw' : w = w * u' := by
    calc w = w * 1 := (mul_one w).symm
      _ = w * (a • w) + w * u' := by rw [← hsum, mul_add]
      _ = w * u' := by rw [smul_eq_mul, ← mul_assoc, h a, zero_add]
  have hwU : w ∈ U := Submodule.mem_span_singleton_self w
  have hwU' : w ∈ U' := by
    rw [hw']
    exact U'.smul_mem w hu'
  have hmem : w ∈ U ⊓ U' := ⟨hwU, hwU'⟩
  rw [hU'.inf_eq_bot] at hmem
  exact (Submodule.mem_bot _).mp hmem

theorem eY_mem_of_ne_zero (w : GA n) (hw : ∃ x, w = x * eY lam) (hw0 : w ≠ 0) :
    ∃ y : GA n, y * w = eY lam := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, rfl⟩ := hw
  have h1 : ∀ y : GA n, eY lam * y * (x * eY lam) = 0 := by
    intro y
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (e_mul_e lam (y * x))
    have hre : eY lam * y * (x * eY lam) = eY lam * (y * x) * eY lam := by
      simp only [mul_assoc]
    by_cases hc0 : c = 0
    · rw [hre, ← hc, hc0, zero_smul]
    · exfalso
      apply hcon (c⁻¹ • (eY lam * y))
      rw [smul_mul_assoc, hre, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have h2 : ∀ y : GA n, (x * eY lam) * y * (x * eY lam) = 0 := by
    intro y
    rw [show x * eY lam * y * (x * eY lam) = x * (eY lam * y * (x * eY lam)) by
      simp only [mul_assoc], h1, mul_zero]
  exact hw0 (eq_zero_of_mul_mul _ h2)

noncomputable def Φ (x : GA n) : EuclideanSpace ℂ (Equiv.Perm (Fin n)) :=
  WithLp.toLp 2 (fun g => x.coeff g)

theorem Φ_apply (x : GA n) (g : Equiv.Perm (Fin n)) : (Φ x) g = x.coeff g := rfl

theorem Φ_zero : Φ (0 : GA n) = 0 := by
  ext g
  simp [Φ_apply]

theorem Φ_add (x y : GA n) : Φ (x + y) = Φ x + Φ y := by
  ext g
  simp [Φ_apply, MonoidAlgebra.coeff_add]

theorem Φ_smul (c : ℂ) (x : GA n) : Φ (c • x) = c • Φ x := by
  ext g
  simp [Φ_apply, MonoidAlgebra.coeff_smul]

theorem Φ_surj (u : EuclideanSpace ℂ (Equiv.Perm (Fin n))) : ∃ x : GA n, Φ x = u := by
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => u g)), ?_⟩
  ext g
  simp [Φ_apply]

theorem eY_eq : eY lam = ∑ a ∈ rowPermutations lam, ∑ b ∈ columnPermutations lam,
    single (a * b) (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) := by
  unfold eY Ra Cb
  rw [Finset.sum_mul_sum]
  simp only [single_mul_single, one_mul]

theorem Φ_young (x : GA n) :
    Matrix.toEuclideanLin (youngRightOperator lam) (Φ x) = Φ (x * eY lam) := by
  ext g
  rw [Φ_apply, eY_eq, Finset.mul_sum]
  simp only [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply, MonoidAlgebra.coeff_mul_single_apply]
  change (Matrix.mulVec (youngRightOperator lam) fun h => x.coeff h) g = _
  simp only [Matrix.mulVec, dotProduct, youngRightOperator, Matrix.of_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : ∀ h : Equiv.Perm (Fin n), ((if g = h * a * b then
      (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) else 0) * x.coeff h) =
      if h = g * (a * b)⁻¹ then x.coeff h * (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) else 0 := by
    intro h
    have hiff : g = h * a * b ↔ h = g * (a * b)⁻¹ := by
      rw [mul_assoc, eq_mul_inv_iff_mul_eq, eq_comm]
    by_cases hc : g = h * a * b
    · rw [if_pos hc, if_pos (hiff.mp hc), mul_comm]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr h')), zero_mul]
  simp only [this]
  rw [Finset.sum_ite_eq']
  simp

theorem Φ_left (π : Equiv.Perm (Fin n)) (x : GA n) :
    Matrix.toEuclideanLin (leftRegular π) (Φ x) = Φ (single π 1 * x) := by
  ext g
  rw [Φ_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]
  change (Matrix.mulVec (leftRegular π) fun h => x.coeff h) g = _
  simp only [Matrix.mulVec, dotProduct, leftRegular, Matrix.of_apply]
  have : ∀ h : Equiv.Perm (Fin n), ((if g = π * h then (1 : ℂ) else 0) * x.coeff h) =
      if h = π⁻¹ * g then x.coeff h else 0 := by
    intro h
    have hiff : g = π * h ↔ h = π⁻¹ * g := by
      rw [eq_inv_mul_iff_mul_eq, eq_comm]
    by_cases hc : g = π * h
    · rw [if_pos hc, if_pos (hiff.mp hc), one_mul]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr h')), zero_mul]
  simp only [this]
  rw [Finset.sum_ite_eq']
  simp

theorem mem_specht_iff (u : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    u ∈ spechtSpace lam ↔ ∃ x : GA n, u = Φ (x * eY lam) := by
  constructor
  · rintro ⟨u', rfl⟩
    obtain ⟨x, rfl⟩ := Φ_surj u'
    exact ⟨x, Φ_young lam x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Φ x, Φ_young lam x⟩

theorem left_mem_specht (π : Equiv.Perm (Fin n)) {u : EuclideanSpace ℂ (Equiv.Perm (Fin n))}
    (hu : u ∈ spechtSpace lam) :
    Matrix.toEuclideanLin (leftRegular π) u ∈ spechtSpace lam := by
  obtain ⟨x, rfl⟩ := (mem_specht_iff lam u).mp hu
  rw [mem_specht_iff]
  refine ⟨single π 1 * x, ?_⟩
  rw [Φ_left, mul_assoc]

theorem spechtRep_coe (π : Equiv.Perm (Fin n)) (u : spechtSpace lam) :
    ((spechtRepresentation lam π u : spechtSpace lam) : EuclideanSpace ℂ (Equiv.Perm (Fin n))) =
      Matrix.toEuclideanLin (leftRegular π) u := by
  have hmem := left_mem_specht lam π u.2
  simp only [spechtRepresentation, LinearMap.comp_apply, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe]
  rw [show Matrix.toEuclideanLin (leftRegular π) (u : EuclideanSpace ℂ (Equiv.Perm (Fin n))) =
    ((⟨_, hmem⟩ : spechtSpace lam) : EuclideanSpace ℂ (Equiv.Perm (Fin n))) from rfl]
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem irreducible_E (w₀ : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (hw₀ : w₀ ∈ spechtSpace lam)
    (hne : w₀ ≠ 0) (u : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (hu : u ∈ spechtSpace lam) :
    u ∈ Submodule.span ℂ (Set.range (fun π => Matrix.toEuclideanLin (leftRegular π) w₀)) := by
  obtain ⟨x₀, rfl⟩ := (mem_specht_iff lam _).mp hw₀
  obtain ⟨x, rfl⟩ := (mem_specht_iff lam _).mp hu
  have hne' : x₀ * eY lam ≠ 0 := fun h => hne (by rw [h, Φ_zero])
  obtain ⟨y₀, hy₀⟩ := eY_mem_of_ne_zero lam (x₀ * eY lam) ⟨x₀, rfl⟩ hne'
  have key : ∀ z : GA n, Φ (z * (x₀ * eY lam)) ∈ Submodule.span ℂ
      (Set.range (fun π => Matrix.toEuclideanLin (leftRegular π) (Φ (x₀ * eY lam)))) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, Φ_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [add_mul, Φ_add]; exact Submodule.add_mem _ ha hb
    | single m r =>
      have : (single m r : GA n) = r • single m 1 := by rw [smul_single']; simp
      rw [this, smul_mul_assoc, Φ_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_⟩)
      simp only
      rw [Φ_left]
  have : x * eY lam = (x * y₀) * (x₀ * eY lam) := by rw [mul_assoc, hy₀]
  rw [this]
  exact key _

end P2M_4726f5d6

open P2M_4726f5d6 in
theorem solution {N : ℕ} [NeZero N] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (ZMod N)) V) (v : V) (lam : Shape N)
    (B : V →ₗ[ℂ] Specht lam)
    (hequiv : ∀ σ u, B (ρ σ u) = spechtAction lam σ (B u)) (hB : B v ≠ 0) :
    Module.finrank ℂ (Specht lam) ≤ Module.finrank ℂ (orbitSpan (fun σ => ρ σ) v) := by
  have hmap : Submodule.map B (orbitSpan (fun σ => ρ σ) v) = ⊤ := by
    rw [eq_top_iff]
    rintro u -
    unfold orbitSpan
    rw [Submodule.map_span, ← Set.range_comp]
    have hfun : (⇑B ∘ fun g => (ρ g) v) = fun σ => spechtAction lam σ (B v) := by
      funext σ
      simp [hequiv]
    rw [hfun]
    set S := Set.range (fun σ => spechtAction lam σ (B v)) with hSdef
    have hu : (u : EuclideanSpace ℂ (Equiv.Perm (Fin N))) ∈
        Submodule.map (QAlgorithms.Schur.spechtSpace lam).subtype (Submodule.span ℂ S) := by
      rw [Submodule.map_span]
      have hS : (QAlgorithms.Schur.spechtSpace lam).subtype '' S = Set.range (fun π : Equiv.Perm (Fin N) =>
          Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π)
            ((B v : Specht lam) : EuclideanSpace ℂ (Equiv.Perm (Fin N)))) := by
        ext y
        simp only [hSdef, Set.mem_image, Set.mem_range, Submodule.coe_subtype]
        constructor
        · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
          exact ⟨_, (spechtRep_coe lam _ (B v)).symm⟩
        · rintro ⟨π, rfl⟩
          refine ⟨_, ⟨labelFin.trans (π.trans labelFin.symm), rfl⟩, ?_⟩
          rw [spechtAction, spechtRep_coe]
          congr
          ext i
          simp
      rw [hS]
      have hne : ((B v : Specht lam) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) ≠ 0 := by
        intro h
        apply hB
        exact Subtype.ext h
      exact irreducible_E lam _ (B v).2 hne u u.2
    obtain ⟨u', hu', heq⟩ := hu
    have : u' = u := Subtype.ext heq
    rw [← this]
    exact hu'
  calc Module.finrank ℂ (Specht lam) = Module.finrank ℂ (⊤ : Submodule ℂ (Specht lam)) :=
        (finrank_top ℂ (Specht lam)).symm
    _ = Module.finrank ℂ (Submodule.map B (orbitSpan (fun σ => ρ σ) v)) := by rw [hmap]
    _ ≤ Module.finrank ℂ (orbitSpan (fun σ => ρ σ) v) := Submodule.finrank_map_le B _

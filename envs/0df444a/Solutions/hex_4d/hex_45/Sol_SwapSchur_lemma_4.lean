-- Prove2me | solution 1 for SwapSchur.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:52:59.127321+00:00
-- url     : https://prove2.me/submissions/856154e9-bad9-430a-acd8-a7cefa3110f9

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open scoped Matrix BigOperators Kronecker ComplexOrder

open SwapSchur QAlgorithms.Schur

namespace W76

noncomputable section

section GroupAlgebra

variable {n : ℕ}

/-- convolution in the group algebra of `S_n` (functions on the group) -/
def cv (x y : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ :=
  fun z => ∑ w, x w * y (w⁻¹ * z)

/-- the basis element `δ_g` -/
def dl (g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) → ℂ := fun z => if z = g then 1 else 0

lemma cv_assoc (x y z : Equiv.Perm (Fin n) → ℂ) : cv (cv x y) z = cv x (cv y z) := by
  funext t
  simp only [cv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (Equiv.mulLeft u)]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_left, mul_assoc]

lemma cv_dl_left (g : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    cv (dl g) x = fun z => x (g⁻¹ * z) := by
  funext z
  simp [cv, dl]

lemma cv_dl_right (g : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    cv x (dl g) = fun z => x (z * g⁻¹) := by
  funext z
  simp only [cv, dl]
  rw [Finset.sum_eq_single (z * g⁻¹)]
  · simp
  · intro b _ hb
    have : b⁻¹ * z ≠ g := by
      intro h; apply hb; rw [← h]; group
    simp [this]
  · simp

lemma cv_dl_dl (g h : Equiv.Perm (Fin n)) : cv (dl g) (dl h) = dl (g * h) := by
  rw [cv_dl_left]
  funext z
  simp only [dl]
  have : (g⁻¹ * z = h) ↔ (z = g * h) := by
    constructor
    · intro hz; rw [← hz]; group
    · intro hz; rw [hz]; group
  simp only [this]

lemma cv_smul_left (c : ℂ) (x y : Equiv.Perm (Fin n) → ℂ) : cv (c • x) y = c • cv x y := by
  funext z; simp [cv, Finset.mul_sum, mul_assoc]

lemma cv_smul_right (c : ℂ) (x y : Equiv.Perm (Fin n) → ℂ) : cv x (c • y) = c • cv x y := by
  funext z; simp only [cv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _; ring

lemma decomp (x : Equiv.Perm (Fin n) → ℂ) : x = ∑ g, x g • dl g := by
  funext z; simp [dl, Finset.sum_apply]

lemma cv_sum_left {ι : Type*} (s : Finset ι) (u : ι → Equiv.Perm (Fin n) → ℂ)
    (y : Equiv.Perm (Fin n) → ℂ) : cv (∑ i ∈ s, u i) y = ∑ i ∈ s, cv (u i) y := by
  funext z; simp only [cv, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

lemma cv_sum_right {ι : Type*} (s : Finset ι) (u : ι → Equiv.Perm (Fin n) → ℂ)
    (x : Equiv.Perm (Fin n) → ℂ) : cv x (∑ i ∈ s, u i) = ∑ i ∈ s, cv x (u i) := by
  funext z; simp only [cv, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]

/-- matrix of right multiplication by `x` on the regular module -/
def Rm (x : Equiv.Perm (Fin n) → ℂ) : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ :=
  Matrix.of fun g h => x (h⁻¹ * g)

lemma Rm_mul (x y : Equiv.Perm (Fin n) → ℂ) : Rm x * Rm y = Rm (cv y x) := by
  ext g h
  simp only [Rm, Matrix.mul_apply, Matrix.of_apply, cv]
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_left, mul_assoc]
  ring

lemma Rm_smul (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) : Rm (c • x) = c • Rm x := by
  ext g h; simp [Rm]

lemma Rm_trace (x : Equiv.Perm (Fin n) → ℂ) :
    (Rm x).trace = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * x 1 := by
  simp [Rm, Matrix.trace]

/-- the sign as a complex number -/
def sg (g : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign g : ℤˣ) : ℤ)

lemma sg_mul (g h : Equiv.Perm (Fin n)) : sg (g * h) = sg g * sg h := by
  simp [sg]

lemma sg_inv (g : Equiv.Perm (Fin n)) : sg g⁻¹ = sg g := by
  simp [sg]

end GroupAlgebra

section Young

variable {d n : ℕ} (lam : Partition d n)

def rw' (i : Fin n) : ℕ := ((cellNumbering lam).symm i).val.1
def cl (i : Fin n) : ℕ := ((cellNumbering lam).symm i).val.2

lemma mem_R (π : Equiv.Perm (Fin n)) :
    π ∈ rowPermutations lam ↔ ∀ i, rw' lam (π i) = rw' lam i := by
  simp [rowPermutations, rw']

lemma mem_C (π : Equiv.Perm (Fin n)) :
    π ∈ columnPermutations lam ↔ ∀ i, cl lam (π i) = cl lam i := by
  simp [columnPermutations, cl]

lemma R_mul {p p' : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam)
    (hp' : p' ∈ rowPermutations lam) : p * p' ∈ rowPermutations lam := by
  rw [mem_R] at *
  intro i; simp [hp, hp']

lemma R_inv {p : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam) :
    p⁻¹ ∈ rowPermutations lam := by
  rw [mem_R] at *
  intro i
  have := hp (p⁻¹ i)
  simp at this
  exact this.symm

lemma C_mul {p p' : Equiv.Perm (Fin n)} (hp : p ∈ columnPermutations lam)
    (hp' : p' ∈ columnPermutations lam) : p * p' ∈ columnPermutations lam := by
  rw [mem_C] at *
  intro i; simp [hp, hp']

lemma C_inv {p : Equiv.Perm (Fin n)} (hp : p ∈ columnPermutations lam) :
    p⁻¹ ∈ columnPermutations lam := by
  rw [mem_C] at *
  intro i
  have := hp (p⁻¹ i)
  simp at this
  exact this.symm

lemma R_inter_C {p : Equiv.Perm (Fin n)} (hR : p ∈ rowPermutations lam)
    (hC : p ∈ columnPermutations lam) : p = 1 := by
  rw [mem_R] at hR
  rw [mem_C] at hC
  ext i
  have h1 := hR i
  have h2 := hC i
  have : (cellNumbering lam).symm (p i) = (cellNumbering lam).symm i := by
    apply Subtype.ext
    exact Prod.ext h1 h2
  simpa using congrArg Fin.val ((cellNumbering lam).symm.injective this)

def aY : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ rowPermutations lam then 1 else 0
def bY : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ columnPermutations lam then sg z else 0
def eY : Equiv.Perm (Fin n) → ℂ := cv (aY lam) (bY lam)

lemma aY_cv_dl {p : Equiv.Perm (Fin n)} (hp : p ∈ rowPermutations lam) :
    cv (aY lam) (dl p) = aY lam := by
  rw [cv_dl_right]
  funext z
  simp only [aY]
  have : z * p⁻¹ ∈ rowPermutations lam ↔ z ∈ rowPermutations lam := by
    constructor
    · intro h; have := R_mul lam h hp; simpa using this
    · intro h; exact R_mul lam h (R_inv lam hp)
  simp only [this]

lemma dl_cv_bY {q : Equiv.Perm (Fin n)} (hq : q ∈ columnPermutations lam) :
    cv (dl q) (bY lam) = sg q • bY lam := by
  rw [cv_dl_left]
  funext z
  simp only [bY, Pi.smul_apply, smul_eq_mul]
  have : q⁻¹ * z ∈ columnPermutations lam ↔ z ∈ columnPermutations lam := by
    constructor
    · intro h; have := C_mul lam hq h; simpa using this
    · intro h; exact C_mul lam (C_inv lam hq) h
  by_cases hz : z ∈ columnPermutations lam
  · rw [if_pos (this.mpr hz), if_pos hz, sg_mul, sg_inv]
  · rw [if_neg (fun h => hz (this.mp h)), if_neg hz, mul_zero]


lemma card_filter_cells (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P ((cellNumbering lam).symm i).val)).card =
      (lam.val.cells.filter P).card := by
  apply Finset.card_bij (fun i _ => ((cellNumbering lam).symm i).val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨((cellNumbering lam).symm i).property, hi⟩
  · intro i _ j _ hij
    exact (cellNumbering lam).symm.injective (Subtype.ext hij)
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨cellNumbering lam ⟨c, hc.1⟩, ?_, ?_⟩
    · simp [hc.2]
    · simp

lemma card_row (r : ℕ) :
    (Finset.univ.filter (fun i : Fin n => rw' lam i = r)).card = lam.val.rowLen r := by
  rw [YoungDiagram.rowLen_eq_card]
  exact card_filter_cells lam (fun c => c.1 = r)

lemma card_col (c : ℕ) :
    (Finset.univ.filter (fun i : Fin n => cl lam i = c)).card = lam.val.colLen c := by
  rw [YoungDiagram.colLen_eq_card]
  exact card_filter_cells lam (fun x => x.2 = c)

lemma comb (h : Equiv.Perm (Fin n))
    (hinj : ∀ i j, rw' lam i = rw' lam j → cl lam (h i) = cl lam (h j) → i = j) :
    ∃ p ∈ rowPermutations lam, ∃ q ∈ columnPermutations lam, h = q * p := by
  set μ := lam.val with hμ
  have hA : ∀ r, ∀ i, rw' lam i = r → cl lam (h i) < μ.rowLen r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r IH =>
    intro i hi
    by_contra hcon
    push Not at hcon
    set c := cl lam (h i) with hc
    have hnot : (r, c) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hcol : μ.colLen c ≤ r := by
      by_contra h'
      push Not at h'
      exact hnot (YoungDiagram.mem_iff_lt_colLen.mpr h')
    set F := Finset.univ.filter (fun j : Fin n => cl lam (h j) = c) with hF
    have hFcard : F.card = μ.colLen c := by
      rw [← card_col lam c]
      apply Finset.card_bij (fun j _ => h j)
      · intro j hj
        simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j _ k _ hjk
        exact h.injective hjk
      · intro k hk
        refine ⟨h⁻¹ k, ?_, by simp⟩
        simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa using hk
    have hinjF : Set.InjOn (rw' lam) F := by
      intro j hj k hk hjk
      simp only [hF, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
      exact hinj j k hjk (by rw [hj, hk])
    have himg : insert r (Finset.range (μ.colLen c)) ⊆ F.image (rw' lam) := by
      intro r' hr'
      rw [Finset.mem_insert, Finset.mem_range] at hr'
      rcases hr' with rfl | hr'
      · exact Finset.mem_image.mpr ⟨i, by simp [hF, hc], hi⟩
      · have hc' : c < μ.rowLen r' :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr')
        set Rw := Finset.univ.filter (fun j : Fin n => rw' lam j = r') with hRw
        have hsub : Rw.image (fun j => cl lam (h j)) ⊆ Finset.range (μ.rowLen r') := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          simp only [hRw, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (IH r' (by omega) j hj)
        have hcard : (Rw.image (fun j => cl lam (h j))).card = μ.rowLen r' := by
          rw [Finset.card_image_of_injOn, hRw, card_row]
          intro j hj k hk hjk
          simp only [hRw, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
          exact hinj j k (by rw [hj, hk]) hjk
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
        have hmem : c ∈ Rw.image (fun j => cl lam (h j)) := by
          rw [heq]; exact Finset.mem_range.mpr hc'
        obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp hmem
        simp only [hRw, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_image.mpr ⟨j, by simp [hF, hjc], hj⟩
    have h1 := Finset.card_le_card himg
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range,
      Finset.card_image_of_injOn hinjF, hFcard] at h1
    omega
  have hmem : ∀ i, (rw' lam i, cl lam (h i)) ∈ μ.cells := fun i =>
    YoungDiagram.mem_iff_lt_rowLen.mpr (hA _ i rfl)
  let pf : Fin n → Fin n := fun i => cellNumbering lam ⟨(rw' lam i, cl lam (h i)), hmem i⟩
  have hpf_inj : Function.Injective pf := by
    intro i j hij
    have h1 := (cellNumbering lam).injective hij
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h1
    exact hinj i j h1.1 h1.2
  have hpf_bij : Function.Bijective pf := Finite.injective_iff_bijective.mp hpf_inj
  let p := Equiv.ofBijective pf hpf_bij
  have hp_cell : ∀ i, (cellNumbering lam).symm (p i) = ⟨(rw' lam i, cl lam (h i)), hmem i⟩ := by
    intro i; simp [p, pf]
  have hp_rw : ∀ i, rw' lam (p i) = rw' lam i := by
    intro i; simp only [rw', hp_cell]
  have hp_cl : ∀ i, cl lam (p i) = cl lam (h i) := by
    intro i
    have := hp_cell i
    simp only [cl] at this ⊢
    rw [this]
  refine ⟨p, (mem_R lam p).mpr hp_rw, h * p⁻¹, (mem_C lam _).mpr ?_, by group⟩
  intro j
  have := hp_cl (p⁻¹ j)
  rw [show p (p⁻¹ j) = j from by simp] at this
  simp only [Equiv.Perm.mul_apply]
  exact this.symm

lemma dichotomy (g : Equiv.Perm (Fin n)) :
    (∃ p ∈ rowPermutations lam, ∃ q ∈ columnPermutations lam, g = p * q) ∨
      (∃ i j, i ≠ j ∧ rw' lam i = rw' lam j ∧ cl lam (g⁻¹ i) = cl lam (g⁻¹ j)) := by
  by_cases H : ∀ i j, rw' lam i = rw' lam j → cl lam (g⁻¹ i) = cl lam (g⁻¹ j) → i = j
  · left
    obtain ⟨p, hp, q, hq, hpq⟩ := comb lam g⁻¹ H
    refine ⟨p⁻¹, R_inv lam hp, q⁻¹, C_inv lam hq, ?_⟩
    rw [← inv_inv g, hpq, mul_inv_rev]
  · right
    push Not at H
    obtain ⟨i, j, h1, h2, h3⟩ := H
    exact ⟨i, j, h3, h1, h2⟩


lemma one_mem_R : (1 : Equiv.Perm (Fin n)) ∈ rowPermutations lam := by
  rw [mem_R]; simp

lemma one_mem_C : (1 : Equiv.Perm (Fin n)) ∈ columnPermutations lam := by
  rw [mem_C]; simp

lemma swap_mem_R {i j : Fin n} (h : rw' lam i = rw' lam j) :
    Equiv.swap i j ∈ rowPermutations lam := by
  rw [mem_R]
  intro k
  rcases eq_or_ne k i with rfl | hki
  · simp [h]
  rcases eq_or_ne k j with rfl | hkj
  · simp [h]
  · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma swap_mem_C {i j : Fin n} (h : cl lam i = cl lam j) :
    Equiv.swap i j ∈ columnPermutations lam := by
  rw [mem_C]
  intro k
  rcases eq_or_ne k i with rfl | hki
  · simp [h]
  rcases eq_or_ne k j with rfl | hkj
  · simp [h]
  · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma aby (g : Equiv.Perm (Fin n)) :
    ∃ c : ℂ, cv (cv (aY lam) (dl g)) (bY lam) = c • eY lam := by
  rcases dichotomy lam g with ⟨p, hp, q, hq, rfl⟩ | ⟨i, j, hij, hrw, hcl⟩
  · refine ⟨sg q, ?_⟩
    rw [← cv_dl_dl, ← cv_assoc, aY_cv_dl lam hp, cv_assoc, dl_cv_bY lam hq, cv_smul_right]
    rfl
  · refine ⟨0, ?_⟩
    have ht : Equiv.swap i j ∈ rowPermutations lam := swap_mem_R lam hrw
    have hne : g⁻¹ i ≠ g⁻¹ j := fun h => hij (g⁻¹.injective h)
    have ht' : Equiv.swap (g⁻¹ i) (g⁻¹ j) ∈ columnPermutations lam := swap_mem_C lam hcl
    have hsg : sg (Equiv.swap (g⁻¹ i) (g⁻¹ j)) = -1 := by
      rw [sg, Equiv.Perm.sign_swap hne]; simp
    have hcomm : Equiv.swap i j * g = g * Equiv.swap (g⁻¹ i) (g⁻¹ j) :=
      Equiv.swap_mul_eq_mul_swap g i j
    set X := cv (cv (aY lam) (dl g)) (bY lam) with hX
    have hXX : X = -X := by
      calc X = cv (cv (cv (aY lam) (dl (Equiv.swap i j))) (dl g)) (bY lam) := by
            rw [aY_cv_dl lam ht]
        _ = cv (cv (aY lam) (dl (g * Equiv.swap (g⁻¹ i) (g⁻¹ j)))) (bY lam) := by
          rw [cv_assoc (aY lam), cv_dl_dl, hcomm]
        _ = cv (cv (aY lam) (dl g)) (cv (dl (Equiv.swap (g⁻¹ i) (g⁻¹ j))) (bY lam)) := by
          rw [← cv_dl_dl, ← cv_assoc, cv_assoc]
        _ = -X := by rw [dl_cv_bY lam ht', cv_smul_right, hsg, neg_one_smul]
    have hX0 : X = 0 := by
      funext z
      have := congrFun hXX z
      simp only [Pi.neg_apply] at this
      simp only [Pi.zero_apply]
      linear_combination this / 2
    rw [hX0, zero_smul]

lemma abx (x : Equiv.Perm (Fin n) → ℂ) :
    ∃ c : ℂ, cv (cv (aY lam) x) (bY lam) = c • eY lam := by
  choose c hc using aby lam
  refine ⟨∑ g, x g * c g, ?_⟩
  conv_lhs => rw [decomp x]
  rw [cv_sum_right, cv_sum_left]
  simp_rw [cv_smul_right, cv_smul_left, hc, smul_smul, ← Finset.sum_smul]

lemma eY_one : eY lam 1 = 1 := by
  simp only [eY, cv, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp [aY, bY, one_mem_R, one_mem_C, sg]
  · intro w _ hw
    simp only [aY, bY]
    by_cases hR : w ∈ rowPermutations lam
    · have hC : w⁻¹ ∉ columnPermutations lam := by
        intro hC
        exact hw (R_inter_C lam hR (by simpa using C_inv lam hC))
      simp [hR, hC]
    · simp [hR]
  · simp

lemma eY_sq : ∃ κ : ℂ, κ ≠ 0 ∧ cv (eY lam) (eY lam) = κ • eY lam := by
  obtain ⟨κ, hκ⟩ := abx lam (cv (bY lam) (aY lam))
  have hsq : cv (eY lam) (eY lam) = κ • eY lam := by
    rw [← hκ]
    show cv (cv (aY lam) (bY lam)) (cv (aY lam) (bY lam)) = _
    rw [cv_assoc (aY lam) (bY lam), ← cv_assoc (bY lam) (aY lam) (bY lam),
      ← cv_assoc (aY lam) (cv (bY lam) (aY lam)) (bY lam)]
  refine ⟨κ, ?_, hsq⟩
  intro h0
  have hnil : IsNilpotent (Rm (eY lam)) := by
    refine ⟨2, ?_⟩
    rw [sq, Rm_mul, hsq, h0, zero_smul]
    ext g h
    simp [Rm]
  have h1 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [Rm_trace, eY_one] at h1
  simp at h1

lemma eY_mid (g : Equiv.Perm (Fin n)) :
    ∃ c : ℂ, cv (eY lam) (cv (dl g) (eY lam)) = c • eY lam := by
  obtain ⟨c, hc⟩ := abx lam (cv (bY lam) (cv (dl g) (aY lam)))
  refine ⟨c, ?_⟩
  rw [← hc]
  show cv (cv (aY lam) (bY lam)) (cv (dl g) (cv (aY lam) (bY lam))) = _
  rw [← cv_assoc (dl g) (aY lam) (bY lam),
    ← cv_assoc (cv (aY lam) (bY lam)) (cv (dl g) (aY lam)) (bY lam),
    cv_assoc (aY lam) (bY lam) (cv (dl g) (aY lam))]

/-- the scalar with `e² = κ e` -/
def κY : ℂ := Classical.choose (eY_sq lam)

lemma κY_ne : κY lam ≠ 0 := (Classical.choose_spec (eY_sq lam)).1

lemma eY_sq' : cv (eY lam) (eY lam) = κY lam • eY lam := (Classical.choose_spec (eY_sq lam)).2

/-- the idempotent `f = e / κ` -/
def fY : Equiv.Perm (Fin n) → ℂ := (κY lam)⁻¹ • eY lam

lemma fY_idem : cv (fY lam) (fY lam) = fY lam := by
  simp only [fY]
  rw [cv_smul_left, cv_smul_right, eY_sq', smul_smul, smul_smul]
  congr 1
  field_simp [κY_ne lam]

lemma fY_one : fY lam 1 = (κY lam)⁻¹ := by
  simp [fY, eY_one]

lemma fY_one_ne : fY lam 1 ≠ 0 := by
  rw [fY_one]; exact inv_ne_zero (κY_ne lam)

lemma fY_mid (g : Equiv.Perm (Fin n)) :
    ∃ φ : ℂ, cv (fY lam) (cv (dl g) (fY lam)) = φ • fY lam := by
  obtain ⟨c, hc⟩ := eY_mid lam g
  refine ⟨(κY lam)⁻¹ * c, ?_⟩
  simp only [fY]
  rw [cv_smul_right, cv_smul_left, cv_smul_right, hc, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma lemI (g z : Equiv.Perm (Fin n)) :
    ∑ u, fY lam u * fY lam (g⁻¹ * (u⁻¹ * z)) = (fY lam g⁻¹ / fY lam 1) * fY lam z := by
  obtain ⟨φ, hφ⟩ := fY_mid lam g
  have h1 : ∀ z, ∑ u, fY lam u * fY lam (g⁻¹ * (u⁻¹ * z)) = φ * fY lam z := by
    intro z
    have := congrFun hφ z
    rw [cv_dl_left] at this
    simpa [cv] using this
  have h2 : ∑ u, fY lam u * fY lam (g⁻¹ * (u⁻¹ * 1)) = fY lam g⁻¹ := by
    conv_rhs => rw [← fY_idem lam]
    simp only [cv, mul_one]
    rw [← Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulRight g⁻¹))]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, mul_inv_rev, inv_inv]
    rw [mul_comm]
    congr 2
    group
  have h3 : φ * fY lam 1 = fY lam g⁻¹ := by rw [← h1 1, h2]
  rw [h1 z]
  congr 1
  rw [← h3]
  field_simp [fY_one_ne lam]

/-- the central idempotent `E = f(1) Σ_h h f h⁻¹` -/
def EY : Equiv.Perm (Fin n) → ℂ := fun x => fY lam 1 * ∑ h, fY lam (h⁻¹ * x * h)

lemma EY_conj (g x : Equiv.Perm (Fin n)) : EY lam (g * x * g⁻¹) = EY lam x := by
  simp only [EY]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp only [Equiv.coe_mulLeft]
  group

lemma EY_idem : cv (EY lam) (EY lam) = EY lam := by
  have hf1 := fY_one_ne lam
  have key : ∀ x h : Equiv.Perm (Fin n),
      ∑ y, fY lam (h⁻¹ * y * h) * ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k) =
        (fY lam 1)⁻¹ * fY lam (h⁻¹ * x * h) := by
    intro x h
    rw [← Equiv.sum_comp (MulAut.conj h).toEquiv]
    have step : ∀ w : Equiv.Perm (Fin n),
        fY lam (h⁻¹ * ((MulAut.conj h).toEquiv w) * h) *
            ∑ k, fY lam (k⁻¹ * (((MulAut.conj h).toEquiv w)⁻¹ * x) * k) =
          ∑ m, fY lam w * fY lam (m⁻¹ * (w⁻¹ * (h⁻¹ * x * h * m))) := by
      intro w
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
      apply Finset.sum_congr rfl
      intro m _
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
        Equiv.coe_mulLeft]
      congr 2
      · group
      · group
    rw [Finset.sum_congr rfl (fun w _ => step w), Finset.sum_comm]
    have step2 : ∀ m : Equiv.Perm (Fin n),
        ∑ w, fY lam w * fY lam (m⁻¹ * (w⁻¹ * (h⁻¹ * x * h * m))) =
          (fY lam 1)⁻¹ * (fY lam (h⁻¹ * x * h * m) * fY lam m⁻¹) := by
      intro m
      rw [show m⁻¹ = (m⁻¹ : Equiv.Perm (Fin n)) from rfl, lemI lam m (h⁻¹ * x * h * m)]
      field_simp
    rw [Finset.sum_congr rfl (fun m _ => step2 m), ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← fY_idem lam]
    simp only [cv]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (h⁻¹ * x * h))]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Equiv.coe_mulLeft]
    congr 2
    group
  funext x
  simp only [cv, EY]
  calc ∑ y, (fY lam 1 * ∑ h, fY lam (h⁻¹ * y * h)) *
        (fY lam 1 * ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k))
      = fY lam 1 * fY lam 1 * ∑ h, ∑ y, fY lam (h⁻¹ * y * h) *
          ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k) := by
        have hy : ∀ y : Equiv.Perm (Fin n), (fY lam 1 * ∑ h, fY lam (h⁻¹ * y * h)) *
            (fY lam 1 * ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k)) =
            fY lam 1 * fY lam 1 * ∑ h, fY lam (h⁻¹ * y * h) *
              ∑ k, fY lam (k⁻¹ * (y⁻¹ * x) * k) := by
          intro y
          rw [← Finset.sum_mul]
          ring
        rw [Finset.sum_congr rfl (fun y _ => hy y), ← Finset.mul_sum, Finset.sum_comm]
    _ = fY lam 1 * ∑ h, fY lam (h⁻¹ * x * h) := by
        simp_rw [key]
        rw [← Finset.mul_sum]
        field_simp


lemma Y_eq : youngRightOperator lam = Rm (eY lam) := by
  ext g h
  simp only [youngRightOperator, Matrix.of_apply, Rm, eY, cv, aY, bY]
  have hR : ∀ w : Equiv.Perm (Fin n), (if w ∈ rowPermutations lam then (1:ℂ) else 0) *
      (if w⁻¹ * (h⁻¹ * g) ∈ columnPermutations lam then sg (w⁻¹ * (h⁻¹ * g)) else 0) =
      if w ∈ rowPermutations lam then
        (if w⁻¹ * (h⁻¹ * g) ∈ columnPermutations lam then sg (w⁻¹ * (h⁻¹ * g)) else 0)
      else 0 := by
    intro w; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun w _ => hR w), Finset.sum_ite_mem, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hc : a⁻¹ * (h⁻¹ * g) ∈ columnPermutations lam
  · rw [if_pos hc, Finset.sum_eq_single_of_mem _ hc]
    · rw [if_pos (by group)]; rfl
    · intro b _ hb
      rw [if_neg]
      intro hg; apply hb; rw [hg]; group
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro hg; apply hc; rw [hg]; simpa [mul_assoc] using hb

lemma Rf_eq : Rm (fY lam) = (κY lam)⁻¹ • youngRightOperator lam := by
  rw [Y_eq, fY, Rm_smul]

lemma toEuclideanLin_S :
    Matrix.toEuclideanLin (spechtProjection lam) =
      ((spechtSpace lam).starProjection : _ →ₗ[ℂ] _) := by
  apply (EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ).toBasis.ext
  intro h
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext g
  simp [Matrix.toLpLin_apply, spechtProjection, QAlgorithms.ket, EuclideanSpace.inner_single_left,
    Matrix.mulVec_single]

lemma S_Rf : spechtProjection lam * Rm (fY lam) = Rm (fY lam) := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, toEuclideanLin_S]
  ext1 v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Submodule.starProjection_eq_self_iff, Rf_eq, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

lemma Rf_S : Rm (fY lam) * spechtProjection lam = spechtProjection lam := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, toEuclideanLin_S]
  ext1 v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ((spechtSpace lam).starProjection_apply_mem v)
  rw [← hu, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, Y_eq, Rm_mul]
  congr 3
  simp only [fY]
  rw [cv_smul_right, eY_sq', smul_smul, inv_mul_cancel₀ (κY_ne lam), one_smul]

lemma L_Rm_comm (π : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    leftRegular π * Rm x = Rm x * leftRegular π := by
  ext g h
  simp only [leftRegular, Rm, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (π⁻¹ * g), Finset.sum_eq_single (π * h)]
  · rw [if_pos rfl, if_pos (by group)]
    simp only [one_mul, mul_one]
    congr 1
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · simp
  · intro k _ hk
    rw [if_neg (by intro h'; apply hk; rw [h']; group), zero_mul]
  · simp

lemma char_eq (π : Equiv.Perm (Fin n)) :
    spechtCharacter lam π = ∑ g, fY lam (g⁻¹ * π⁻¹ * g) := by
  have h1 : (leftRegular π * spechtProjection lam).trace =
      (leftRegular π * Rm (fY lam)).trace := by
    calc (leftRegular π * spechtProjection lam).trace
        = (leftRegular π * (Rm (fY lam) * spechtProjection lam)).trace := by rw [Rf_S]
      _ = ((leftRegular π * Rm (fY lam)) * spechtProjection lam).trace := by
          rw [Matrix.mul_assoc]
      _ = ((Rm (fY lam) * leftRegular π) * spechtProjection lam).trace := by
          rw [L_Rm_comm]
      _ = (Rm (fY lam) * (leftRegular π * spechtProjection lam)).trace := by
          rw [Matrix.mul_assoc]
      _ = ((leftRegular π * spechtProjection lam) * Rm (fY lam)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (leftRegular π * (spechtProjection lam * Rm (fY lam))).trace := by
          rw [Matrix.mul_assoc]
      _ = (leftRegular π * Rm (fY lam)).trace := by rw [S_Rf]
  rw [spechtCharacter, h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, leftRegular, Rm, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (π⁻¹ * g)]
  · rw [if_pos (by group), one_mul]
    congr 1
  · intro k _ hk
    rw [if_neg (by intro h'; apply hk; rw [h']; group), zero_mul]
  · simp

lemma finrank_eq :
    (Module.finrank ℂ (spechtSpace lam) : ℂ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * fY lam 1 := by
  set Rl := Matrix.toEuclideanLin (Rm (fY lam)) with hRl
  have hidem : IsIdempotentElem Rl := by
    rw [IsIdempotentElem, hRl, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul, Rm_mul, fY_idem]
  have hrange : LinearMap.range Rl = spechtSpace lam := by
    rw [hRl, Rf_eq, map_smul, LinearMap.range_smul _ _ (inv_ne_zero (κY_ne lam))]
    rfl
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem Rl).mpr hidem).trace
  rw [hrange] at htr
  rw [← htr, hRl, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, Rm_trace]

end Young

section Tensor

variable {n : ℕ}

lemma T_mul (d : ℕ) (π σ : Equiv.Perm (Fin n)) :
    tensorPermutation d n π * tensorPermutation d n σ = tensorPermutation d n (π * σ) := by
  ext y x
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ σ.symm)]
  · rw [if_pos rfl, mul_one]
    rfl
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma T_herm (d : ℕ) (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ = tensorPermutation d n π⁻¹ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tensorPermutation, Matrix.of_apply]
  have key : (x = y ∘ π.symm) ↔ (y = x ∘ (π⁻¹).symm) := by
    constructor
    · rintro rfl; funext i; simp [Equiv.Perm.inv_def]
    · rintro rfl; funext i; simp [Equiv.Perm.inv_def]
  by_cases h : x = y ∘ π.symm
  · rw [if_pos h, if_pos (key.mp h), star_one]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h')), star_zero]

/-- the operator `∑_π c(π) P_π` -/
def Tm (d : ℕ) (c : Equiv.Perm (Fin n) → ℂ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ π, c π • tensorPermutation d n π

lemma Tm_cv (d : ℕ) (x y : Equiv.Perm (Fin n) → ℂ) : Tm d (cv x y) = Tm d x * Tm d y := by
  simp only [Tm]
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, T_mul, cv, Finset.sum_smul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft w)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]

lemma Tm_dl (d : ℕ) (g : Equiv.Perm (Fin n)) : Tm d (dl g) = tensorPermutation d n g := by
  simp [Tm, dl, ite_smul, Finset.sum_ite_eq']

end Tensor

section Proj

variable {d n : ℕ} (lam : Partition d n)

lemma iso_eq : isotypicProjector lam = Tm d (EY lam) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfr : ((Module.finrank ℂ (spechtSpace lam) : ℂ) / (n.factorial : ℂ)) = fY lam 1 := by
    rw [finrank_eq]
    simp only [Fintype.card_perm, Fintype.card_fin]
    field_simp
  rw [isotypicProjector, hfr, Tm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [smul_smul, char_eq, inv_inv]
  rfl

lemma iso_idem : isotypicProjector lam * isotypicProjector lam = isotypicProjector lam := by
  rw [iso_eq, ← Tm_cv, EY_idem]

lemma iso_comm (g : Equiv.Perm (Fin n)) :
    tensorPermutation d n g * isotypicProjector lam =
      isotypicProjector lam * tensorPermutation d n g := by
  rw [iso_eq, ← Tm_dl d g, ← Tm_cv, ← Tm_cv, cv_dl_left, cv_dl_right]
  refine congrArg (Tm d) (funext fun z => ?_)
  have h1 : z * g⁻¹ = g * (g⁻¹ * z) * g⁻¹ := by group
  rw [h1, EY_conj]

lemma S_herm : (spechtProjection lam)ᴴ = spechtProjection lam := by
  ext g h
  simp only [Matrix.conjTranspose_apply, spechtProjection, Matrix.of_apply]
  have e1 : star (inner ℂ (QAlgorithms.ket h)
      ((spechtSpace lam).starProjection (QAlgorithms.ket g))) =
      inner ℂ ((spechtSpace lam).starProjection (QAlgorithms.ket g)) (QAlgorithms.ket h) :=
    inner_conj_symm _ _
  rw [e1, Submodule.inner_starProjection_left_eq_right]

lemma L_herm (π : Equiv.Perm (Fin n)) : (leftRegular π)ᴴ = leftRegular π⁻¹ := by
  ext g h
  simp only [Matrix.conjTranspose_apply, leftRegular, Matrix.of_apply]
  have key : (h = π * g) ↔ (g = π⁻¹ * h) := by
    constructor
    · rintro rfl; group
    · rintro rfl; group
  by_cases hh : h = π * g
  · rw [if_pos hh, if_pos (key.mp hh), star_one]
  · rw [if_neg hh, if_neg (fun h' => hh (key.mpr h')), star_zero]

lemma char_conj (π : Equiv.Perm (Fin n)) :
    star (spechtCharacter lam π) = spechtCharacter lam π⁻¹ := by
  rw [spechtCharacter, spechtCharacter, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    S_herm, L_herm, Matrix.trace_mul_comm]

lemma iso_herm : (isotypicProjector lam)ᴴ = isotypicProjector lam := by
  rw [isotypicProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, T_herm]
  have hc : star ((Module.finrank ℂ (spechtSpace lam) : ℂ) / (n.factorial : ℂ)) =
      (Module.finrank ℂ (spechtSpace lam) : ℂ) / (n.factorial : ℂ) := by
    rw [star_div₀, star_natCast, star_natCast]
  rw [hc]
  congr 1
  conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Equiv.inv_apply, inv_inv, char_conj]

end Proj

section Center

variable {n : ℕ}

lemma cv_zero_left (y : Equiv.Perm (Fin n) → ℂ) : cv 0 y = 0 := by
  funext z; simp [cv]

lemma cv_zero_right (x : Equiv.Perm (Fin n) → ℂ) : cv x 0 = 0 := by
  funext z; simp [cv]

/-- `Σ_{i ≠ j} δ_{(i j)}` in the group algebra -/
def Jg2 : Equiv.Perm (Fin n) → ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else dl (Equiv.swap i j)

lemma Jg2_apply (z : Equiv.Perm (Fin n)) :
    (Jg2 : Equiv.Perm (Fin n) → ℂ) z =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else (if z = Equiv.swap i j then 1 else 0) := by
  unfold Jg2
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, dl]

lemma Jg2_conj (h x : Equiv.Perm (Fin n)) :
    (Jg2 : Equiv.Perm (Fin n) → ℂ) (h * x * h⁻¹) = Jg2 x := by
  rw [Jg2_apply, Jg2_apply]
  rw [← Equiv.sum_comp h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp h]
  apply Finset.sum_congr rfl
  intro j _
  have e1 : (h i = h j) ↔ (i = j) := h.injective.eq_iff
  have e2 : (h * x * h⁻¹ = Equiv.swap (h i) (h j)) ↔ (x = Equiv.swap i j) := by
    rw [Equiv.swap_apply_apply, mul_left_inj, mul_right_inj]
  by_cases h1 : i = j
  · rw [if_pos (e1.mpr h1), if_pos h1]
  · rw [if_neg (fun h' => h1 (e1.mp h')), if_neg h1]
    by_cases h2 : x = Equiv.swap i j
    · rw [if_pos (e2.mpr h2), if_pos h2]
    · rw [if_neg (fun h' => h2 (e2.mp h')), if_neg h2]

lemma cv_Jg2_dl (g : Equiv.Perm (Fin n)) : cv Jg2 (dl g) = cv (dl g) Jg2 := by
  rw [cv_dl_right, cv_dl_left]
  funext z
  have : z * g⁻¹ = g * (g⁻¹ * z) * g⁻¹ := by group
  rw [this, Jg2_conj]

lemma cv_Jg2_comm (x : Equiv.Perm (Fin n) → ℂ) : cv Jg2 x = cv x Jg2 := by
  conv_lhs => rw [decomp x]
  conv_rhs => rw [decomp x]
  rw [cv_sum_right, cv_sum_left]
  apply Finset.sum_congr rfl
  intro g _
  rw [cv_smul_right, cv_smul_left, cv_Jg2_dl]

variable {d : ℕ} (lam : Partition d n)

/-- the scalar by which the class sum of transpositions acts on the `λ` block -/
def cE : ℂ := ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else eY lam (Equiv.swap i j)

lemma cv_Jg2_fY_exists : ∃ c : ℂ, cv Jg2 (fY lam) = c • fY lam := by
  have h1 : cv Jg2 (fY lam) = cv (fY lam) (cv Jg2 (fY lam)) := by
    calc cv Jg2 (fY lam) = cv Jg2 (cv (fY lam) (fY lam)) := by rw [fY_idem]
      _ = cv (cv Jg2 (fY lam)) (fY lam) := by rw [cv_assoc]
      _ = cv (cv (fY lam) Jg2) (fY lam) := by rw [cv_Jg2_comm]
      _ = cv (fY lam) (cv Jg2 (fY lam)) := by rw [cv_assoc]
  choose φ hφ using fY_mid lam
  refine ⟨∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else φ (Equiv.swap i j), ?_⟩
  rw [h1]
  unfold Jg2
  rw [cv_sum_left, cv_sum_right, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [cv_sum_left, cv_sum_right, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · rw [if_pos h, if_pos h, cv_zero_left, cv_zero_right, zero_smul]
  · rw [if_neg h, if_neg h, hφ]

lemma cv_Jg2_fY : cv Jg2 (fY lam) = cE lam • fY lam := by
  obtain ⟨c, hc⟩ := cv_Jg2_fY_exists lam
  have h1 : cv Jg2 (fY lam) 1 = c * fY lam 1 := by rw [hc]; rfl
  have h2 : cv Jg2 (fY lam) 1 = (κY lam)⁻¹ * cE lam := by
    unfold Jg2 cE
    rw [cv_sum_left, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cv_sum_left, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · rw [if_pos h, if_pos h, cv_zero_left, mul_zero]; rfl
    · rw [if_neg h, if_neg h, cv_dl_left]
      simp only [mul_one, Equiv.swap_inv, fY, Pi.smul_apply, smul_eq_mul]
  have hc' : c = cE lam := by
    rw [h1, fY_one] at h2
    have h3 : (κY lam)⁻¹ * c = (κY lam)⁻¹ * cE lam := by rw [mul_comm]; exact h2
    exact mul_left_cancel₀ (inv_ne_zero (κY_ne lam)) h3
  rw [hc, hc']

lemma cv_Jg2_EY : cv Jg2 (EY lam) = cE lam • EY lam := by
  funext z
  have key : ∀ h : Equiv.Perm (Fin n),
      ∑ w, Jg2 w * fY lam (h⁻¹ * (w⁻¹ * z) * h) = cE lam * fY lam (h⁻¹ * z * h) := by
    intro h
    have hc := congrFun (cv_Jg2_fY lam) (h⁻¹ * z * h)
    simp only [cv, Pi.smul_apply, smul_eq_mul] at hc
    rw [← hc]
    rw [← Equiv.sum_comp (MulAut.conj h).toEquiv]
    apply Finset.sum_congr rfl
    intro u _
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
    rw [Jg2_conj]
    congr 2
    group
  simp only [cv, EY, Pi.smul_apply, smul_eq_mul]
  calc ∑ w, Jg2 w * (fY lam 1 * ∑ h, fY lam (h⁻¹ * (w⁻¹ * z) * h))
      = ∑ w, ∑ h, fY lam 1 * (Jg2 w * fY lam (h⁻¹ * (w⁻¹ * z) * h)) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
    _ = ∑ h, ∑ w, fY lam 1 * (Jg2 w * fY lam (h⁻¹ * (w⁻¹ * z) * h)) := Finset.sum_comm
    _ = ∑ h, fY lam 1 * (cE lam * fY lam (h⁻¹ * z * h)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.mul_sum, key]
    _ = cE lam * (fY lam 1 * ∑ h, fY lam (h⁻¹ * z * h)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring

end Center

section Ops

variable {n : ℕ}

/-- the sum of all transpositions over ordered pairs, `Σ_{i ≠ j} P_{(i j)}` -/
def J2op (n d : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else tensorPermutation d n (Equiv.swap i j)

lemma Tm_sum' (d : ℕ) {ι : Type*} (s : Finset ι) (u : ι → Equiv.Perm (Fin n) → ℂ) :
    Tm d (∑ i ∈ s, u i) = ∑ i ∈ s, Tm d (u i) := by
  unfold Tm
  simp only [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma Tm_smul' (d : ℕ) (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) : Tm d (c • x) = c • Tm d x := by
  unfold Tm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp [smul_smul]

lemma Tm_zero' (d : ℕ) : Tm d (0 : Equiv.Perm (Fin n) → ℂ) = 0 := by
  simp [Tm]

lemma Tm_Jg2 (d : ℕ) : Tm d (Jg2 : Equiv.Perm (Fin n) → ℂ) = J2op n d := by
  unfold Jg2 J2op
  rw [Tm_sum']
  apply Finset.sum_congr rfl
  intro i _
  rw [Tm_sum']
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · rw [if_pos h, if_pos h]; exact Tm_zero' d
  · rw [if_neg h, if_neg h]; exact Tm_dl d _

theorem J2op_iso {d : ℕ} (lam : Partition d n) :
    J2op n d * isotypicProjector lam = cE lam • isotypicProjector lam := by
  rw [iso_eq, ← Tm_Jg2, ← Tm_cv, cv_Jg2_EY, Tm_smul']

end Ops

section EYswap

variable {d n : ℕ} (lam : Partition d n)

lemma cell_inj {a b : Fin n} (h1 : rw' lam a = rw' lam b) (h2 : cl lam a = cl lam b) : a = b := by
  have : (cellNumbering lam).symm a = (cellNumbering lam).symm b :=
    Subtype.ext (Prod.ext h1 h2)
  exact (cellNumbering lam).symm.injective this

lemma eY_apply (z : Equiv.Perm (Fin n)) :
    eY lam z = ∑ w, if w ∈ rowPermutations lam ∧ w⁻¹ * z ∈ columnPermutations lam then
      sg (w⁻¹ * z) else 0 := by
  unfold eY cv aY bY
  apply Finset.sum_congr rfl
  intro w _
  by_cases h1 : w ∈ rowPermutations lam <;> by_cases h2 : w⁻¹ * z ∈ columnPermutations lam <;>
    simp [h1, h2]

lemma eY_swap_row {i j : Fin n} (h : rw' lam i = rw' lam j) :
    eY lam (Equiv.swap i j) = 1 := by
  rw [eY_apply, Finset.sum_eq_single (Equiv.swap i j)]
  · rw [if_pos ⟨swap_mem_R lam h, by rw [inv_mul_cancel]; exact one_mem_C lam⟩, inv_mul_cancel]
    simp [sg]
  · intro w _ hw
    rw [if_neg]
    rintro ⟨hR, hC⟩
    apply hw
    have hR' : w⁻¹ * Equiv.swap i j ∈ rowPermutations lam :=
      R_mul lam (R_inv lam hR) (swap_mem_R lam h)
    have := R_inter_C lam hR' hC
    rw [inv_mul_eq_one] at this
    exact this
  · simp

lemma eY_swap_col {i j : Fin n} (hij : i ≠ j) (h : cl lam i = cl lam j) :
    eY lam (Equiv.swap i j) = -1 := by
  rw [eY_apply, Finset.sum_eq_single 1]
  · rw [if_pos ⟨one_mem_R lam, by rw [inv_one, one_mul]; exact swap_mem_C lam h⟩]
    rw [inv_one, one_mul]
    simp [sg, Equiv.Perm.sign_swap hij]
  · intro w _ hw
    rw [if_neg]
    rintro ⟨hR, hC⟩
    apply hw
    have hC' : w⁻¹ ∈ columnPermutations lam := by
      have := C_mul lam hC (swap_mem_C lam h)
      simpa [mul_assoc] using this
    have := R_inter_C lam (R_inv lam hR) hC'
    exact inv_eq_one.mp this
  · simp

lemma eY_swap_other {i j : Fin n} (h1 : rw' lam i ≠ rw' lam j) (h2 : cl lam i ≠ cl lam j) :
    eY lam (Equiv.swap i j) = 0 := by
  rw [eY_apply]
  apply Finset.sum_eq_zero
  intro w _
  rw [if_neg]
  rintro ⟨hR, hC⟩
  set q := w⁻¹ * Equiv.swap i j with hq
  have hwq : w * q = Equiv.swap i j := by rw [hq]; group
  rw [mem_R] at hR
  rw [mem_C] at hC
  have hfix : ∀ x, x ≠ i → x ≠ j → q x = x := by
    intro x hxi hxj
    apply cell_inj lam
    · have e1 := hR (q x)
      have e2 : w (q x) = x := by
        have := congrArg (fun p : Equiv.Perm (Fin n) => p x) hwq
        simp only [Equiv.Perm.mul_apply] at this
        rw [this, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      rw [e2] at e1
      exact e1.symm
    · exact hC x
  have e3 : w (q j) = i := by
    have := congrArg (fun p : Equiv.Perm (Fin n) => p j) hwq
    simp only [Equiv.Perm.mul_apply] at this
    rw [this, Equiv.swap_apply_right]
  have hrow : rw' lam (q j) = rw' lam i := by
    have := hR (q j)
    rw [e3] at this
    exact this.symm
  have hcol : cl lam (q j) = cl lam j := hC j
  by_cases hqi : q j = i
  · apply h2
    rw [← hqi]
    exact hcol
  by_cases hqj : q j = j
  · apply h1
    rw [← hrow, hqj]
  have := hfix (q j) hqi hqj
  exact hqj (q.injective this)

lemma eY_swap {i j : Fin n} (hij : i ≠ j) :
    eY lam (Equiv.swap i j) =
      (if rw' lam i = rw' lam j then 1 else 0) - (if cl lam i = cl lam j then 1 else 0) := by
  by_cases h1 : rw' lam i = rw' lam j
  · have h2 : cl lam i ≠ cl lam j := fun h2 => hij (cell_inj lam h1 h2)
    rw [eY_swap_row lam h1, if_pos h1, if_neg h2]
    ring
  · by_cases h2 : cl lam i = cl lam j
    · rw [eY_swap_col lam hij h2, if_neg h1, if_pos h2]
      ring
    · rw [eY_swap_other lam h1 h2, if_neg h1, if_neg h2]
      ring

lemma cE_eq : cE lam = ∑ i : Fin n,
    (((lam.val.rowLen (rw' lam i) : ℕ) : ℂ) - ((lam.val.colLen (cl lam i) : ℕ) : ℂ)) := by
  unfold cE
  apply Finset.sum_congr rfl
  intro i _
  have e : ∀ j, (if i = j then (0 : ℂ) else eY lam (Equiv.swap i j)) =
      (if rw' lam j = rw' lam i then 1 else 0) - (if cl lam j = cl lam i then 1 else 0) := by
    intro j
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, eY_swap lam h]
      simp only [eq_comm]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, card_row, card_col]

lemma sum_cells (F : ℕ × ℕ → ℂ) :
    ∑ i : Fin n, F ((cellNumbering lam).symm i).val = ∑ c ∈ lam.val.cells, F c := by
  rw [Equiv.sum_comp (cellNumbering lam).symm (fun c => F c.val)]
  exact Finset.sum_coe_sort lam.val.cells F

end EYswap

section Shape

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam

lemma shape_colLen0 : lam.val.colLen 0 = k := by
  rw [← YoungDiagram.length_rowLens, hlam]
  simp
  omega

lemma shape_rowLen_lt (r : ℕ) (hr : r < k) : lam.val.rowLen r = if r = 0 then 2 else 1 := by
  have hlen : r < lam.val.rowLens.length := by
    rw [YoungDiagram.length_rowLens, shape_colLen0 hk lam hlam]
    exact hr
  have h1 := YoungDiagram.get_rowLens (μ := lam.val) (i := r) (h := hlen)
  rw [← h1, List.getElem_of_eq hlam]
  rcases r with _ | r
  · simp
  · simp

lemma shape_rowLen_ge (r : ℕ) (hr : k ≤ r) : lam.val.rowLen r = 0 := by
  by_contra h
  have h2 : (r, 0) ∈ lam.val := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  have h3 := YoungDiagram.mem_iff_lt_colLen.mp h2
  rw [shape_colLen0 hk lam hlam] at h3
  omega

lemma shape_colLen1 : lam.val.colLen 1 = 1 := by
  have h0 : (0, 1) ∈ lam.val := YoungDiagram.mem_iff_lt_rowLen.mpr (by
    rw [shape_rowLen_lt hk lam hlam 0 (by omega)]; simp)
  have h1 : (1, 1) ∉ lam.val := by
    rw [YoungDiagram.mem_iff_lt_rowLen]
    by_cases hk1 : 1 < k
    · rw [shape_rowLen_lt hk lam hlam 1 hk1]; simp
    · rw [shape_rowLen_ge hk lam hlam 1 (by omega)]; simp
  have a := YoungDiagram.mem_iff_lt_colLen.mp h0
  have b : ¬ 1 < lam.val.colLen 1 := fun h => h1 (YoungDiagram.mem_iff_lt_colLen.mpr h)
  omega

lemma shape_cells : lam.val.cells = insert (0, 1) ((Finset.range k).image fun r => (r, 0)) := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  rw [YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · intro h
    by_cases hr : r < k
    · rw [shape_rowLen_lt hk lam hlam r hr] at h
      by_cases hr0 : r = 0
      · subst hr0
        rw [if_pos rfl] at h
        rcases (by omega : c = 0 ∨ c = 1) with hc | hc
        · right; exact ⟨0, by omega, rfl, hc.symm⟩
        · left; exact ⟨rfl, hc⟩
      · rw [if_neg hr0] at h
        right
        exact ⟨r, hr, rfl, by omega⟩
    · rw [shape_rowLen_ge hk lam hlam r (by omega)] at h
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨r', hr', rfl, rfl⟩)
    · rw [shape_rowLen_lt hk lam hlam 0 (by omega)]; simp
    · rw [shape_rowLen_lt hk lam hlam r' hr']; split_ifs <;> omega

lemma shape_sum : ∑ c ∈ lam.val.cells,
    (((lam.val.rowLen c.1 : ℕ) : ℂ) - ((lam.val.colLen c.2 : ℕ) : ℂ)) =
      2 + (k : ℂ) - (k : ℂ) ^ 2 := by
  rw [shape_cells hk lam hlam, Finset.sum_insert, Finset.sum_image]
  · simp only
    rw [shape_rowLen_lt hk lam hlam 0 (by omega), shape_colLen1 hk lam hlam,
      shape_colLen0 hk lam hlam]
    have hsum : ∑ x ∈ Finset.range k, (((lam.val.rowLen x : ℕ) : ℂ) - ((k : ℕ) : ℂ)) =
        ∑ x ∈ Finset.range k, ((((if x = 0 then 2 else 1 : ℕ)) : ℂ) - ((k : ℕ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [shape_rowLen_lt hk lam hlam x (Finset.mem_range.mp hx)]
    rw [hsum]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  · intro a _ b _ h
    exact (Prod.mk.inj h).1
  · simp

theorem J2op_iso_shape :
    J2op (k + 1) d * isotypicProjector lam = (2 + (k : ℂ) - (k : ℂ) ^ 2) • isotypicProjector lam := by
  rw [J2op_iso, cE_eq, ← shape_sum hk lam hlam]
  congr 1
  exact sum_cells lam (fun c => (((lam.val.rowLen c.1 : ℕ) : ℂ) - ((lam.val.colLen c.2 : ℕ) : ℂ)))

end Shape


section Wedge

variable {k d : ℕ}

/-- the sign of a permutation as a complex number -/
def sgc {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

lemma sgc_mul_self {m : ℕ} (σ : Equiv.Perm (Fin m)) : sgc σ * sgc σ = 1 := by
  unfold sgc
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma star_sgc {m : ℕ} (σ : Equiv.Perm (Fin m)) : star (sgc σ) = sgc σ := by
  unfold sgc
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma sgc_mul_swap {m : ℕ} (σ : Equiv.Perm (Fin m)) {a b : Fin m} (hab : a ≠ b) :
    sgc (σ * Equiv.swap a b) = - sgc σ := by
  unfold sgc
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  simp

/-- `trace (A * |v⟩⟨v|) = Σ_x Σ_y conj(v x) A x y v y` -/
lemma trace_mul_proj {κ : Type} [Fintype κ] (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    (A * proj v).trace = ∑ x, ∑ y, star (v x) * A x y * v y := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, proj, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- expansion of the bilinear form for a vector given as a sum of point masses -/
lemma bilin_expand {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (A : Matrix κ κ ℂ) (E : ι → κ) (w : ι → ℂ) :
    (∑ x, ∑ y, star (∑ σ, if x = E σ then w σ else 0) * A x y *
        (∑ σ, if y = E σ then w σ else 0)) =
      ∑ τ, ∑ σ, star (w τ) * A (E τ) (E σ) * w σ := by
  have h1 : ∀ x : κ, (∑ y, star (∑ σ, if x = E σ then w σ else 0) * A x y *
        (∑ σ, if y = E σ then w σ else 0)) =
      star (∑ σ, if x = E σ then w σ else 0) * ∑ σ, A x (E σ) * w σ := by
    intro x
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_eq_single (E σ)]
    · simp
      ring
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [h1]
  have h2 : ∀ x : κ, star (∑ σ, if x = E σ then w σ else 0) =
      ∑ σ, if x = E σ then star (w σ) else 0 := by
    intro x
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_eq_single (E τ)]
  · rw [if_pos rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  · intro b _ hb
    simp [hb]
  · simp


/-- a permutation of `Fin k` as a configuration of `k` qudits (needs `k ≤ d`) -/
def emb (hkd : k ≤ d) (σ : Equiv.Perm (Fin k)) : Fin k → Fin d :=
  fun i => ⟨(σ i : ℕ), lt_of_lt_of_le (σ i).isLt hkd⟩

lemma emb_injective (hkd : k ≤ d) : Function.Injective (emb hkd) := by
  intro σ τ h
  ext i
  have := congrFun h i
  simp only [emb, Fin.mk.injEq] at this
  exact this

lemma wedge_eq (hkd : k ≤ d) (y : Fin k → Fin d) :
    wedgeVec k d y = ∑ σ : Equiv.Perm (Fin k),
      if y = emb hkd σ then ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹ * sgc σ else 0 := by
  unfold wedgeVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have : (∀ i, ((y i : ℕ) = (σ i : ℕ))) ↔ y = emb hkd σ := by
    constructor
    · intro h; funext i; exact Fin.ext (h i)
    · intro h i; rw [h]; rfl
  by_cases hy : y = emb hkd σ
  · rw [if_pos (this.mpr hy), if_pos hy]; rfl
  · rw [if_neg (fun h => hy (this.mp h)), if_neg hy, mul_zero]

/-- the normalization `1/√k!` -/
def cc (k : ℕ) : ℂ := ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹

lemma star_cc (k : ℕ) : star (cc k) = cc k := by
  unfold cc
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma cc_mul_cc (k : ℕ) : cc k * cc k = ((k.factorial : ℂ))⁻¹ := by
  unfold cc
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

/-- the configuration `(0, σ(0), …, σ(k-1))` of `k + 1` qudits -/
def Ecfg (hkd : k ≤ d) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) : Fin (k + 1) → Fin d :=
  Fin.cons (⟨0, by omega⟩ : Fin d) (emb hkd σ)

lemma Ecfg_zero (hkd : k ≤ d) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    Ecfg hkd hk σ 0 = ⟨0, by omega⟩ := by
  simp [Ecfg]

lemma Ecfg_succ (hkd : k ≤ d) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) (c : Fin k) :
    Ecfg hkd hk σ c.succ = emb hkd σ c := by
  simp [Ecfg]

lemma Ecfg_injective (hkd : k ≤ d) (hk : 1 ≤ k) : Function.Injective (Ecfg hkd hk) := by
  intro σ τ h
  apply emb_injective hkd
  funext c
  have := congrFun h c.succ
  rwa [Ecfg_succ, Ecfg_succ] at this

lemma v0_eq (hkd : k ≤ d) (hk : 1 ≤ k) :
    (fun x : Fin (k + 1) → Fin d =>
        if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0) =
      fun x => ∑ σ : Equiv.Perm (Fin k), if x = Ecfg hkd hk σ then cc k * sgc σ else 0 := by
  funext x
  by_cases h0 : (x 0 : ℕ) = 0
  · rw [if_pos h0, wedge_eq hkd]
    apply Finset.sum_congr rfl
    intro σ _
    have key : (fun i => x i.succ) = emb hkd σ ↔ x = Ecfg hkd hk σ := by
      constructor
      · intro h
        have hx0 : x 0 = ⟨0, by omega⟩ := Fin.ext h0
        rw [← Fin.cons_self_tail x, hx0]
        unfold Ecfg
        congr 1
      · intro h
        funext c
        rw [h, Ecfg_succ]
    by_cases h : x = Ecfg hkd hk σ
    · rw [if_pos (key.mpr h), if_pos h]; rfl
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
  · rw [if_neg h0]
    symm
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro h
    apply h0
    rw [h, Ecfg_zero]

/-- the bilinear form of `v₀` -/
lemma trace_v0 (hkd : k ≤ d) (hk : 1 ≤ k) (A : Op (k + 1) d) :
    (A * proj (fun x : Fin (k + 1) → Fin d =>
        if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0)).trace =
      ((k.factorial : ℂ))⁻¹ *
        ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          sgc τ * sgc σ * A (Ecfg hkd hk τ) (Ecfg hkd hk σ) := by
  rw [v0_eq hkd hk, trace_mul_proj, bilin_expand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_mul', star_cc, star_sgc, ← cc_mul_cc]
  ring

/-- the vector `v₀ = |0⟩ ⊗ |0 ∧ 1 ∧ ⋯ ∧ (k-1)⟩` of Lemma 7 -/
def v0f (k d : ℕ) : Vec (k + 1) d :=
  fun x => if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0

lemma trace_J2_eq (n d : ℕ) (ρ : Op n d) :
    (J2op n d * ρ).trace = ∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else (tensorPermutation d n (Equiv.swap i j) * ρ).trace := by
  unfold J2op
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma trace_one_v0 (hkd : k ≤ d) (hk : 1 ≤ k) :
    (proj (v0f k d)).trace = 1 := by
  have h := trace_v0 hkd hk (1 : Op (k + 1) d)
  rw [Matrix.one_mul] at h
  unfold v0f
  rw [h]
  have hT : ∀ τ σ : Equiv.Perm (Fin k), sgc τ * sgc σ *
      (1 : Op (k + 1) d) (Ecfg hkd hk τ) (Ecfg hkd hk σ) = if σ = τ then 1 else 0 := by
    intro τ σ
    rw [Matrix.one_apply]
    by_cases h : σ = τ
    · subst h; rw [if_pos rfl, if_pos rfl, mul_one, sgc_mul_self]
    · rw [if_neg (fun h' => h (Ecfg_injective hkd hk h').symm), if_neg h, mul_zero]
  simp_rw [hT, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma Ecfg_comp_swap_succ (hkd : k ≤ d) (hk : 1 ≤ k) (a b : Fin k) (σ : Equiv.Perm (Fin k)) :
    Ecfg hkd hk σ ∘ (Equiv.swap a.succ b.succ).symm = Ecfg hkd hk (σ * Equiv.swap a b) := by
  funext i
  refine Fin.cases ?_ (fun c => ?_) i
  · simp only [Function.comp_apply, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm,
      Ecfg_zero, Ecfg_zero]
  · simp only [Function.comp_apply, Equiv.symm_swap]
    rw [(Fin.succ_injective k).swap_apply, Ecfg_succ, Ecfg_succ]
    rfl

lemma trace_swap_succ_v0 (hkd : k ≤ d) (hk : 1 ≤ k) {a b : Fin k} (hab : a ≠ b) :
    (tensorPermutation d (k + 1) (Equiv.swap a.succ b.succ) * proj (v0f k d)).trace = -1 := by
  unfold v0f
  rw [trace_v0 hkd hk]
  have hT : ∀ τ σ : Equiv.Perm (Fin k),
      tensorPermutation d (k + 1) (Equiv.swap a.succ b.succ) (Ecfg hkd hk τ) (Ecfg hkd hk σ) =
        if τ = σ * Equiv.swap a b then 1 else 0 := by
    intro τ σ
    simp only [tensorPermutation, Matrix.of_apply, Ecfg_comp_swap_succ]
    by_cases h : τ = σ * Equiv.swap a b
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (Ecfg_injective hkd hk h')), if_neg h]
  simp_rw [hT]
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      (∑ τ, sgc τ * sgc σ * (if τ = σ * Equiv.swap a b then (1 : ℂ) else 0)) = -1 := by
    intro σ
    rw [Finset.sum_eq_single (σ * Equiv.swap a b)]
    · rw [if_pos rfl, sgc_mul_swap σ hab]
      have := sgc_mul_self σ
      linear_combination (-1 : ℂ) * this
    · intro τ _ hτ
      rw [if_neg hτ, mul_zero]
    · simp
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma Ecfg_swap_zero_iff (hkd : k ≤ d) (hk : 1 ≤ k) (b : Fin k) (τ σ : Equiv.Perm (Fin k)) :
    Ecfg hkd hk τ = Ecfg hkd hk σ ∘ (Equiv.swap 0 b.succ).symm ↔ τ = σ ∧ (σ b : ℕ) = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left, Ecfg_zero,
      Ecfg_succ] at h0
    have hσb : (σ b : ℕ) = 0 := by
      have := congrArg Fin.val h0
      simpa [emb] using this.symm
    have hb := congrFun h b.succ
    simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_right, Ecfg_zero,
      Ecfg_succ] at hb
    have hτb : (τ b : ℕ) = 0 := by
      have := congrArg Fin.val hb
      simpa [emb] using this
    refine ⟨?_, hσb⟩
    ext c
    by_cases hc : c = b
    · subst hc; rw [hτb, hσb]
    · have hcc := congrFun h c.succ
      simp only [Function.comp_apply, Equiv.symm_swap] at hcc
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero c)
        (fun h' => hc (Fin.succ_injective k h')), Ecfg_succ, Ecfg_succ] at hcc
      have := congrArg Fin.val hcc
      simpa [emb] using this
  · rintro ⟨rfl, h⟩
    funext i
    refine Fin.cases ?_ (fun c => ?_) i
    · simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left, Ecfg_zero,
        Ecfg_succ]
      apply Fin.ext
      simp [emb, h]
    · simp only [Function.comp_apply, Equiv.symm_swap]
      by_cases hc : c = b
      · subst hc
        rw [Equiv.swap_apply_right, Ecfg_zero, Ecfg_succ]
        apply Fin.ext
        simp [emb, h]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero c)
          (fun h' => hc (Fin.succ_injective k h'))]

lemma trace_swap_zero_v0 (hkd : k ≤ d) (hk : 1 ≤ k) (b : Fin k) :
    (tensorPermutation d (k + 1) (Equiv.swap 0 b.succ) * proj (v0f k d)).trace =
      ((k.factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin k), if (σ b : ℕ) = 0 then (1 : ℂ) else 0 := by
  unfold v0f
  rw [trace_v0 hkd hk]
  congr 1
  have hT : ∀ τ σ : Equiv.Perm (Fin k),
      tensorPermutation d (k + 1) (Equiv.swap 0 b.succ) (Ecfg hkd hk τ) (Ecfg hkd hk σ) =
        if τ = σ ∧ (σ b : ℕ) = 0 then 1 else 0 := by
    intro τ σ
    simp only [tensorPermutation, Matrix.of_apply]
    by_cases h : τ = σ ∧ (σ b : ℕ) = 0
    · rw [if_pos ((Ecfg_swap_zero_iff hkd hk b τ σ).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((Ecfg_swap_zero_iff hkd hk b τ σ).mp h')), if_neg h]
  simp_rw [hT]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : (σ b : ℕ) = 0
  · rw [Finset.sum_eq_single σ, if_pos ⟨rfl, hσ⟩, if_pos hσ, mul_one, sgc_mul_self]
    · intro τ _ hτ
      rw [if_neg (fun h => hτ h.1), mul_zero]
    · simp
  · rw [if_neg hσ]
    apply Finset.sum_eq_zero
    intro τ _
    rw [if_neg (fun h => hσ h.2), mul_zero]

lemma sum_fiber_zero (hk : 1 ≤ k) :
    ∑ b : Fin k, ∑ σ : Equiv.Perm (Fin k), (if (σ b : ℕ) = 0 then (1 : ℂ) else 0) =
      (k.factorial : ℂ) := by
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      (∑ b : Fin k, if (σ b : ℕ) = 0 then (1 : ℂ) else 0) = 1 := by
    intro σ
    have hiff : ∀ b : Fin k, (σ b : ℕ) = 0 ↔ b = σ.symm ⟨0, by omega⟩ := by
      intro b
      constructor
      · intro h
        rw [Equiv.eq_symm_apply]
        exact Fin.ext h
      · intro h
        rw [h, Equiv.apply_symm_apply]
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp
  simp_rw [h1]
  simp [Finset.card_univ, Fintype.card_perm]

lemma trace_J2_v0 (hkd : k ≤ d) (hk : 1 ≤ k) :
    (J2op (k + 1) d * proj (v0f k d)).trace = 2 + (k : ℂ) - (k : ℂ) ^ 2 := by
  rw [trace_J2_eq]
  set g : Fin (k + 1) → Fin (k + 1) → ℂ :=
    fun i j => (tensorPermutation d (k + 1) (Equiv.swap i j) * proj (v0f k d)).trace with hg
  set N : Fin k → ℂ := fun b =>
    ∑ σ : Equiv.Perm (Fin k), if (σ b : ℕ) = 0 then (1 : ℂ) else 0 with hN
  have e0b : ∀ b : Fin k, (if (0 : Fin (k + 1)) = b.succ then (0 : ℂ) else g 0 b.succ) =
      ((k.factorial : ℂ))⁻¹ * N b := by
    intro b
    rw [if_neg (Fin.succ_ne_zero b).symm]
    exact trace_swap_zero_v0 hkd hk b
  have ea0 : ∀ a : Fin k, (if a.succ = (0 : Fin (k + 1)) then (0 : ℂ) else g a.succ 0) =
      ((k.factorial : ℂ))⁻¹ * N a := by
    intro a
    rw [if_neg (Fin.succ_ne_zero a)]
    simp only [hg]
    rw [Equiv.swap_comm]
    exact trace_swap_zero_v0 hkd hk a
  have eab : ∀ a b : Fin k, (if a.succ = b.succ then (0 : ℂ) else g a.succ b.succ) =
      (if a = b then 1 else 0) - 1 := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (fun h' => h (Fin.succ_injective k h')), if_neg h]
      simp only [hg]
      rw [trace_swap_succ_v0 hkd hk h]
      ring
  show (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if i = j then (0 : ℂ) else g i j) = _
  simp only [Fin.sum_univ_succ]
  simp only [e0b, ea0, eab]
  have hNs : ∑ b, N b = (k.factorial : ℂ) := sum_fiber_zero hk
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hNs]
  simp only [if_true, zero_add, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  ring

end Wedge

section Glue

lemma T_one' {n d : ℕ} : tensorPermutation d n 1 = 1 := by
  ext y x
  rfl

lemma permOpG_eq_P {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    permOpG d π = tensorPermutation d n π := rfl

lemma symPair_eq {n d : ℕ} (i j : Fin n) :
    symPair d i j = (1 / 2 : ℂ) • (1 + tensorPermutation d n (Equiv.swap i j)) := rfl

lemma trace_symPair {n d : ℕ} (i j : Fin n) (ρ : Op n d) :
    (symPair d i j * ρ).trace =
      (1 / 2 : ℂ) * (ρ.trace + (tensorPermutation d n (Equiv.swap i j) * ρ).trace) := by
  rw [symPair_eq, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_add, smul_eq_mul]

lemma sum_ne_const {n : ℕ} (c : ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else c) = (n : ℂ) * ((n : ℂ) - 1) * c := by
  have h1 : ∀ i : Fin n, (∑ j : Fin n, if i = j then (0 : ℂ) else c) = ((n : ℂ) - 1) * c := by
    intro i
    have h2 : ∀ j : Fin n, (if i = j then (0 : ℂ) else c) = c - (if i = j then c else 0) := by
      intro j
      split_ifs <;> ring
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma pair_sum {n d : ℕ} (ρ : Op n d) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      (1 / 2 : ℂ) * ((n : ℂ) * ((n : ℂ) - 1) * ρ.trace + (J2op n d * ρ).trace) := by
  rw [trace_J2_eq, ← sum_ne_const ρ.trace]
  have e : ∀ i j : Fin n, (if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      (1 / 2 : ℂ) * ((if i = j then 0 else ρ.trace) +
        (if i = j then 0 else (tensorPermutation d n (Equiv.swap i j) * ρ).trace)) := by
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp only [if_neg h]
      exact trace_symPair i j ρ
  simp_rw [e, ← Finset.mul_sum, Finset.sum_add_distrib]

lemma sym_pairs {n : ℕ} (F : Fin n → Fin n → ℂ) (hF : ∀ i j, F i j = F j i) :
    2 * ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2), F p.1 p.2 =
      ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else F i j := by
  rw [Finset.sum_filter]
  rw [← Fintype.sum_prod_type' (fun i j => if i = j then (0 : ℂ) else F i j)]
  have e : ∀ p : Fin n × Fin n, (if p.1 = p.2 then (0 : ℂ) else F p.1 p.2) =
      (if p.1 < p.2 then F p.1 p.2 else 0) + (if p.2 < p.1 then F p.1 p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · rw [if_neg (ne_of_lt h), if_pos h, if_neg (not_lt.mpr (le_of_lt h)), add_zero]
    · simp [h]
    · rw [if_neg (ne_of_gt h), if_neg (not_lt.mpr (le_of_lt h)), if_pos h, zero_add]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  have e2 : (∑ p : Fin n × Fin n, if p.2 < p.1 then F p.1 p.2 else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then F p.1 p.2 else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases h : p.1 < p.2
    · simp only [h, ↓reduceIte]
      exact hF _ _
    · simp only [h, ↓reduceIte]
  rw [e2, two_mul]

lemma trace_swap_conj {n d : ℕ} (σ : Op n d)
    (hinv : ∀ π : Equiv.Perm (Fin n),
      tensorPermutation d n π * σ * (tensorPermutation d n π)ᴴ = σ)
    (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    (symPair d (π a) (π b) * σ).trace = (symPair d a b * σ).trace := by
  rw [trace_symPair, trace_symPair]
  congr 2
  rw [Equiv.swap_apply_apply, ← T_mul, ← T_mul]
  have hσ : tensorPermutation d n π⁻¹ * σ * tensorPermutation d n π = σ := by
    have := hinv π⁻¹
    rw [T_herm, inv_inv] at this
    exact this
  have h1 : tensorPermutation d n π * tensorPermutation d n (Equiv.swap a b) *
      tensorPermutation d n π⁻¹ * σ = tensorPermutation d n π *
        (tensorPermutation d n (Equiv.swap a b) * (tensorPermutation d n π⁻¹ * σ)) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hσ]

lemma trace_pair_eq {k d : ℕ} (hk : 1 ≤ k) (σ : Op (k + 1) d)
    (hinv : ∀ π : Equiv.Perm (Fin (k + 1)),
      tensorPermutation d (k + 1) π * σ * (tensorPermutation d (k + 1) π)ᴴ = σ)
    {i j : Fin (k + 1)} (hij : i ≠ j) :
    (symPair d i j * σ).trace = (symPair d (0 : Fin (k + 1)) ⟨1, by omega⟩ * σ).trace := by
  have h01 : (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hj'0 : Equiv.swap 0 i j ≠ 0 := by
    intro h
    apply hij
    have : Equiv.swap 0 i j = Equiv.swap 0 i i := by rw [h, Equiv.swap_apply_right]
    exact ((Equiv.swap 0 i).injective this).symm
  have step1 := trace_swap_conj σ hinv (Equiv.swap 0 i) i j
  rw [Equiv.swap_apply_right] at step1
  have step2 := trace_swap_conj σ hinv (Equiv.swap ⟨1, by omega⟩ (Equiv.swap 0 i j)) 0
    (Equiv.swap 0 i j)
  rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_right] at step2
  rw [← step1, ← step2]

lemma twirl_eq {n d : ℕ} (ρ : Op n d) :
    twirl ρ = ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
      tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ := by
  unfold twirl
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

lemma twirl_inv {n d : ℕ} (ρ : Op n d) (σ : Equiv.Perm (Fin n)) :
    tensorPermutation d n σ * twirl ρ * (tensorPermutation d n σ)ᴴ = twirl ρ := by
  have hs : ∑ π : Equiv.Perm (Fin n), tensorPermutation d n σ *
      (tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ) * (tensorPermutation d n σ)ᴴ =
      ∑ π : Equiv.Perm (Fin n), tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ := by
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)
      (fun π => tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ)]
    apply Finset.sum_congr rfl
    intro π _
    simp only [Equiv.coe_mulLeft]
    rw [← T_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [twirl_eq, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, hs]

lemma trace_mul_twirl {n d : ℕ} (A ρ : Op n d)
    (hA : ∀ π : Equiv.Perm (Fin n),
      (tensorPermutation d n π)ᴴ * A * tensorPermutation d n π = A) :
    (A * twirl ρ).trace = (A * ρ).trace := by
  rw [twirl_eq, Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum]
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (A * (tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ)).trace = (A * ρ).trace := by
    intro π
    rw [show A * (tensorPermutation d n π * ρ * (tensorPermutation d n π)ᴴ) =
        (A * tensorPermutation d n π * ρ) * (tensorPermutation d n π)ᴴ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
      show (tensorPermutation d n π)ᴴ * (A * tensorPermutation d n π * ρ) =
        ((tensorPermutation d n π)ᴴ * A * tensorPermutation d n π) * ρ by
          simp only [Matrix.mul_assoc], hA π]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
    nsmul_eq_mul]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

lemma conj_one_inv {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ * tensorPermutation d n π = 1 := by
  rw [T_herm, T_mul, inv_mul_cancel, T_one']

lemma J2op_comm {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    J2op n d * tensorPermutation d n π = tensorPermutation d n π * J2op n d := by
  rw [← Tm_Jg2, ← Tm_dl d π, ← Tm_cv, ← Tm_cv, cv_Jg2_dl]

lemma J2op_conj {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ * J2op n d * tensorPermutation d n π = J2op n d := by
  rw [Matrix.mul_assoc, J2op_comm, ← Matrix.mul_assoc, conj_one_inv, Matrix.one_mul]

lemma one_conj {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    (tensorPermutation d n π)ᴴ * (1 : Op n d) * tensorPermutation d n π = 1 := by
  rw [Matrix.mul_one, conj_one_inv]

/-- the value of the ordered pair sum for a state with the right `J2` expectation -/
lemma pair_sum_val {k d : ℕ} (ρ : Op (k + 1) d) (htr : ρ.trace = 1)
    (hJ : (J2op (k + 1) d * ρ).trace = 2 + (k : ℂ) - (k : ℂ) ^ 2) :
    (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) = (k : ℂ) + 1 := by
  rw [pair_sum, htr, hJ]
  push_cast
  ring

lemma pair_sum_inv {k d : ℕ} (hk : 1 ≤ k) (ρ : Op (k + 1) d)
    (hinv : ∀ π : Equiv.Perm (Fin (k + 1)),
      tensorPermutation d (k + 1) π * ρ * (tensorPermutation d (k + 1) π)ᴴ = ρ) :
    (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      ((k : ℂ) + 1) * (k : ℂ) * (symPair d (0 : Fin (k + 1)) ⟨1, by omega⟩ * ρ).trace := by
  have e : ∀ i j : Fin (k + 1), (if i = j then (0 : ℂ) else (symPair d i j * ρ).trace) =
      if i = j then (0 : ℂ) else (symPair d (0 : Fin (k + 1)) ⟨1, by omega⟩ * ρ).trace := by
    intro i j
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, trace_pair_eq hk ρ hinv h]
  simp_rw [e]
  rw [sum_ne_const]
  push_cast
  ring

lemma solve_one_over_k {k : ℕ} (hk : 1 ≤ k) (t : ℂ)
    (h : (k : ℂ) + 1 = ((k : ℂ) + 1) * (k : ℂ) * t) : t.re = 1 / (k : ℝ) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℂ) + 1 ≠ 0 := by
    have : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
    exact_mod_cast this
  have ht : t = 1 / (k : ℂ) := by
    field_simp
    have := h
    have h2 : ((k : ℂ) + 1) * ((k : ℂ) * t) = ((k : ℂ) + 1) * 1 := by
      rw [mul_one, ← mul_assoc]; exact this.symm
    have := mul_left_cancel₀ hk1 h2
    linear_combination this
  rw [ht]
  have : (1 / (k : ℂ)) = ((1 / (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

end Glue

section ConjAlg

variable {n : ℕ}

/-- conjugation `x ↦ g x g⁻¹` in the group algebra -/
def cj (g : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ :=
  fun z => x (g⁻¹ * z * g)

lemma cj_cv (g : Equiv.Perm (Fin n)) (x y : Equiv.Perm (Fin n) → ℂ) :
    cj g (cv x y) = cv (cj g x) (cj g y) := by
  funext z
  simp only [cj, cv]
  rw [← Equiv.sum_comp (MulAut.conj g⁻¹).toEquiv]
  apply Finset.sum_congr rfl
  intro u _
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv]
  congr 2
  group

lemma cj_smul (g : Equiv.Perm (Fin n)) (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) :
    cj g (c • x) = c • cj g x := by
  funext z; simp [cj]

lemma cv_dl_EY {d : ℕ} (lam : Partition d n) (g : Equiv.Perm (Fin n)) :
    cv (dl g) (EY lam) = cv (EY lam) (dl g) := by
  rw [cv_dl_right, cv_dl_left]
  funext z
  have h1 : z * g⁻¹ = g * (g⁻¹ * z) * g⁻¹ := by group
  rw [h1, EY_conj]

lemma EY_comm {d : ℕ} (lam : Partition d n) (x : Equiv.Perm (Fin n) → ℂ) :
    cv (EY lam) x = cv x (EY lam) := by
  conv_lhs => rw [decomp x]
  conv_rhs => rw [decomp x]
  rw [cv_sum_right, cv_sum_left]
  apply Finset.sum_congr rfl
  intro g _
  rw [cv_smul_right, cv_smul_left, cv_dl_EY]

lemma cj_EY {d : ℕ} (lam : Partition d n) (g : Equiv.Perm (Fin n)) :
    cj g (EY lam) = EY lam := by
  funext z
  simp only [cj]
  have : g⁻¹ * z * g = g⁻¹ * z * g⁻¹⁻¹ := by rw [inv_inv]
  rw [this, EY_conj]

lemma fY_ne_zero {d : ℕ} (lam : Partition d n) : fY lam ≠ 0 := by
  intro h
  have := fY_one_ne lam
  rw [h] at this
  exact this rfl

/-- the central idempotent fixes the primitive idempotent -/
lemma EY_fY {d : ℕ} (lam : Partition d n) : cv (EY lam) (fY lam) = fY lam := by
  set X := cv (EY lam) (fY lam) with hX
  have hXl : cv (fY lam) X = X := by
    rw [hX, ← cv_assoc, ← EY_comm, cv_assoc, fY_idem]
  have hXr : cv X (fY lam) = X := by
    rw [hX, cv_assoc, fY_idem]
  choose φ hφ using fY_mid lam
  have hXt : X = (∑ g, X g * φ g) • fY lam := by
    calc X = cv (fY lam) (cv X (fY lam)) := by rw [hXr, hXl]
      _ = cv (fY lam) (cv (∑ g, X g • dl g) (fY lam)) := by rw [← decomp X]
      _ = (∑ g, X g * φ g) • fY lam := by
        rw [cv_sum_left, cv_sum_right, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro g _
        rw [cv_smul_left, cv_smul_right, hφ, smul_smul]
  set t := ∑ g, X g * φ g with ht
  have hXX : cv X X = X := by
    rw [hX, cv_assoc, ← cv_assoc (fY lam), ← EY_comm, cv_assoc, fY_idem, ← cv_assoc, EY_idem]
  have ht2 : t * t = t := by
    rw [hXt, cv_smul_left, cv_smul_right, fY_idem, smul_smul] at hXX
    have h1 := congrFun hXX 1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 := fY_one_ne lam
    exact mul_right_cancel₀ h2 h1
  rcases (by
      have : t * (t - 1) = 0 := by rw [mul_sub, ht2, mul_one, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h) : t = 0 ∨ t = 1) with h0 | h1
  · exfalso
    have hX0 : X = 0 := by rw [hXt, h0, zero_smul]
    have hE0 : cv (EY lam) (EY lam) = 0 := by
      have hEsum : EY lam = fY lam 1 • ∑ h : Equiv.Perm (Fin n), cj h (fY lam) := by
        funext z
        simp only [EY, cj, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hE2 : cv (EY lam) (EY lam) =
          cv (EY lam) (fY lam 1 • ∑ h : Equiv.Perm (Fin n), cj h (fY lam)) := by
        rw [← hEsum]
      rw [hE2, cv_smul_right, cv_sum_right]
      have : ∀ h : Equiv.Perm (Fin n), cv (EY lam) (cj h (fY lam)) = 0 := by
        intro h
        rw [← cj_EY lam h, ← cj_cv, ← hX, hX0]
        funext z; rfl
      simp_rw [this]
      simp
    rw [EY_idem] at hE0
    have h1 := congrFun hE0 1
    simp only [EY, Pi.zero_apply] at h1
    have h2 : ∑ h : Equiv.Perm (Fin n), fY lam (h⁻¹ * 1 * h) = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * fY lam 1 := by
      simp
    rw [h2] at h1
    have h3 := fY_one_ne lam
    have h4 : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact h3 (by
      have := mul_eq_zero.mp h1
      rcases this with h | h
      · exact h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' h4
        · exact h')
  · rw [hXt, h1, one_smul]

end ConjAlg

section WV

variable {n : ℕ}

lemma cv_add_left (x y z : Equiv.Perm (Fin n) → ℂ) : cv (x + y) z = cv x z + cv y z := by
  funext t; simp [cv, add_mul, Finset.sum_add_distrib]

lemma cv_add_right (x y z : Equiv.Perm (Fin n) → ℂ) : cv x (y + z) = cv x y + cv x z := by
  funext t; simp [cv, mul_add, Finset.sum_add_distrib]

lemma cv_sub_left (x y z : Equiv.Perm (Fin n) → ℂ) : cv (x - y) z = cv x z - cv y z := by
  funext t; simp [cv, sub_mul, Finset.sum_sub_distrib]

lemma cv_sub_right (x y z : Equiv.Perm (Fin n) → ℂ) : cv x (y - z) = cv x y - cv x z := by
  funext t; simp [cv, mul_sub, Finset.sum_sub_distrib]

lemma idem_zero (x : Equiv.Perm (Fin n) → ℂ) (hx : cv x x = x) (h1 : x 1 = 0) : x = 0 := by
  set Rl := Matrix.toEuclideanLin (Rm x) with hRl
  have hidem : IsIdempotentElem Rl := by
    rw [IsIdempotentElem, hRl, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul, Rm_mul, hx]
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem Rl).mpr hidem).trace
  have htr0 : LinearMap.trace ℂ _ Rl = 0 := by
    rw [hRl, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, Rm_trace, h1,
      mul_zero]
  have hfr : (Module.finrank ℂ (LinearMap.range Rl) : ℂ) = 0 := by
    first
      | (rw [← htr]; exact htr0)
      | (rw [htr] at htr0; exact htr0)
  have hfr' : Module.finrank ℂ (LinearMap.range Rl) = 0 := by exact_mod_cast hfr
  have hbot : LinearMap.range Rl = ⊥ := Submodule.finrank_eq_zero.mp hfr'
  have hRl0 : Rl = 0 := LinearMap.range_eq_bot.mp hbot
  have hR : Rm x = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [← hRl, hRl0, map_zero]
  funext z
  have := congrFun (congrFun hR z) 1
  simpa [Rm] using this

end WV

section Layout

variable (μ : YoungDiagram)

lemma colOffset_zero : colOffset μ 0 = 0 := by simp [colOffset]

lemma colOffset_succ (c : ℕ) : colOffset μ (c + 1) = colOffset μ c + μ.colLen c := by
  simp [colOffset, Finset.sum_range_succ]

lemma colOffset_mono {a b : ℕ} (h : a ≤ b) : colOffset μ a ≤ colOffset μ b := by
  unfold colOffset
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma colLen_pos {c : ℕ} (h : c < μ.rowLen 0) : 0 < μ.colLen c := by
  have : (0, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr h
  exact YoungDiagram.mem_iff_lt_colLen.mp this

lemma colOffset_rowLen : colOffset μ (μ.rowLen 0) = μ.card := by
  unfold colOffset YoungDiagram.card
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.2) (t := Finset.range (μ.rowLen 0))]
  · apply Finset.sum_congr rfl
    intro c _
    rw [YoungDiagram.colLen_eq_card]
    rfl
  · intro x hx
    have hx' : x ∈ μ := hx
    have h0 : (0, x.2) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl hx'
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp h0)

lemma colOf_spec {p : ℕ} (hp : p < μ.card) :
    colOffset μ (colOf μ p) ≤ p ∧ p < colOffset μ (colOf μ p + 1) ∧ colOf μ p < μ.rowLen 0 := by
  have hex : ∃ c, p < colOffset μ (c + 1) := by
    refine ⟨μ.rowLen 0, ?_⟩
    have := colOffset_mono μ (Nat.le_add_right (μ.rowLen 0) 1)
    rw [colOffset_rowLen] at this
    omega
  classical
  set m := Nat.find hex with hm
  have hspec : p < colOffset μ (m + 1) := Nat.find_spec hex
  have hmin : ∀ c, c < m → colOffset μ (c + 1) ≤ p := by
    intro c hc
    have := Nat.find_min hex hc
    omega
  have hL : 0 < μ.rowLen 0 := by
    by_contra h
    push Not at h
    have h0 : μ.rowLen 0 = 0 := by omega
    have := colOffset_rowLen μ
    rw [h0, colOffset_zero] at this
    omega
  have hmL : m < μ.rowLen 0 := by
    have h1 : p < colOffset μ ((μ.rowLen 0 - 1) + 1) := by
      rw [Nat.sub_add_cancel hL, colOffset_rowLen]; exact hp
    have := Nat.find_min' hex h1
    omega
  have hiff : ∀ c, c < μ.rowLen 0 → (colOffset μ (c + 1) ≤ p ↔ c < m) := by
    intro c _
    constructor
    · intro h
      by_contra h'
      push Not at h'
      have := colOffset_mono μ (show m + 1 ≤ c + 1 by omega)
      omega
    · intro h; exact hmin c h
  have hcol : colOf μ p = m := by
    unfold colOf
    rw [Finset.filter_congr (fun c hc => hiff c (Finset.mem_range.mp hc))]
    have : (Finset.range (μ.rowLen 0)).filter (fun c => c < m) = Finset.range m := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [hcol]
  refine ⟨?_, hspec, hmL⟩
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, colOffset_zero]; exact Nat.zero_le _
  · have := hmin (m - 1) (by omega)
    rwa [Nat.sub_add_cancel hpos] at this

lemma rowOf_lt {p : ℕ} (hp : p < μ.card) : rowOf μ p < μ.colLen (colOf μ p) := by
  obtain ⟨h1, h2, _⟩ := colOf_spec μ hp
  rw [colOffset_succ] at h2
  unfold rowOf
  omega

lemma lay_mem {p : ℕ} (hp : p < μ.card) : (rowOf μ p, colOf μ p) ∈ μ :=
  YoungDiagram.mem_iff_lt_colLen.mpr (rowOf_lt μ hp)

lemma lay_inj {p q : ℕ} (hp : p < μ.card) (hq : q < μ.card)
    (h1 : rowOf μ p = rowOf μ q) (h2 : colOf μ p = colOf μ q) : p = q := by
  obtain ⟨hp1, _, _⟩ := colOf_spec μ hp
  obtain ⟨hq1, _, _⟩ := colOf_spec μ hq
  unfold rowOf at h1
  rw [h2] at hp1 h1
  omega

end Layout

lemma pinv_l {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) : f (f⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

lemma pinv_r {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) : f⁻¹ (f x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

section Tab4

variable {d n : ℕ} (lam : Partition d n)

lemma card_eq' : lam.val.card = n := lam.property.1

/-- the column layout as a map into the cells -/
def layF (p : Fin n) : lam.val.cells :=
  ⟨(rowOf lam.val p.val, colOf lam.val p.val),
    lay_mem lam.val (by rw [card_eq' lam]; exact p.isLt)⟩

lemma layF_inj : Function.Injective (layF lam) := by
  intro p q h
  have h' := congrArg Subtype.val h
  simp only [layF, Prod.mk.injEq] at h'
  exact Fin.ext (lay_inj lam.val (by rw [card_eq' lam]; exact p.isLt)
    (by rw [card_eq' lam]; exact q.isLt) h'.1 h'.2)

lemma layF_bij : Function.Bijective (layF lam) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨layF_inj lam, ?_⟩
  rw [Fintype.card_fin, Fintype.card_coe]
  exact (card_eq' lam).symm

/-- the column layout as an equivalence -/
def layE : Fin n ≃ lam.val.cells := Equiv.ofBijective (layF lam) (layF_bij lam)

/-- the permutation carrying the numbering of `cellNumbering` to the column layout -/
def g4 : Equiv.Perm (Fin n) := (cellNumbering lam).symm.trans (layE lam).symm

lemma g4_cell (i : Fin n) :
    ((cellNumbering lam).symm i).val = (rowOf lam.val (g4 lam i).val, colOf lam.val (g4 lam i).val) := by
  have : layE lam (g4 lam i) = (cellNumbering lam).symm i := by
    simp [g4]
  rw [← this]
  rfl

lemma rw_g4 (i : Fin n) : rw' lam i = rowOf lam.val (g4 lam i).val := by
  unfold rw'; rw [g4_cell]

lemma cl_g4 (i : Fin n) : cl lam i = colOf lam.val (g4 lam i).val := by
  unfold cl; rw [g4_cell]

/-- the row symmetrizer of the column layout -/
def a4 : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ rowStab n lam.val then 1 else 0

/-- the signed column antisymmetrizer of the column layout -/
def b4 : Equiv.Perm (Fin n) → ℂ := fun z => if z ∈ colStab n lam.val then sg z else 0

lemma conj_mem_R (z : Equiv.Perm (Fin n)) :
    (g4 lam)⁻¹ * z * g4 lam ∈ rowPermutations lam ↔ z ∈ rowStab n lam.val := by
  rw [mem_R]
  simp only [rowStab, Finset.mem_filter, Finset.mem_univ, true_and, rw_g4, Equiv.Perm.mul_apply,
    pinv_l]
  constructor
  · intro h p
    have := h ((g4 lam).symm p)
    simpa using this
  · intro h i
    exact h _

lemma conj_mem_C (z : Equiv.Perm (Fin n)) :
    (g4 lam)⁻¹ * z * g4 lam ∈ columnPermutations lam ↔ z ∈ colStab n lam.val := by
  rw [mem_C]
  simp only [colStab, Finset.mem_filter, Finset.mem_univ, true_and, cl_g4, Equiv.Perm.mul_apply,
    pinv_l]
  constructor
  · intro h p
    have := h ((g4 lam).symm p)
    simpa using this
  · intro h i
    exact h _

lemma cj_aY4 : cj (g4 lam) (aY lam) = a4 lam := by
  funext z
  simp only [cj, aY, a4]
  by_cases h : z ∈ rowStab n lam.val
  · rw [if_pos ((conj_mem_R lam z).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((conj_mem_R lam z).mp h')), if_neg h]

lemma cj_bY4 : cj (g4 lam) (bY lam) = b4 lam := by
  funext z
  simp only [cj, bY, b4]
  have hsg : sg ((g4 lam)⁻¹ * z * g4 lam) = sg z := by
    have h2 : sg (g4 lam) * sg (g4 lam) = 1 := sgc_mul_self _
    rw [sg_mul, sg_mul, sg_inv]
    linear_combination (sg z) * h2
  by_cases h : z ∈ colStab n lam.val
  · rw [if_pos ((conj_mem_C lam z).mpr h), if_pos h, hsg]
  · rw [if_neg (fun h' => h ((conj_mem_C lam z).mp h')), if_neg h]

/-- the Young symmetrizer of the column layout -/
def e4 : Equiv.Perm (Fin n) → ℂ := cj (g4 lam) (eY lam)

lemma e4_eq : e4 lam = cv (a4 lam) (b4 lam) := by
  unfold e4 eY
  rw [cj_cv, cj_aY4, cj_bY4]

lemma e4_sq : cv (e4 lam) (e4 lam) = κY lam • e4 lam := by
  unfold e4
  rw [← cj_cv, eY_sq', cj_smul]

lemma EY_e4 : cv (EY lam) (e4 lam) = e4 lam := by
  unfold e4
  conv_lhs => rw [← cj_EY lam (g4 lam)]
  rw [← cj_cv]
  congr 1
  have h := EY_fY lam
  have : eY lam = κY lam • fY lam := by
    simp only [fY, smul_smul, mul_inv_cancel₀ (κY_ne lam), one_smul]
  rw [this, cv_smul_right, h]

lemma cj_cj (g h : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) → ℂ) :
    cj g (cj h x) = cj (g * h) x := by
  funext z
  simp only [cj, mul_inv_rev]
  congr 1
  try group

lemma cj_one (x : Equiv.Perm (Fin n) → ℂ) : cj 1 x = x := by
  funext z; simp [cj]

lemma abx4 (x : Equiv.Perm (Fin n) → ℂ) :
    ∃ c : ℂ, cv (cv (a4 lam) x) (b4 lam) = c • e4 lam := by
  obtain ⟨c, hc⟩ := abx lam (cj (g4 lam)⁻¹ x)
  refine ⟨c, ?_⟩
  have := congrArg (cj (g4 lam)) hc
  rw [cj_cv, cj_cv, cj_aY4, cj_bY4, cj_cj, mul_inv_cancel, cj_one, cj_smul] at this
  exact this

/-- the anti-involution `x ↦ (g ↦ x g⁻¹)` -/
def rv (x : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ := fun z => x z⁻¹

lemma rv_rv (x : Equiv.Perm (Fin n) → ℂ) : rv (rv x) = x := by
  funext z; simp [rv]

lemma rv_cv (x y : Equiv.Perm (Fin n) → ℂ) : rv (cv x y) = cv (rv y) (rv x) := by
  funext z
  simp only [rv, cv]
  rw [← Equiv.sum_comp (Equiv.mulLeft z⁻¹)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_inv_cancel_right]
  ring

lemma rv_smul (c : ℂ) (x : Equiv.Perm (Fin n) → ℂ) : rv (c • x) = c • rv x := by
  funext z; simp [rv]

lemma rv_a4 : rv (a4 lam) = a4 lam := by
  funext z
  simp only [rv, a4, rowStab, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (∀ p, rowOf lam.val (z⁻¹ p).val = rowOf lam.val p.val) ↔
      (∀ p, rowOf lam.val (z p).val = rowOf lam.val p.val) := by
    constructor
    · intro h p
      have := h (z p)
      simp only [pinv_r] at this
      exact this.symm
    · intro h p
      have := h (z⁻¹ p)
      simp only [pinv_l] at this
      exact this.symm
  simp only [this]

lemma rv_b4 : rv (b4 lam) = b4 lam := by
  funext z
  simp only [rv, b4, colStab, Finset.mem_filter, Finset.mem_univ, true_and, sg_inv]
  have : (∀ p, colOf lam.val (z⁻¹ p).val = colOf lam.val p.val) ↔
      (∀ p, colOf lam.val (z p).val = colOf lam.val p.val) := by
    constructor
    · intro h p
      have := h (z p)
      simp only [pinv_r] at this
      exact this.symm
    · intro h p
      have := h (z⁻¹ p)
      simp only [pinv_l] at this
      exact this.symm
  simp only [this]

lemma rv_EY : rv (EY lam) = EY lam := by
  funext z
  simp only [rv]
  have hc : IsConj z z⁻¹ := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_inv]
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  rw [← hc, EY_conj]

/-- `y = b a`, the Young symmetrizer in the other order -/
def y4 : Equiv.Perm (Fin n) → ℂ := cv (b4 lam) (a4 lam)

lemma y4_rv : y4 lam = rv (e4 lam) := by
  rw [e4_eq, rv_cv, rv_a4, rv_b4]
  rfl

lemma y4_sq : cv (y4 lam) (y4 lam) = κY lam • y4 lam := by
  rw [y4_rv, ← rv_cv, e4_sq, rv_smul]

lemma y4_mid (x : Equiv.Perm (Fin n) → ℂ) :
    ∃ c : ℂ, cv (cv (y4 lam) x) (y4 lam) = c • y4 lam := by
  obtain ⟨c, hc⟩ := abx4 lam x
  refine ⟨c * κY lam, ?_⟩
  have : cv (cv (y4 lam) x) (y4 lam) =
      cv (b4 lam) (cv (cv (cv (a4 lam) x) (b4 lam)) (a4 lam)) := by
    unfold y4
    simp only [cv_assoc]
  rw [this, hc, e4_eq, cv_smul_left, cv_smul_right]
  rw [show cv (b4 lam) (cv (cv (a4 lam) (b4 lam)) (a4 lam)) = cv (y4 lam) (y4 lam) by
    unfold y4; simp only [cv_assoc]]
  rw [y4_sq, smul_smul]

lemma EY_y4 : cv (EY lam) (y4 lam) = y4 lam := by
  have h1 : rv (cv (EY lam) (y4 lam)) = rv (y4 lam) := by
    rw [rv_cv, rv_EY, y4_rv, rv_rv, ← EY_comm, EY_e4]
  have := congrArg rv h1
  rwa [rv_rv, rv_rv] at this

end Tab4

section Vec4

lemma P_mulVec' {d : ℕ} (n : ℕ) (π : Equiv.Perm (Fin n)) (v : (Fin n → Fin d) → ℂ)
    (y : Fin n → Fin d) : (tensorPermutation d n π *ᵥ v) y = v (y ∘ π) := by
  simp only [Matrix.mulVec, dotProduct, tensorPermutation, Matrix.of_apply]
  rw [Finset.sum_eq_single (y ∘ π)]
  · rw [if_pos]
    · ring
    · funext i; simp
  · intro x _ hx
    rw [if_neg]
    · ring
    · intro h
      apply hx
      rw [h]
      funext i; simp
  · simp

lemma Tm_mulVec {n : ℕ} (d : ℕ) (c : Equiv.Perm (Fin n) → ℂ) (v : (Fin n → Fin d) → ℂ)
    (x : Fin n → Fin d) : (Tm d c *ᵥ v) x = ∑ π, c π * v (x ∘ π) := by
  unfold Tm
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  rw [Matrix.smul_mulVec, Pi.smul_apply, P_mulVec', smul_eq_mul]

variable {d n : ℕ} (lam : Partition d n)

lemma rowOf_lt_d (p : Fin n) : rowOf lam.val p.val < d := by
  have h1 := rowOf_lt lam.val (by rw [card_eq' lam]; exact p.isLt)
  have h2 : lam.val.colLen (colOf lam.val p.val) ≤ lam.val.colLen 0 :=
    lam.val.colLen_anti _ _ (Nat.zero_le _)
  have h3 := lam.property.2
  omega

/-- the row filling `w(p) = row(p)` of the column layout -/
def w4 : Fin n → Fin d := fun p => ⟨rowOf lam.val p.val, rowOf_lt_d lam p⟩

/-- the basis vector `|w⟩` -/
def ew : (Fin n → Fin d) → ℂ := fun x => if x = w4 lam then 1 else 0

lemma rowStab_inv {π : Equiv.Perm (Fin n)} (h : π ∈ rowStab n lam.val) :
    π⁻¹ ∈ rowStab n lam.val := by
  simp only [rowStab, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  intro p
  have := h (π⁻¹ p)
  rw [pinv_l] at this
  exact this.symm

lemma colStab_inv {π : Equiv.Perm (Fin n)} (h : π ∈ colStab n lam.val) :
    π⁻¹ ∈ colStab n lam.val := by
  simp only [colStab, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  intro p
  have := h (π⁻¹ p)
  rw [pinv_l] at this
  exact this.symm

lemma w4_comp {π : Equiv.Perm (Fin n)} (h : π ∈ rowStab n lam.val) : w4 lam ∘ π = w4 lam := by
  funext p
  simp only [rowStab, Finset.mem_filter, Finset.mem_univ, true_and] at h
  apply Fin.ext
  simp only [Function.comp_apply, w4]
  exact h p

lemma Tm_a4_ew : Tm d (a4 lam) *ᵥ ew lam = ((rowStab n lam.val).card : ℂ) • ew lam := by
  funext x
  rw [Tm_mulVec, Pi.smul_apply, smul_eq_mul]
  have e : ∀ π : Equiv.Perm (Fin n), a4 lam π * ew lam (x ∘ π) =
      (if π ∈ rowStab n lam.val then 1 else 0) * ew lam x := by
    intro π
    unfold a4 ew
    by_cases h : π ∈ rowStab n lam.val
    · rw [if_pos h]
      have hiff : x ∘ π = w4 lam ↔ x = w4 lam := by
        constructor
        · intro h'
          have : x = (x ∘ π) ∘ ⇑(π⁻¹) := by funext p; simp [pinv_l]
          rw [this, h', w4_comp lam (rowStab_inv lam h)]
        · intro h'; rw [h', w4_comp lam h]
      by_cases hx : x = w4 lam
      · rw [if_pos (hiff.mpr hx), if_pos hx]
      · rw [if_neg (fun h' => hx (hiff.mp h')), if_neg hx]
    · rw [if_neg h, zero_mul, zero_mul]
  simp_rw [e]
  rw [← Finset.sum_mul, Finset.sum_boole]
  simp

/-- the normalization of `|ϕ_λ⟩` -/
def c0 : ℂ := ((∏ c ∈ Finset.range (lam.val.rowLen 0),
  Real.sqrt ((lam.val.colLen c).factorial : ℝ) : ℝ) : ℂ)⁻¹

lemma c0_ne : c0 lam ≠ 0 := by
  unfold c0
  apply inv_ne_zero
  rw [Complex.ofReal_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro c _
  apply Real.sqrt_ne_zero'.mpr
  exact_mod_cast Nat.factorial_pos _

lemma repState_eq : repState n d lam.val = c0 lam • (Tm d (b4 lam) *ᵥ ew lam) := by
  funext x
  unfold repState
  rw [Pi.smul_apply, smul_eq_mul, Tm_mulVec]
  congr 1
  have hR : (∑ π, b4 lam π * ew lam (x ∘ π)) =
      ∑ π ∈ colStab n lam.val, sg π * ew lam (x ∘ π) := by
    unfold b4
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hR]
  apply Finset.sum_nbij' (fun σ => σ⁻¹) (fun σ => σ⁻¹)
  · intro σ hσ; exact colStab_inv lam hσ
  · intro σ hσ; exact colStab_inv lam hσ
  · intro σ _; simp
  · intro σ _; simp
  · intro σ _
    have hiff : (∀ p, ((x p : ℕ) = rowOf lam.val (σ p).val)) ↔ x ∘ ⇑(σ⁻¹) = w4 lam := by
      constructor
      · intro h
        funext p
        apply Fin.ext
        simp only [Function.comp_apply, w4]
        have := h (σ⁻¹ p)
        rw [pinv_l] at this
        exact this
      · intro h p
        have := congrArg (fun f => (f (σ p) : ℕ)) h
        simp only [Function.comp_apply, pinv_r, w4] at this
        exact this
    unfold ew
    rw [sg_inv]
    by_cases h : ∀ p, ((x p : ℕ) = rowOf lam.val (σ p).val)
    · rw [if_pos h, if_pos (hiff.mp h), mul_one]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]

/-- the Young symmetrizer `y = b a` acting on tensors -/
def Y4 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := Tm d (y4 lam)

lemma Y4_ew : Y4 lam *ᵥ ew lam = ((rowStab n lam.val).card : ℂ) • (Tm d (b4 lam) *ᵥ ew lam) := by
  unfold Y4 y4
  rw [Tm_cv, ← Matrix.mulVec_mulVec, Tm_a4_ew, Matrix.mulVec_smul]

lemma rowStab_card_ne : ((rowStab n lam.val).card : ℂ) ≠ 0 := by
  have : (1 : Equiv.Perm (Fin n)) ∈ rowStab n lam.val := by simp [rowStab]
  have h := Finset.card_pos.mpr ⟨1, this⟩
  exact_mod_cast h.ne'

/-- `|ϕ_λ⟩ = (c₀/|R|) Y |w⟩` -/
lemma phi_Y : repState n d lam.val =
    (c0 lam / ((rowStab n lam.val).card : ℂ)) • (Y4 lam *ᵥ ew lam) := by
  rw [Y4_ew, smul_smul, div_mul_cancel₀ _ (rowStab_card_ne lam), ← repState_eq]

lemma iso_Y4 : isotypicProjector lam * Y4 lam = Y4 lam := by
  unfold Y4
  rw [iso_eq, ← Tm_cv, EY_y4]

lemma iso_phi : isotypicProjector lam *ᵥ repState n d lam.val = repState n d lam.val := by
  rw [phi_Y, Matrix.mulVec_smul, Matrix.mulVec_mulVec, iso_Y4]

lemma phi_w4 : repState n d lam.val (w4 lam) = c0 lam := by
  unfold repState
  rw [show ((∏ c ∈ Finset.range (lam.val.rowLen 0),
      Real.sqrt ((lam.val.colLen c).factorial : ℝ) : ℝ) : ℂ)⁻¹ = c0 lam from rfl]
  rw [Finset.sum_eq_single 1]
  · have : ∀ p, ((w4 lam p : ℕ) = rowOf lam.val ((1 : Equiv.Perm (Fin n)) p).val) := by
      intro p; rfl
    rw [if_pos this]
    simp
  · intro σ hσ h1
    rw [if_neg]
    intro h
    apply h1
    ext p
    simp only [colStab, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hr := h p
    simp only [w4] at hr
    have := lay_inj lam.val (by rw [card_eq' lam]; exact (σ p).isLt)
      (by rw [card_eq' lam]; exact p.isLt) hr.symm (hσ p)
    simpa using this
  · intro h
    exact absurd (by simp [colStab]) h

lemma phi_ne : repState n d lam.val ≠ 0 := by
  intro h
  have := congrFun h (w4 lam)
  rw [phi_w4] at this
  exact c0_ne lam this

end Vec4

section Irr4

variable {n : ℕ}

/-- the star of the group algebra, `x* (g) = conj (x g⁻¹)` -/
def gs (x : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ := fun g => star (x g⁻¹)

lemma gs_gs (x : Equiv.Perm (Fin n) → ℂ) : gs (gs x) = x := by
  funext g; simp [gs]

lemma gs_cv (x y : Equiv.Perm (Fin n) → ℂ) : gs (cv x y) = cv (gs y) (gs x) := by
  funext z
  simp only [gs, cv, star_sum, star_mul']
  rw [← Equiv.sum_comp (Equiv.mulLeft z⁻¹)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_inv_cancel_right]
  ring

lemma cv_gs_one (x : Equiv.Perm (Fin n) → ℂ) :
    (cv x (gs x)) 1 = ∑ w, ((Complex.normSq (x w) : ℝ) : ℂ) := by
  simp only [cv, gs, mul_one, inv_inv]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Complex.mul_conj]
  rfl

lemma pos_zero (x : Equiv.Perm (Fin n) → ℂ) (h : (cv x (gs x)) 1 = 0) : x = 0 := by
  rw [cv_gs_one] at h
  have h' : ∑ w, Complex.normSq (x w) = 0 := by exact_mod_cast h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Complex.normSq_nonneg (x w))).mp h'
  funext w
  exact Complex.normSq_eq_zero.mp (h2 w (Finset.mem_univ _))

lemma zxz_zero (z : Equiv.Perm (Fin n) → ℂ) (h : ∀ x, cv (cv z x) z = 0) : z = 0 := by
  have hgs : gs (cv z (gs z)) = cv z (gs z) := by rw [gs_cv, gs_gs]
  have hsq : cv (cv z (gs z)) (cv z (gs z)) = 0 := by
    rw [show cv (cv z (gs z)) (cv z (gs z)) = cv (cv (cv z (gs z)) z) (gs z) by
      simp only [cv_assoc], h (gs z), cv_zero_left]
  have hh0 : cv z (gs z) = 0 := pos_zero _ (by rw [hgs, hsq]; rfl)
  exact pos_zero z (by rw [hh0]; rfl)

variable {d : ℕ} (lam : Partition d n)

/-- the constant with `|ϕ_λ⟩ = κc · Y|w⟩` -/
def kc : ℂ := c0 lam / ((rowStab n lam.val).card : ℂ)

lemma kc_ne : kc lam ≠ 0 := div_ne_zero (c0_ne lam) (rowStab_card_ne lam)

lemma Yew_ne : Y4 lam *ᵥ ew lam ≠ 0 := by
  intro h
  apply phi_ne lam
  rw [phi_Y, h, smul_zero]

lemma Ymem (W : Submodule ℂ (Vec n d))
    (hinv : ∀ π : Equiv.Perm (Fin n), ∀ w ∈ W, P n d π *ᵥ w ∈ W) {u : Vec n d} (hu : u ∈ W) :
    Y4 lam *ᵥ u ∈ W := by
  unfold Y4 Tm
  rw [Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro π _
  rw [Matrix.smul_mulVec]
  exact W.smul_mem _ (hinv π u hu)

lemma Y_P_phi (π : Equiv.Perm (Fin n)) :
    ∃ t : ℂ, Y4 lam *ᵥ (P n d π *ᵥ repState n d lam.val) = t • repState n d lam.val := by
  obtain ⟨t, ht⟩ := y4_mid lam (dl π)
  refine ⟨t, ?_⟩
  have h1 : Y4 lam *ᵥ (P n d π *ᵥ (Y4 lam *ᵥ ew lam)) =
      Tm d (cv (cv (y4 lam) (dl π)) (y4 lam)) *ᵥ ew lam := by
    unfold Y4
    simp only [Matrix.mulVec_mulVec, P, ← Tm_dl, ← Tm_cv, cv_assoc]
  rw [phi_Y, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, ht, Tm_smul', Matrix.smul_mulVec,
    smul_comm]
  rfl

lemma Y_span {u : Vec n d}
    (hu : u ∈ Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) =>
      P n d π *ᵥ repState n d lam.val)) :
    ∃ t : ℂ, Y4 lam *ᵥ u = t • repState n d lam.val := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact Y_P_phi lam π
  | zero => exact ⟨0, by rw [Matrix.mulVec_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [Matrix.mulVec_add, ha, hb, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c * a, by rw [Matrix.mulVec_smul, ha, smul_smul]⟩

lemma irreducible4 (W : Submodule ℂ (Vec n d))
    (hW : W ≤ Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) =>
      P n d π *ᵥ repState n d lam.val))
    (hinv : ∀ π : Equiv.Perm (Fin n), ∀ w ∈ W, P n d π *ᵥ w ∈ W) :
    W = ⊥ ∨ W = Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) =>
      P n d π *ᵥ repState n d lam.val) := by
  by_cases h : ∃ u ∈ W, Y4 lam *ᵥ u ≠ 0
  · right
    obtain ⟨u, hu, hne⟩ := h
    obtain ⟨t, ht⟩ := Y_span lam (hW hu)
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ht
      exact hne ht
    have hφ : repState n d lam.val ∈ W := by
      have := W.smul_mem t⁻¹ (Ymem lam W hinv hu)
      rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
      exact this
    apply le_antisymm hW
    rw [Submodule.span_le]
    rintro _ ⟨π, rfl⟩
    exact hinv π _ hφ
  · left
    push Not at h
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hW hu)
    have hu' : u = Tm d c *ᵥ repState n d lam.val := by
      rw [← hc]
      unfold Tm
      rw [Matrix.sum_mulVec]
      apply Finset.sum_congr rfl
      intro π _
      rw [Matrix.smul_mulVec]
      try rfl
    have key : ∀ σ : Equiv.Perm (Fin n), cv (cv (y4 lam) (cv (dl σ) c)) (y4 lam) = 0 := by
      intro σ
      obtain ⟨t, ht⟩ := y4_mid lam (cv (dl σ) c)
      have h1 : Y4 lam *ᵥ (P n d σ *ᵥ u) = 0 := h _ (hinv σ u hu)
      have hX : Y4 lam *ᵥ (P n d σ *ᵥ (Tm d c *ᵥ (Y4 lam *ᵥ ew lam))) =
          Tm d (cv (cv (y4 lam) (cv (dl σ) c)) (y4 lam)) *ᵥ ew lam := by
        unfold Y4
        simp only [Matrix.mulVec_mulVec, P, ← Tm_dl, ← Tm_cv, cv_assoc]
      have h2 : Y4 lam *ᵥ (P n d σ *ᵥ u) =
          kc lam • (Tm d (cv (cv (y4 lam) (cv (dl σ) c)) (y4 lam)) *ᵥ ew lam) := by
        rw [hu', phi_Y, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hX]
        rfl
      rw [h2, ht, Tm_smul', Matrix.smul_mulVec, smul_smul] at h1
      have : kc lam * t = 0 := by
        rcases smul_eq_zero.mp h1 with h' | h'
        · exact h'
        · exact absurd h' (Yew_ne lam)
      have ht0 : t = 0 := by
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' (kc_ne lam)
        · exact h'
      rw [ht, ht0, zero_smul]
    have key2 : ∀ x : Equiv.Perm (Fin n) → ℂ, cv (cv (y4 lam) (cv x c)) (y4 lam) = 0 := by
      intro x
      rw [decomp x, cv_sum_left, cv_sum_right, cv_sum_left]
      apply Finset.sum_eq_zero
      intro σ _
      rw [cv_smul_left, cv_smul_right, cv_smul_left, key σ, smul_zero]
    have hz : cv c (y4 lam) = 0 := by
      apply zxz_zero
      intro x
      rw [show cv (cv (cv c (y4 lam)) x) (cv c (y4 lam)) =
          cv c (cv (cv (y4 lam) (cv x c)) (y4 lam)) by simp only [cv_assoc], key2 x,
        cv_zero_right]
    rw [hu', phi_Y, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    unfold Y4
    rw [← Tm_cv, hz, Tm_zero', Matrix.zero_mulVec, smul_zero]

end Irr4

end

end W76

open W76 in
theorem solution {n d : ℕ} (lam : Partition d n) :
    let φ : Vec n d := repState n d lam.val
    let V : Submodule ℂ (Vec n d) :=
      Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin n) => P n d π *ᵥ φ)
    isotypicProjector lam *ᵥ φ = φ ∧ V ≠ ⊥ ∧
    ∀ W : Submodule ℂ (Vec n d), W ≤ V →
      (∀ π : Equiv.Perm (Fin n), ∀ w ∈ W, P n d π *ᵥ w ∈ W) → W = ⊥ ∨ W = V := by
  intro φ V
  refine ⟨iso_phi lam, ?_, fun W hW hinv => irreducible4 lam W hW hinv⟩
  intro hV
  apply phi_ne lam
  have hmem : φ ∈ V := Submodule.subset_span ⟨1, by
    show tensorPermutation d n 1 *ᵥ φ = φ
    rw [T_one', Matrix.one_mulVec]⟩
  rw [hV] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

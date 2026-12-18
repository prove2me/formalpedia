-- Prove2me | solution 1 for SwapSchur.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:38:52.014583+00:00
-- url     : https://prove2.me/submissions/342c1ea3-5bbd-4b12-bc74-24c1339b2d3e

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

section Shape9

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hk hlam

lemma mem00 : ((0, 0) : ℕ × ℕ) ∈ lam.val.cells := by
  rw [shape_cells hk lam hlam]
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩

lemma mem01 : ((0, 1) : ℕ × ℕ) ∈ lam.val.cells := by
  rw [shape_cells hk lam hlam]
  exact Finset.mem_insert_self _ _

/-- position of the cell `(0,0)` -/
def px0 : Fin (k + 1) := cellNumbering lam ⟨(0, 0), mem00 hk lam hlam⟩

/-- position of the cell `(0,1)` -/
def py : Fin (k + 1) := cellNumbering lam ⟨(0, 1), mem01 hk lam hlam⟩

lemma cell_cases (i : Fin (k + 1)) :
    ((cellNumbering lam).symm i).val = (0, 1) ∨
      ∃ r, r < k ∧ ((cellNumbering lam).symm i).val = (r, 0) := by
  have h : ((cellNumbering lam).symm i).val ∈
      insert ((0 : ℕ), (1 : ℕ)) ((Finset.range k).image fun r => (r, 0)) := by
    rw [← shape_cells hk lam hlam]
    exact ((cellNumbering lam).symm i).property
  rcases Finset.mem_insert.mp h with h1 | h1
  · left; exact h1
  · right
    obtain ⟨r, hr, hr2⟩ := Finset.mem_image.mp h1
    exact ⟨r, Finset.mem_range.mp hr, hr2.symm⟩

lemma py_cell : ((cellNumbering lam).symm (py hk lam hlam)).val = (0, 1) := by
  simp [py]

lemma px0_cell : ((cellNumbering lam).symm (px0 hk lam hlam)).val = (0, 0) := by
  simp [px0]

lemma eq_py_of_cell {i : Fin (k + 1)} (h : ((cellNumbering lam).symm i).val = (0, 1)) :
    i = py hk lam hlam := by
  have : (cellNumbering lam).symm i = ⟨(0, 1), mem01 hk lam hlam⟩ := Subtype.ext h
  calc i = cellNumbering lam ((cellNumbering lam).symm i) := (Equiv.apply_symm_apply _ _).symm
    _ = py hk lam hlam := by rw [this]; rfl

lemma eq_px0_of_cell {i : Fin (k + 1)} (h : ((cellNumbering lam).symm i).val = (0, 0)) :
    i = px0 hk lam hlam := by
  have : (cellNumbering lam).symm i = ⟨(0, 0), mem00 hk lam hlam⟩ := Subtype.ext h
  calc i = cellNumbering lam ((cellNumbering lam).symm i) := (Equiv.apply_symm_apply _ _).symm
    _ = px0 hk lam hlam := by rw [this]; rfl

lemma cl_py : cl lam (py hk lam hlam) = 1 := by
  simp only [cl, py_cell hk lam hlam]

lemma rw_py : rw' lam (py hk lam hlam) = 0 := by
  simp only [rw', py_cell hk lam hlam]

lemma cl_px0 : cl lam (px0 hk lam hlam) = 0 := by
  simp only [cl, px0_cell hk lam hlam]

lemma rw_px0 : rw' lam (px0 hk lam hlam) = 0 := by
  simp only [rw', px0_cell hk lam hlam]

lemma px0_ne_py : px0 hk lam hlam ≠ py hk lam hlam := by
  intro h
  have := cl_px0 hk lam hlam
  rw [h, cl_py hk lam hlam] at this
  exact absurd this (by norm_num)

lemma cl_zero_of_ne {i : Fin (k + 1)} (h : i ≠ py hk lam hlam) : cl lam i = 0 := by
  rcases cell_cases hk lam hlam i with h1 | ⟨r, _, h1⟩
  · exact absurd (eq_py_of_cell hk lam hlam h1) h
  · simp only [cl, h1]

lemma eq_of_rw_zero {i : Fin (k + 1)} (h : rw' lam i = 0) :
    i = px0 hk lam hlam ∨ i = py hk lam hlam := by
  rcases cell_cases hk lam hlam i with h1 | ⟨r, _, h1⟩
  · right; exact eq_py_of_cell hk lam hlam h1
  · left
    apply eq_px0_of_cell hk lam hlam
    simp only [rw', h1] at h
    rw [h1, h]

lemma mem_C_iff (π : Equiv.Perm (Fin (k + 1))) :
    π ∈ columnPermutations lam ↔ π (py hk lam hlam) = py hk lam hlam := by
  rw [mem_C]
  constructor
  · intro h
    have h1 := h (py hk lam hlam)
    rw [cl_py hk lam hlam] at h1
    by_contra hne
    rw [cl_zero_of_ne hk lam hlam hne] at h1
    exact absurd h1 (by norm_num)
  · intro h i
    by_cases hi : i = py hk lam hlam
    · rw [hi, h]
    · have hne : π i ≠ py hk lam hlam := by
        intro h'
        apply hi
        apply π.injective
        rw [h', h]
      rw [cl_zero_of_ne hk lam hlam hne, cl_zero_of_ne hk lam hlam hi]

lemma mem_R_iff (π : Equiv.Perm (Fin (k + 1))) :
    π ∈ rowPermutations lam ↔ π = 1 ∨ π = Equiv.swap (px0 hk lam hlam) (py hk lam hlam) := by
  set a := px0 hk lam hlam with ha
  set b := py hk lam hlam with hb
  have hab : a ≠ b := px0_ne_py hk lam hlam
  constructor
  · intro hπ
    rw [mem_R] at hπ
    have hfix : ∀ i, i ≠ a → i ≠ b → π i = i := by
      intro i hia hib
      have hr := hπ i
      have hnz : rw' lam i ≠ 0 := by
        intro h0
        rcases eq_of_rw_zero hk lam hlam h0 with h' | h'
        · exact hia h'
        · exact hib h'
      have hπa : π i ≠ a := by
        intro h'
        apply hnz
        rw [← hr, h', ha, rw_px0 hk lam hlam]
      have hπb : π i ≠ b := by
        intro h'
        apply hnz
        rw [← hr, h', hb, rw_py hk lam hlam]
      apply cell_inj lam hr
      rw [cl_zero_of_ne hk lam hlam hπb, cl_zero_of_ne hk lam hlam hib]
    have hra : rw' lam (π a) = 0 := by rw [hπ a, ha, rw_px0 hk lam hlam]
    have hrb : rw' lam (π b) = 0 := by rw [hπ b, hb, rw_py hk lam hlam]
    rcases eq_of_rw_zero hk lam hlam hra with h1 | h1
    · left
      have h2 : π b = b := by
        rcases eq_of_rw_zero hk lam hlam hrb with h3 | h3
        · exact absurd (π.injective (h3.trans h1.symm)) (Ne.symm hab)
        · exact h3
      ext i
      by_cases hia : i = a
      · rw [hia, h1]; rfl
      · by_cases hib : i = b
        · rw [hib, h2]; rfl
        · rw [hfix i hia hib]; rfl
    · right
      have h2 : π b = a := by
        rcases eq_of_rw_zero hk lam hlam hrb with h3 | h3
        · exact h3
        · exact absurd (π.injective (h3.trans h1.symm)) (Ne.symm hab)
      ext i
      by_cases hia : i = a
      · rw [hia, h1, Equiv.swap_apply_left]
      · by_cases hib : i = b
        · rw [hib, h2, Equiv.swap_apply_right]
        · rw [hfix i hia hib, Equiv.swap_apply_of_ne_of_ne hia hib]
  · rintro (h | h)
    · rw [h]; exact one_mem_R lam
    · rw [h]
      apply swap_mem_R lam
      rw [ha, hb, rw_px0 hk lam hlam, rw_py hk lam hlam]

end Shape9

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

section Gen9

variable {k : ℕ}

/-- the qudit `1` -/
def o1 (hk : 1 ≤ k) : Fin (k + 1) := ⟨1, by omega⟩

lemma zero_ne_o1 (hk : 1 ≤ k) : (0 : Fin (k + 1)) ≠ o1 hk := by
  intro h
  have := congrArg Fin.val h
  simp [o1] at this

/-- the transposition `(0 1)` -/
def τ01 (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 (o1 hk)

/-- the signed indicator of the permutations fixing qudit `0` -/
def bS (k : ℕ) : Equiv.Perm (Fin (k + 1)) → ℂ := fun z => if z 0 = 0 then sg z else 0

lemma one_ne_τ01 (hk : 1 ≤ k) : (1 : Equiv.Perm (Fin (k + 1))) ≠ τ01 hk := by
  intro h
  have := congrArg (fun p : Equiv.Perm (Fin (k + 1)) => p 0) h
  simp only [τ01, Equiv.Perm.one_apply, Equiv.swap_apply_left] at this
  exact zero_ne_o1 hk this

/-- the antisymmetric set `S = {1, …, k}` -/
def S9 (k : ℕ) : Finset (Fin (k + 1)) := Finset.univ.filter fun i => 1 ≤ i.val

lemma S9_card : (S9 k).card = k := by
  have : S9 k = Finset.univ.erase 0 := by
    ext i
    simp only [S9, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true]
    constructor
    · intro h h0; rw [h0] at h; simp at h
    · intro h; exact Nat.one_le_iff_ne_zero.mpr (fun h' => h (Fin.ext h'))
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

lemma Tm_add' {n : ℕ} (d : ℕ) (x y : Equiv.Perm (Fin n) → ℂ) : Tm d (x + y) = Tm d x + Tm d y := by
  unfold Tm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  simp [add_smul]

lemma Tm_bS {d : ℕ} : Tm d (bS k) = ((k.factorial : ℂ)) • antisymOn d (S9 k) := by
  unfold antisymOn
  rw [S9_card, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_smul]
  unfold Tm bS
  have hf : (Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => ∀ i, i ∉ S9 k → π i = i) =
      Finset.univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π 0 = 0 := by
    apply Finset.filter_congr
    intro π _
    constructor
    · intro h; apply h; simp [S9]
    · intro h i hi
      have : i = 0 := by
        simp only [S9, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact Fin.ext (by rw [Fin.val_zero]; omega)
      rw [this, h]
  have hiff : ∀ π : Equiv.Perm (Fin (k + 1)), (∀ i, i ∉ S9 k → π i = i) ↔ π 0 = 0 := by
    intro π
    have := Finset.ext_iff.mp hf π
    simpa using this
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : π 0 = 0
  · rw [if_pos h, if_pos ((hiff π).mpr h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h ((hiff π).mp h')), zero_smul]

end Gen9

section E2

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hlam in
lemma exists_g : ∃ g : Equiv.Perm (Fin (k + 1)),
    g (px0 hk lam hlam) = o1 hk ∧ g (py hk lam hlam) = 0 := by
  set a := px0 hk lam hlam
  set b := py hk lam hlam
  have hab : a ≠ b := px0_ne_py hk lam hlam
  have ha' : Equiv.swap b 0 a ≠ 0 := by
    intro h
    apply hab
    have : Equiv.swap b 0 a = Equiv.swap b 0 b := by rw [h, Equiv.swap_apply_left]
    exact (Equiv.swap b 0).injective this
  refine ⟨Equiv.swap (Equiv.swap b 0 a) (o1 hk) * Equiv.swap b 0, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne ha'.symm (zero_ne_o1 hk)

/-- a permutation carrying the cells `(0,0), (0,1)` to the qudits `1, 0` -/
def gg : Equiv.Perm (Fin (k + 1)) := Classical.choose (exists_g hk lam hlam)

lemma gg_px0 : gg hk lam hlam (px0 hk lam hlam) = o1 hk :=
  (Classical.choose_spec (exists_g hk lam hlam)).1

lemma gg_py : gg hk lam hlam (py hk lam hlam) = 0 :=
  (Classical.choose_spec (exists_g hk lam hlam)).2

/-- the conjugated Young symmetrizer, with row `{1, 0}` and column `{1, …, k}` -/
def e2 : Equiv.Perm (Fin (k + 1)) → ℂ := cj (gg hk lam hlam) (eY lam)

lemma cj_aY : cj (gg hk lam hlam) (aY lam) = dl 1 + dl (τ01 hk) := by
  funext z
  simp only [cj, aY, Pi.add_apply, dl]
  set g := gg hk lam hlam
  have key : g⁻¹ * z * g ∈ rowPermutations lam ↔ z = 1 ∨ z = τ01 hk := by
    rw [mem_R_iff hk lam hlam]
    have e1 : g⁻¹ * z * g = 1 ↔ z = 1 := by
      constructor
      · intro h
        have : z = g * (g⁻¹ * z * g) * g⁻¹ := by group
        rw [this, h]; group
      · intro h; rw [h]; group
    have e2' : g⁻¹ * z * g = Equiv.swap (px0 hk lam hlam) (py hk lam hlam) ↔ z = τ01 hk := by
      have hs : τ01 hk = g * Equiv.swap (px0 hk lam hlam) (py hk lam hlam) * g⁻¹ := by
        rw [← Equiv.swap_apply_apply, gg_px0, gg_py, τ01, Equiv.swap_comm]
      rw [hs]
      constructor
      · intro h
        have : z = g * (g⁻¹ * z * g) * g⁻¹ := by group
        rw [this, h]
      · intro h; rw [h]; group
    rw [e1, e2']
  by_cases h1 : z = 1
  · have h2 : z ≠ τ01 hk := by rw [h1]; exact one_ne_τ01 hk
    rw [if_pos (key.mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
  · by_cases h2 : z = τ01 hk
    · rw [if_pos (key.mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (fun h => by rcases key.mp h with h' | h'; exact h1 h'; exact h2 h'),
        if_neg h1, if_neg h2, add_zero]

lemma cj_bY : cj (gg hk lam hlam) (bY lam) = bS k := by
  funext z
  simp only [cj, bY, bS]
  have hgb : gg hk lam hlam (py hk lam hlam) = 0 := gg_py hk lam hlam
  have key : (gg hk lam hlam)⁻¹ * z * gg hk lam hlam ∈ columnPermutations lam ↔ z 0 = 0 := by
    rw [mem_C_iff hk lam hlam, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgb,
      Equiv.Perm.inv_eq_iff_eq, hgb]
  have hsg : sg ((gg hk lam hlam)⁻¹ * z * gg hk lam hlam) = sg z := by
    have h2 : sg (gg hk lam hlam) * sg (gg hk lam hlam) = 1 := sgc_mul_self _
    rw [sg_mul, sg_mul, sg_inv]
    linear_combination (sg z) * h2
  by_cases h : z 0 = 0
  · rw [if_pos (key.mpr h), if_pos h, hsg]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

lemma e2_eq : e2 hk lam hlam = cv (dl 1 + dl (τ01 hk)) (bS k) := by
  unfold e2 eY
  rw [cj_cv, cj_aY, cj_bY]

end E2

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

section WV9

variable {k : ℕ}

/-- `dl 1 + dl (0 1)` -/
def uA (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) → ℂ := dl 1 + dl (τ01 hk)

/-- the SWAP-test projector `(1 + (0 1))/2` in the group algebra -/
def sA (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) → ℂ := (1 / 2 : ℂ) • uA hk

/-- the antisymmetrizer of `{1, …, k}` in the group algebra -/
def aS (k : ℕ) : Equiv.Perm (Fin (k + 1)) → ℂ := ((k.factorial : ℂ))⁻¹ • bS k

lemma τ01_sq (hk : 1 ≤ k) : τ01 hk * τ01 hk = 1 := Equiv.swap_mul_self _ _

lemma uA_sq (hk : 1 ≤ k) : cv (uA hk) (uA hk) = (2 : ℂ) • uA hk := by
  unfold uA
  rw [cv_add_left, cv_add_right, cv_add_right]
  simp only [cv_dl_dl, τ01_sq, one_mul, mul_one]
  rw [two_smul]
  abel

lemma sA_uA (hk : 1 ≤ k) : cv (sA hk) (uA hk) = uA hk := by
  unfold sA
  rw [cv_smul_left, uA_sq, smul_smul]
  norm_num

lemma sA_idem (hk : 1 ≤ k) : cv (sA hk) (sA hk) = sA hk := by
  unfold sA
  rw [cv_smul_left, cv_smul_right, uA_sq, smul_smul, smul_smul]
  norm_num

lemma Tm_sA (d : ℕ) (hk : 1 ≤ k) : Tm d (sA hk) = symPair d (0 : Fin (k + 1)) (o1 hk) := by
  unfold sA uA
  rw [Tm_smul', Tm_add', Tm_dl, Tm_dl, T_one', symPair_eq]
  rfl

lemma Tm_aS (d : ℕ) : Tm d (aS k) = antisymOn d (S9 k) := by
  unfold aS
  rw [Tm_smul', Tm_bS, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),
    one_smul]

end WV9

section F2

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

/-- the conjugated primitive idempotent -/
def f2 : Equiv.Perm (Fin (k + 1)) → ℂ := cj (gg hk lam hlam) (fY lam)

lemma f2_eq : f2 hk lam hlam = (κY lam)⁻¹ • e2 hk lam hlam := by
  unfold f2 e2 fY
  rw [cj_smul]

lemma e2_f2 : e2 hk lam hlam = κY lam • f2 hk lam hlam := by
  rw [f2_eq, smul_smul, mul_inv_cancel₀ (κY_ne lam), one_smul]

lemma f2_idem : cv (f2 hk lam hlam) (f2 hk lam hlam) = f2 hk lam hlam := by
  unfold f2
  rw [← cj_cv, fY_idem]

lemma EY_f2 : cv (EY lam) (f2 hk lam hlam) = f2 hk lam hlam := by
  unfold f2
  conv_lhs => rw [← cj_EY lam (gg hk lam hlam)]
  rw [← cj_cv, EY_fY]

lemma sA_e2 : cv (sA hk) (e2 hk lam hlam) = e2 hk lam hlam := by
  rw [e2_eq, ← cv_assoc]
  rw [show dl 1 + dl (τ01 hk) = uA hk from rfl, sA_uA]

lemma sA_f2 : cv (sA hk) (f2 hk lam hlam) = f2 hk lam hlam := by
  rw [f2_eq, cv_smul_right, sA_e2]

lemma sA_aS : cv (sA hk) (aS k) = (1 / (2 * (k.factorial : ℂ))) • e2 hk lam hlam := by
  unfold sA aS
  rw [cv_smul_left, cv_smul_right, e2_eq, smul_smul]
  congr 1
  try ring

/-- `W = E s` -/
def Wv : Equiv.Perm (Fin (k + 1)) → ℂ := cv (EY lam) (sA hk)

/-- `V = f₂ s` -/
def Vv : Equiv.Perm (Fin (k + 1)) → ℂ := cv (f2 hk lam hlam) (sA hk)

lemma W_idem : cv (Wv hk lam) (Wv hk lam) = Wv hk lam := by
  unfold Wv
  calc cv (cv (EY lam) (sA hk)) (cv (EY lam) (sA hk))
      = cv (EY lam) (cv (cv (sA hk) (EY lam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (EY lam) (cv (cv (EY lam) (sA hk)) (sA hk)) := by rw [← EY_comm]
    _ = cv (cv (EY lam) (EY lam)) (cv (sA hk) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (EY lam) (sA hk) := by rw [EY_idem, sA_idem]

lemma V_idem : cv (Vv hk lam hlam) (Vv hk lam hlam) = Vv hk lam hlam := by
  unfold Vv
  calc cv (cv (f2 hk lam hlam) (sA hk)) (cv (f2 hk lam hlam) (sA hk))
      = cv (f2 hk lam hlam) (cv (cv (sA hk) (f2 hk lam hlam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (cv (f2 hk lam hlam) (f2 hk lam hlam)) (sA hk) := by
        rw [sA_f2, cv_assoc]
    _ = cv (f2 hk lam hlam) (sA hk) := by rw [f2_idem]

lemma WV_eq : cv (Wv hk lam) (Vv hk lam hlam) = Vv hk lam hlam := by
  unfold Wv Vv
  calc cv (cv (EY lam) (sA hk)) (cv (f2 hk lam hlam) (sA hk))
      = cv (EY lam) (cv (cv (sA hk) (f2 hk lam hlam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (cv (EY lam) (f2 hk lam hlam)) (sA hk) := by rw [sA_f2, cv_assoc]
    _ = cv (f2 hk lam hlam) (sA hk) := by rw [EY_f2]

lemma VW_eq : cv (Vv hk lam hlam) (Wv hk lam) = Vv hk lam hlam := by
  unfold Wv Vv
  calc cv (cv (f2 hk lam hlam) (sA hk)) (cv (EY lam) (sA hk))
      = cv (f2 hk lam hlam) (cv (cv (sA hk) (EY lam)) (sA hk)) := by
        rw [cv_assoc, cv_assoc]
    _ = cv (f2 hk lam hlam) (cv (EY lam) (cv (sA hk) (sA hk))) := by
        rw [← EY_comm, cv_assoc]
    _ = cv (cv (EY lam) (f2 hk lam hlam)) (sA hk) := by
        rw [sA_idem, ← cv_assoc, ← EY_comm]
    _ = cv (f2 hk lam hlam) (sA hk) := by rw [EY_f2]

lemma WmV_idem : cv (Wv hk lam - Vv hk lam hlam) (Wv hk lam - Vv hk lam hlam) =
    Wv hk lam - Vv hk lam hlam := by
  rw [cv_sub_left, cv_sub_right, cv_sub_right, W_idem, WV_eq, VW_eq, V_idem]
  abel

end F2

section Kappa

lemma sum_fix0 (m : ℕ) :
    (∑ w : Equiv.Perm (Fin (m + 1)), if w 0 = 0 then (1 : ℂ) else 0) = (m.factorial : ℂ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero]
  rw [Finset.sum_eq_single 0]
  · simp [Finset.card_univ, Fintype.card_perm]
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg hp]
  · simp

lemma sum_fix01 (m : ℕ) :
    (∑ w : Equiv.Perm (Fin (m + 1 + 1)), if w 0 = 1 ∧ w 1 = 0 then (1 : ℂ) else 0) =
      (m.factorial : ℂ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one]
  rw [Finset.sum_eq_single 1]
  · have key : ∀ e : Equiv.Perm (Fin (m + 1)),
        Equiv.swap 0 1 (e 0).succ = 0 ↔ e 0 = 0 := by
      intro e
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      constructor
      · intro h
        exact Fin.succ_injective _ (h.trans (Fin.succ_zero_eq_one).symm)
      · intro h
        rw [h, Fin.succ_zero_eq_one]
    try simp only [true_and]
    simp_rw [key]
    exact sum_fix0 m
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    exact fun h => hp h.1
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma o1_eq_one (m : ℕ) (hk : 1 ≤ m + 1) : o1 hk = (1 : Fin (m + 1 + 1)) := by
  apply Fin.ext
  simp [o1]

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

lemma e2_one : e2 hk lam hlam 1 = 1 := by
  simp only [e2, cj, mul_one, inv_mul_cancel]
  exact eY_one lam

lemma e2_sq : cv (e2 hk lam hlam) (e2 hk lam hlam) = κY lam • e2 hk lam hlam := by
  unfold e2
  rw [← cj_cv, eY_sq', cj_smul]

lemma hτ0 (x : Fin (k + 1)) : τ01 hk x = 0 ↔ x = o1 hk := by
  unfold τ01
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

lemma sg_τ01 : sg (τ01 hk) = -1 := by
  simp [sg, τ01, Equiv.Perm.sign_swap (zero_ne_o1 hk)]

lemma e2_val (z : Equiv.Perm (Fin (k + 1))) :
    e2 hk lam hlam z = if z 0 = 0 then sg z else if z 0 = o1 hk then -sg z else 0 := by
  rw [e2_eq, cv_add_left, cv_dl_left, cv_dl_left]
  simp only [Pi.add_apply, inv_one, one_mul, τ01, Equiv.swap_inv]
  rw [show Equiv.swap 0 (o1 hk) = τ01 hk from rfl]
  simp only [bS]
  have hτm : (τ01 hk * z) 0 = 0 ↔ z 0 = o1 hk := by
    rw [Equiv.Perm.mul_apply]; exact hτ0 hk _
  have hne : o1 hk ≠ 0 := (zero_ne_o1 hk).symm
  have hne' : (0 : Fin (k + 1)) ≠ o1 hk := zero_ne_o1 hk
  by_cases h0 : z 0 = 0
  · have hn : ¬ (τ01 hk * z) 0 = 0 := by rw [hτm, h0]; exact zero_ne_o1 hk
    simp only [h0, hn, hne, hne', if_true, if_false, ↓reduceIte, add_zero]
  · by_cases h1 : z 0 = o1 hk
    · have hp : (τ01 hk * z) 0 = 0 := hτm.mpr h1
      simp only [h0, h1, hp, hne, hne', if_true, if_false, ↓reduceIte, zero_add]
      rw [sg_mul, sg_τ01]
      ring
    · have hn : ¬ (τ01 hk * z) 0 = 0 := fun h => h1 (hτm.mp h)
      simp only [h0, h1, hn, hne, hne', if_false, ↓reduceIte, add_zero]

lemma e2_term (w : Equiv.Perm (Fin (k + 1))) :
    e2 hk lam hlam w * e2 hk lam hlam w⁻¹ =
      (if w 0 = 0 then 1 else 0) + (if w 0 = o1 hk ∧ w (o1 hk) = 0 then 1 else 0) := by
  rw [e2_val, e2_val]
  have hinv0 : w⁻¹ 0 = 0 ↔ w 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact eq_comm
  have hinv1 : w⁻¹ 0 = o1 hk ↔ w (o1 hk) = 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact eq_comm
  have hss : sg w * sg w = 1 := sgc_mul_self w
  have hne : o1 hk ≠ 0 := (zero_ne_o1 hk).symm
  have hne' : (0 : Fin (k + 1)) ≠ o1 hk := zero_ne_o1 hk
  by_cases h0 : w 0 = 0
  · have h0' : w⁻¹ 0 = 0 := hinv0.mpr h0
    have hc : ¬ (w 0 = o1 hk ∧ w (o1 hk) = 0) := fun h => zero_ne_o1 hk (h0 ▸ h.1)
    simp only [h0, h0', hne, hne', false_and, if_true, if_false, ↓reduceIte, add_zero, sg_inv]
    linear_combination hss
  · have hn0 : ¬ w⁻¹ 0 = 0 := fun h => h0 (hinv0.mp h)
    by_cases h1 : w 0 = o1 hk
    · by_cases h2 : w (o1 hk) = 0
      · have h2' : w⁻¹ 0 = o1 hk := hinv1.mpr h2
        have hc : w 0 = o1 hk ∧ w (o1 hk) = 0 := ⟨h1, h2⟩
        simp only [h0, hn0, h2', h1, h2, hne, hne', if_true, if_false, ↓reduceIte, zero_add,
          and_self, sg_inv]
        linear_combination hss
      · have h2' : ¬ w⁻¹ 0 = o1 hk := fun h => h2 (hinv1.mp h)
        have hc : ¬ (w 0 = o1 hk ∧ w (o1 hk) = 0) := fun h => h2 h.2
        simp only [h0, hn0, h2', hc, h1, h2, hne, hne', if_false, if_true, ↓reduceIte, add_zero,
          and_false]
        try ring
    · have hc : ¬ (w 0 = o1 hk ∧ w (o1 hk) = 0) := fun h => h1 h.1
      simp only [h0, h1, hc, hne, hne', if_false, ↓reduceIte, add_zero, false_and]
      try ring

include hlam in
lemma kappa_sum : κY lam = ∑ w : Equiv.Perm (Fin (k + 1)),
    ((if w 0 = 0 then (1 : ℂ) else 0) + (if w 0 = o1 hk ∧ w (o1 hk) = 0 then 1 else 0)) := by
  have h := congrFun (e2_sq hk lam hlam) 1
  simp only [cv, Pi.smul_apply, smul_eq_mul, e2_one, mul_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro w _
  exact e2_term hk lam hlam w

include hk hlam in
lemma kappa_val : κY lam = (k.factorial : ℂ) + ((k - 1).factorial : ℂ) := by
  rw [kappa_sum hk lam hlam, Finset.sum_add_distrib, sum_fix0 k]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [o1_eq_one m hk, sum_fix01 m]
  simp

end Kappa

section WeqV

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

/-- the class function `x ↦ Σ_h e(h⁻¹ x h)` -/
def Gc (x : Equiv.Perm (Fin (k + 1))) : ℂ := ∑ h : Equiv.Perm (Fin (k + 1)), eY lam (h⁻¹ * x * h)

lemma Gc_conj (g x : Equiv.Perm (Fin (k + 1))) : Gc lam (g * x * g⁻¹) = Gc lam x := by
  unfold Gc
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_mulLeft]
  congr 1
  group

lemma swap_class {M : Type*} (F : Equiv.Perm (Fin (k + 1)) → M)
    (hF : ∀ (π : Equiv.Perm (Fin (k + 1))) (a b : Fin (k + 1)),
      F (Equiv.swap (π a) (π b)) = F (Equiv.swap a b))
    {i j : Fin (k + 1)} (hij : i ≠ j) : F (Equiv.swap i j) = F (Equiv.swap 0 (o1 hk)) := by
  have h01 : (0 : Fin (k + 1)) ≠ o1 hk := zero_ne_o1 hk
  have hj'0 : Equiv.swap 0 i j ≠ 0 := by
    intro h
    apply hij
    have : Equiv.swap 0 i j = Equiv.swap 0 i i := by rw [h, Equiv.swap_apply_right]
    exact ((Equiv.swap 0 i).injective this).symm
  have step1 := hF (Equiv.swap 0 i) i j
  rw [Equiv.swap_apply_right] at step1
  have step2 := hF (Equiv.swap (o1 hk) (Equiv.swap 0 i j)) 0 (Equiv.swap 0 i j)
  rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_right] at step2
  rw [← step1, ← step2]

lemma Gc_tau : ((k : ℂ) + 1) * (k : ℂ) * Gc lam (τ01 hk) =
    (((k + 1).factorial : ℕ) : ℂ) * cE lam := by
  have h1 : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else Gc lam (Equiv.swap i j)) =
      ((k : ℂ) + 1) * (k : ℂ) * Gc lam (τ01 hk) := by
    have e : ∀ i j : Fin (k + 1), (if i = j then (0 : ℂ) else Gc lam (Equiv.swap i j)) =
        if i = j then (0 : ℂ) else Gc lam (τ01 hk) := by
      intro i j
      by_cases h : i = j
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
        exact swap_class hk (Gc lam) (fun π a b => by rw [Equiv.swap_apply_apply, Gc_conj]) h
    simp_rw [e]
    rw [sum_ne_const]
    push_cast
    ring
  have h2 : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      if i = j then (0 : ℂ) else Gc lam (Equiv.swap i j)) =
      (((k + 1).factorial : ℕ) : ℂ) * cE lam := by
    unfold Gc
    have e : ∀ i j : Fin (k + 1), (if i = j then (0 : ℂ) else
        ∑ h : Equiv.Perm (Fin (k + 1)), eY lam (h⁻¹ * Equiv.swap i j * h)) =
        ∑ h : Equiv.Perm (Fin (k + 1)),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij]
        apply Finset.sum_congr rfl
        intro h _
        rw [if_neg hij, Equiv.swap_apply_apply, inv_inv]
    simp_rw [e]
    have e2 : ∀ h : Equiv.Perm (Fin (k + 1)), (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) = cE lam := by
      intro h
      unfold cE
      rw [← Equiv.sum_comp h]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Equiv.sum_comp h]
      apply Finset.sum_congr rfl
      intro j _
      have hi : h⁻¹ (h i) = i := by simp
      have hj : h⁻¹ (h j) = j := by simp
      rw [hi, hj]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos (by rw [hij])]
      · rw [if_neg hij, if_neg (fun h' => hij (h.injective h'))]
    calc (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ∑ h : Equiv.Perm (Fin (k + 1)),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))))
        = ∑ i : Fin (k + 1), ∑ h : Equiv.Perm (Fin (k + 1)), ∑ j : Fin (k + 1),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ h : Equiv.Perm (Fin (k + 1)), ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          (if i = j then (0 : ℂ) else eY lam (Equiv.swap (h⁻¹ i) (h⁻¹ j))) := Finset.sum_comm
      _ = ∑ h : Equiv.Perm (Fin (k + 1)), cE lam := Finset.sum_congr rfl (fun h _ => e2 h)
      _ = (((k + 1).factorial : ℕ) : ℂ) * cE lam := by
          simp [Finset.card_univ, Fintype.card_perm]
  rw [← h1, h2]

lemma fY_apply (z : Equiv.Perm (Fin (k + 1))) : fY lam z = (κY lam)⁻¹ * eY lam z := rfl

lemma EY_one_val : EY lam 1 =
    (κY lam)⁻¹ * (κY lam)⁻¹ * (((k + 1).factorial : ℕ) : ℂ) := by
  simp only [EY, mul_one, inv_mul_cancel, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, fY_one]
  ring

lemma EY_tau_val : EY lam (τ01 hk) = (κY lam)⁻¹ * (κY lam)⁻¹ * Gc lam (τ01 hk) := by
  simp only [EY, fY_one, fY_apply, Gc, eY_one]
  rw [← Finset.mul_sum]
  ring

lemma cv_sA_one (x : Equiv.Perm (Fin (k + 1)) → ℂ) :
    cv x (sA hk) 1 = (1 / 2 : ℂ) * (x 1 + x (τ01 hk)) := by
  unfold sA uA
  rw [cv_smul_right, cv_add_right, cv_dl_right, cv_dl_right]
  simp [τ01, Equiv.swap_inv]

lemma W_one : Wv hk lam 1 = (1 / 2 : ℂ) * (EY lam 1 + EY lam (τ01 hk)) := by
  unfold Wv
  exact cv_sA_one hk (EY lam)

lemma V_one : Vv hk lam hlam 1 = (κY lam)⁻¹ := by
  unfold Vv
  rw [cv_sA_one, f2_eq]
  simp only [Pi.smul_apply, smul_eq_mul, e2_one]
  rw [e2_val]
  have h1 : ¬ (τ01 hk) 0 = 0 := by
    rw [hτ0]; exact zero_ne_o1 hk
  have h2 : (τ01 hk) 0 = o1 hk := by simp [τ01]
  rw [if_neg h1, if_pos h2, sg_τ01]
  ring

include hk hlam in
lemma cE_val : cE lam = 2 + (k : ℂ) - (k : ℂ) ^ 2 := by
  rw [cE_eq]
  exact (sum_cells lam (fun c => (((lam.val.rowLen c.1 : ℕ) : ℂ) -
    ((lam.val.colLen c.2 : ℕ) : ℂ)))).trans (shape_sum hk lam hlam)

lemma WmV_one : (Wv hk lam - Vv hk lam hlam) 1 = 0 := by
  rw [Pi.sub_apply, W_one hk lam, V_one, EY_one_val, EY_tau_val]
  have hG := Gc_tau hk lam
  rw [cE_val hk lam hlam] at hG
  have hκ := kappa_val hk lam hlam
  have hκ0 := κY_ne lam
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf1 : ((m + 1 + 1).factorial : ℂ) = ((m : ℂ) + 2) * ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hf2 : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((m + 1 - 1).factorial : ℂ) = (m.factorial : ℂ) := by simp
  rw [hf2, hf3] at hκ
  rw [hf1] at hG ⊢
  have hm1 : ((m : ℂ) + 1 + 1) * ((m : ℂ) + 1) ≠ 0 := by
    have a : ((m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (show m + 1 + 1 ≠ 0 by omega)
    have b : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
    exact mul_ne_zero a b
  have hGv : Gc lam (τ01 hk) = (m.factorial : ℂ) * (2 - (m : ℂ) - (m : ℂ) ^ 2) := by
    apply mul_left_cancel₀ hm1
    push_cast at hG
    linear_combination hG
  rw [hGv]
  rw [hκ] at hκ0 ⊢
  field_simp
  ring

lemma W_eq_V : Wv hk lam = Vv hk lam hlam := by
  have h := idem_zero _ (WmV_idem hk lam hlam) (WmV_one hk lam hlam)
  exact sub_eq_zero.mp h

include hlam in
lemma WaW : cv (cv (Wv hk lam) (aS k)) (Wv hk lam) =
    (κY lam / (2 * (k.factorial : ℂ))) • Wv hk lam := by
  rw [W_eq_V hk lam hlam]
  unfold Vv
  calc cv (cv (cv (f2 hk lam hlam) (sA hk)) (aS k)) (cv (f2 hk lam hlam) (sA hk))
      = cv (f2 hk lam hlam) (cv (cv (sA hk) (aS k)) (cv (f2 hk lam hlam) (sA hk))) := by
        simp only [cv_assoc]
    _ = (κY lam / (2 * (k.factorial : ℂ))) •
          cv (f2 hk lam hlam) (cv (f2 hk lam hlam) (cv (f2 hk lam hlam) (sA hk))) := by
        rw [sA_aS hk lam hlam, e2_f2 hk lam hlam, smul_smul, cv_smul_left, cv_smul_right]
        congr 1
        ring
    _ = (κY lam / (2 * (k.factorial : ℂ))) • cv (f2 hk lam hlam) (sA hk) := by
        rw [← cv_assoc (f2 hk lam hlam) (f2 hk lam hlam), f2_idem, ← cv_assoc, f2_idem]

end WeqV

section V0anti

variable {k d : ℕ}

lemma P_mulVec (n : ℕ) (π : Equiv.Perm (Fin n)) (v : (Fin n → Fin d) → ℂ) (y : Fin n → Fin d) :
    (tensorPermutation d n π *ᵥ v) y = v (y ∘ π) := by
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

lemma Ecfg_comp (hkd : k ≤ d) (hk : 1 ≤ k) (τ π' : Equiv.Perm (Fin k)) :
    Ecfg hkd hk τ ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) =
      Ecfg hkd hk (τ * π') := by
  funext i
  refine Fin.cases ?_ (fun c => ?_) i
  · simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero]
    rw [Ecfg_zero, Ecfg_zero]
  · simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply, Ecfg_succ]
    rfl

lemma v0_perm (hkd : k ≤ d) (hk : 1 ≤ k) (π : Equiv.Perm (Fin (k + 1))) (h0 : π 0 = 0) :
    tensorPermutation d (k + 1) π *ᵥ v0f k d = sg π • v0f k d := by
  obtain ⟨⟨p, π'⟩, rfl⟩ : ∃ q, Equiv.Perm.decomposeFin.symm q = π :=
    ⟨Equiv.Perm.decomposeFin π, by simp⟩
  have hp : p = 0 := by
    rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
    exact h0
  subst hp
  have hsg : sg (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) = sgc π' := by
    simp [sg, sgc, Equiv.Perm.decomposeFin.symm_sign]
  rw [hsg]
  funext y
  rw [P_mulVec, Pi.smul_apply, smul_eq_mul]
  have hv := congrFun (v0_eq hkd hk)
  simp only [v0f] at hv ⊢
  rw [hv, hv, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight π')]
  apply Finset.sum_congr rfl
  intro τ _
  have hinj : (y ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) =
      Ecfg hkd hk τ ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π'))) ↔
      y = Ecfg hkd hk τ := by
    constructor
    · intro h
      funext i
      have := congrFun h ((Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')).symm i)
      simpa using this
    · intro h; rw [h]
  have hiff : (y ∘ (Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)), π')) =
      Ecfg hkd hk ((Equiv.mulRight π') τ)) ↔ y = Ecfg hkd hk τ := by
    rw [Equiv.coe_mulRight, ← Ecfg_comp hkd hk τ π']
    exact hinj
  by_cases h : y = Ecfg hkd hk τ
  · rw [if_pos (hiff.mpr h), if_pos h]
    simp only [Equiv.coe_mulRight, sgc, Equiv.Perm.sign_mul]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]

lemma antisym_v0 (hkd : k ≤ d) (hk : 1 ≤ k) :
    antisymOn d (S9 k) *ᵥ v0f k d = v0f k d := by
  rw [← Tm_aS, aS, Tm_smul', Tm, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have e : ∀ π : Equiv.Perm (Fin (k + 1)), (bS k π • tensorPermutation d (k + 1) π) *ᵥ v0f k d =
      (if π 0 = 0 then (1 : ℂ) else 0) • v0f k d := by
    intro π
    rw [Matrix.smul_mulVec]
    by_cases h : π 0 = 0
    · rw [v0_perm hkd hk π h, smul_smul, if_pos h]
      simp only [bS, if_pos h]
      rw [show sg π * sg π = 1 from sgc_mul_self π]
    · simp [bS, h]
  simp_rw [e]
  rw [← Finset.sum_smul, sum_fix0 k, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_smul]

end V0anti

section Ops9

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

lemma Tm_W : Tm d (Wv hk lam) = isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
  unfold Wv
  rw [Tm_cv, ← iso_eq, Tm_sA]

include hlam in
lemma Q_anti_Q : (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *
    antisymOn d (S9 k) * (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) =
      (κY lam / (2 * (k.factorial : ℂ))) •
        (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) := by
  rw [← Tm_W, ← Tm_aS, ← Tm_cv, ← Tm_cv, WaW hk lam hlam, Tm_smul']

lemma sym_comm : symPair d (0 : Fin (k + 1)) (o1 hk) * isotypicProjector lam =
    isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
  rw [symPair_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, iso_comm]

lemma sym_idem : symPair d (0 : Fin (k + 1)) (o1 hk) * symPair d (0 : Fin (k + 1)) (o1 hk) =
    symPair d (0 : Fin (k + 1)) (o1 hk) := by
  rw [← Tm_sA, ← Tm_cv, sA_idem]

lemma sym_herm : (symPair d (0 : Fin (k + 1)) (o1 hk))ᴴ = symPair d (0 : Fin (k + 1)) (o1 hk) := by
  rw [symPair_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    T_herm, Equiv.swap_inv]
  congr 1
  simp

include hk hlam in
lemma c9_val : κY lam / (2 * (k.factorial : ℂ)) = ((((k : ℝ) + 1) / (2 * k) : ℝ) : ℂ) := by
  rw [kappa_val hk lam hlam]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf2 : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((m + 1 - 1).factorial : ℂ) = (m.factorial : ℂ) := by simp
  rw [hf2, hf3]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  push_cast
  field_simp
  try ring

include hlam in
/-- the core of Lemma 9 (ii) -/
lemma trace_anti_core (ρ : Op (k + 1) d) (hH : ρᴴ = ρ)
    (hiso : isotypicProjector lam * ρ * isotypicProjector lam = ρ)
    (hs : symPair d (0 : Fin (k + 1)) (o1 hk) * ρ = ρ) :
    (antisymOn d (S9 k) * ρ).trace =
      (κY lam / (2 * (k.factorial : ℂ))) * ρ.trace := by
  have hρs : ρ * symPair d (0 : Fin (k + 1)) (o1 hk) = ρ := by
    have := congrArg Matrix.conjTranspose hs
    rw [Matrix.conjTranspose_mul, hH, sym_herm] at this
    exact this
  obtain ⟨Q, hQ⟩ : ∃ Q : Op (k + 1) d,
      Q = isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := ⟨_, rfl⟩
  have hQρQ : Q * ρ * Q = ρ := by
    rw [hQ]
    calc isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) * ρ *
          (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk))
        = isotypicProjector lam * (symPair d (0 : Fin (k + 1)) (o1 hk) * ρ) *
            isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hs, hiso, hρs]
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) *
          (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk))
        = isotypicProjector lam * (symPair d (0 : Fin (k + 1)) (o1 hk) * isotypicProjector lam) *
            symPair d (0 : Fin (k + 1)) (o1 hk) := by simp only [Matrix.mul_assoc]
      _ = isotypicProjector lam * (isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk)) *
            symPair d (0 : Fin (k + 1)) (o1 hk) := by rw [sym_comm]
      _ = (isotypicProjector lam * isotypicProjector lam) *
            (symPair d (0 : Fin (k + 1)) (o1 hk) * symPair d (0 : Fin (k + 1)) (o1 hk)) := by
          simp only [Matrix.mul_assoc]
      _ = isotypicProjector lam * symPair d (0 : Fin (k + 1)) (o1 hk) := by
          rw [iso_idem, sym_idem]
  have hcore : Q * antisymOn d (S9 k) * Q = (κY lam / (2 * (k.factorial : ℂ))) • Q := by
    rw [hQ]
    exact Q_anti_Q hk lam hlam
  calc (antisymOn d (S9 k) * ρ).trace
      = (antisymOn d (S9 k) * (Q * ρ * Q)).trace := by rw [hQρQ]
    _ = (Q * antisymOn d (S9 k) * Q * ρ).trace := by
        rw [show antisymOn d (S9 k) * (Q * ρ * Q) = (antisymOn d (S9 k) * Q * ρ) * Q by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (κY lam / (2 * (k.factorial : ℂ))) * (Q * ρ).trace := by
        rw [hcore, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (κY lam / (2 * (k.factorial : ℂ))) * ρ.trace := by
        congr 1
        calc (Q * ρ).trace = (Q * (Q * ρ * Q)).trace := by rw [hQρQ]
          _ = ((Q * Q) * ρ * Q).trace := by simp only [Matrix.mul_assoc]
          _ = (Q * ρ * Q).trace := by rw [hQQ]
          _ = ρ.trace := by rw [hQρQ]

end Ops9

section Final9

lemma proj_herm' {κ : Type} [Fintype κ] (v : κ → ℂ) : (proj v)ᴴ = proj v := by
  ext a b
  simp [proj, Matrix.conjTranspose_apply, mul_comm]

lemma conj_proj {κ : Type} [Fintype κ] (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    A * proj v * Aᴴ = proj (A *ᵥ v) := by
  ext a b
  simp only [proj, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma mul_proj_fix {κ : Type} [Fintype κ] (A : Matrix κ κ ℂ) (v : κ → ℂ) (h : A *ᵥ v = v) :
    A * proj v = proj v := by
  ext a b
  have ha := congrFun h a
  simp only [Matrix.mulVec, dotProduct] at ha
  simp only [proj, Matrix.mul_apply, Matrix.of_apply]
  rw [← ha, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma trace_proj {κ : Type} [Fintype κ] (v : κ → ℂ) :
    (proj v).trace = ((∑ x, Complex.normSq (v x) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [← Complex.mul_conj]
  rfl

variable {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
  (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1)

include hlam in
lemma EY_e2 : cv (EY lam) (e2 hk lam hlam) = e2 hk lam hlam := by
  rw [e2_f2, cv_smul_right, EY_f2]

include hlam in
lemma iso_sv0 (hkd : k ≤ d) :
    isotypicProjector lam *ᵥ (symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d) =
      symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d := by
  have h1 : symPair d (0 : Fin (k + 1)) (o1 hk) * antisymOn d (S9 k) =
      (1 / (2 * (k.factorial : ℂ))) • Tm d (e2 hk lam hlam) := by
    rw [← Tm_sA, ← Tm_aS, ← Tm_cv, sA_aS hk lam hlam, Tm_smul']
  have h2 : isotypicProjector lam * Tm d (e2 hk lam hlam) = Tm d (e2 hk lam hlam) := by
    rw [iso_eq, ← Tm_cv, EY_e2 hk lam hlam]
  have h3 : isotypicProjector lam * (symPair d (0 : Fin (k + 1)) (o1 hk) * antisymOn d (S9 k)) =
      symPair d (0 : Fin (k + 1)) (o1 hk) * antisymOn d (S9 k) := by
    rw [h1, Matrix.mul_smul, h2]
  calc isotypicProjector lam *ᵥ (symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d)
      = isotypicProjector lam *ᵥ (symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ
          (antisymOn d (S9 k) *ᵥ v0f k d)) := by rw [antisym_v0 hkd hk]
    _ = (isotypicProjector lam * (symPair d (0 : Fin (k + 1)) (o1 hk) * antisymOn d (S9 k))) *ᵥ
          v0f k d := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (symPair d (0 : Fin (k + 1)) (o1 hk) * antisymOn d (S9 k)) *ᵥ v0f k d := by rw [h3]
    _ = symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ (antisymOn d (S9 k) *ᵥ v0f k d) := by
          rw [Matrix.mulVec_mulVec]
    _ = symPair d (0 : Fin (k + 1)) (o1 hk) *ᵥ v0f k d := by rw [antisym_v0 hkd hk]

end Final9

end

end W76

open W76 in
theorem solution {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
    (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1) :
    let v0 : Vec (k + 1) d := fun x => if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0
    let r0 : Fin (k + 1) := 0
    let r1 : Fin (k + 1) := ⟨1, by omega⟩
    let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i => 1 ≤ i.val
    (∀ ω : Vec (k + 1) d, (∃ c : ℂ, ω = c • (symPair d r0 r1 *ᵥ v0)) →
      ∑ x, Complex.normSq (ω x) = 1 →
      (antisymOn d S * proj ω).trace.re = ((k : ℝ) + 1) / (2 * k)) ∧
    (∀ ρ : Op (k + 1) d, ρ.PosSemidef → isotypicProjector lam * ρ * isotypicProjector lam = ρ →
      symPair d r0 r1 * ρ = ρ →
      (antisymOn d S * ρ).trace.re = (((k : ℝ) + 1) / (2 * k)) * ρ.trace.re) := by
  intro v0 r0 r1 S
  have hkd : k ≤ d := by
    have h1 := lam.property.2
    rw [shape_colLen0 hk lam hlam] at h1
    exact h1
  have hcore : ∀ ρ : Op (k + 1) d, ρᴴ = ρ →
      isotypicProjector lam * ρ * isotypicProjector lam = ρ →
      symPair d r0 r1 * ρ = ρ →
      (antisymOn d S * ρ).trace = ((((k : ℝ) + 1) / (2 * k) : ℝ) : ℂ) * ρ.trace := by
    intro ρ hH hiso hs
    rw [← c9_val hk lam hlam]
    exact trace_anti_core hk lam hlam ρ hH hiso hs
  refine ⟨?_, ?_⟩
  · rintro ω ⟨c, rfl⟩ hnorm
    have hsw : symPair d r0 r1 *ᵥ (symPair d r0 r1 *ᵥ v0) = symPair d r0 r1 *ᵥ v0 := by
      rw [Matrix.mulVec_mulVec,
        show symPair d r0 r1 * symPair d r0 r1 = symPair d r0 r1 from sym_idem hk]
    have hPw : isotypicProjector lam *ᵥ (symPair d r0 r1 *ᵥ v0) = symPair d r0 r1 *ᵥ v0 :=
      iso_sv0 hk lam hlam hkd
    have hω1 : symPair d r0 r1 *ᵥ (c • (symPair d r0 r1 *ᵥ v0)) = c • (symPair d r0 r1 *ᵥ v0) := by
      rw [Matrix.mulVec_smul, hsw]
    have hω2 : isotypicProjector lam *ᵥ (c • (symPair d r0 r1 *ᵥ v0)) =
        c • (symPair d r0 r1 *ᵥ v0) := by
      rw [Matrix.mulVec_smul, hPw]
    have hiso : isotypicProjector lam * proj (c • (symPair d r0 r1 *ᵥ v0)) *
        isotypicProjector lam = proj (c • (symPair d r0 r1 *ᵥ v0)) := by
      conv_lhs => rw [show isotypicProjector lam * proj (c • (symPair d r0 r1 *ᵥ v0)) *
          isotypicProjector lam = isotypicProjector lam * proj (c • (symPair d r0 r1 *ᵥ v0)) *
          (isotypicProjector lam)ᴴ by rw [iso_herm]]
      rw [conj_proj, hω2]
    have hs : symPair d r0 r1 * proj (c • (symPair d r0 r1 *ᵥ v0)) =
        proj (c • (symPair d r0 r1 *ᵥ v0)) := mul_proj_fix _ _ hω1
    rw [hcore _ (proj_herm' _) hiso hs, trace_proj, hnorm, Complex.ofReal_one, mul_one,
      Complex.ofReal_re]
  · intro ρ hρ hiso hs
    rw [hcore ρ hρ.1 hiso hs, Complex.re_ofReal_mul]

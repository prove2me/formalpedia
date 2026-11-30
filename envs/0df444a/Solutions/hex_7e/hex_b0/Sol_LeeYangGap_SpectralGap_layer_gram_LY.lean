-- Prove2me | solution 1 for LeeYangGap.SpectralGap.layer_gram_LY
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:15:35.767758+00:00
-- url     : https://prove2.me/submissions/d7c49322-f694-40cd-b934-0f57409f3391

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_1b.hex_60.Thm_LeeYangGap_SpectralGap_bond_exp_LY
import Theorems.hex_10.hex_1e.Thm_LeeYangGap_SpectralGap_bond_basic
import Theorems.hex_9f.hex_23.Thm_LeeYangGap_SpectralGap_asano_product
import Theorems.hex_44.hex_03.Thm_LeeYangGap_SpectralGap_hurwitz_limit
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace GRAMaux

/-- generating polynomial of a diagonal weight -/
theorem genPoly_diagWeight {n : ℕ} (y z w : Fin n → ℂ) :
    genPoly (diagWeight y) z w = ∏ i, (1 + y i * z i * w i) := by
  unfold genPoly diagWeight
  have h1 : ∀ x : Config n, ∑ x' : Config n,
      Matrix.diagonal (fun x => ∏ i, y i ^ (x i).val) x x' * (∏ i, z i ^ (x i).val) *
        ∏ i, w i ^ (x' i).val
      = ∏ i, (y i ^ (x i).val * z i ^ (x i).val * w i ^ (x i).val) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp [Matrix.diagonal_apply_eq, Finset.prod_mul_distrib]
    · intro b _ hb
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (a : Fin 2) => y i ^ a.val * z i ^ a.val * w i ^ a.val)]
  congr 1; funext i; simp [Fin.sum_univ_two]

theorem diagWeight_LY {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ ≤ 1) : IsLY (diagWeight y) := by
  intro z w hz hw
  rw [genPoly_diagWeight]
  rw [Finset.prod_ne_zero_iff]
  intro i _ h
  have h2 : y i * z i * w i = -1 := by linear_combination h
  have h3 : ‖y i * z i * w i‖ < 1 := by
    rw [norm_mul, norm_mul]
    have := hy i; have := hz i; have := hw i
    calc ‖y i‖ * ‖z i‖ * ‖w i‖ ≤ 1 * ‖z i‖ * ‖w i‖ := by gcongr
      _ = ‖z i‖ * ‖w i‖ := by ring
      _ < 1 := by nlinarith [norm_nonneg (z i), norm_nonneg (w i)]
  rw [h2] at h3; simp at h3

theorem diagWeight_one {n : ℕ} : diagWeight (fun _ : Fin n => (1 : ℂ)) = 1 := by
  unfold diagWeight; simp

/-- perturbed bond factor -/
def Eb {n : ℕ} (τ s : ℝ) (b : Bond n) : QOp n :=
  mexp ((-τ : ℂ) • bondHamiltonian b) + ((1 - s : ℝ) : ℂ) • bondParityProj b

def Dw {n : ℕ} (s : ℝ) : QOp n := diagWeight (fun _ : Fin n => (s : ℂ))

def Qs {n : ℕ} (τ s : ℝ) (B : System n) : QOp n :=
  B.foldl (fun C b => Eb τ s b * Dw s * C * Dw s * Eb τ s b) (Dw s)

theorem Qs_LY {n : ℕ} (τ s : ℝ) (hτ : 0 ≤ τ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (B : System n) (C : QOp n), IsLeeYang B → IsLY C →
      IsLY (B.foldl (fun C b => Eb τ s b * Dw s * C * Dw s * Eb τ s b) C) := by
  have hsn : ∀ i : Fin n, ‖(fun _ : Fin n => (s : ℂ)) i‖ < 1 := by
    intro i; simp [abs_of_pos hs0, hs1]
  intro B
  induction B with
  | nil => intro C _ hC; simpa using hC
  | cons b rest ih =>
    intro C hB hC
    rw [List.foldl_cons]
    apply ih
    · intro b' hb'; exact hB b' (List.mem_cons_of_mem _ hb')
    · have hE : IsLY (Eb τ s b) := by
        unfold Eb
        exact bond_exp_LY b (hB b List.mem_cons_self) τ (1 - s) hτ (by linarith)
      have h1 : IsLY (C * Dw s * Eb τ s b) := asano_product C (Eb τ s b) hC hE _ hsn
      have h2 := asano_product (Eb τ s b) (C * Dw s * Eb τ s b) hE h1 _ hsn
      unfold Dw at h2 ⊢
      simpa [mul_assoc] using h2

theorem Qs_cont {n : ℕ} (τ : ℝ) :
    ∀ (B : System n) (C : ℝ → QOp n), Continuous C →
      Continuous (fun s : ℝ => B.foldl (fun C b => Eb τ s b * Dw s * C * Dw s * Eb τ s b) (C s)) := by
  have hD : Continuous (fun s : ℝ => (Dw s : QOp n)) := by
    unfold Dw diagWeight
    apply Continuous.matrix_diagonal
    apply continuous_pi; intro x
    fun_prop
  have hE : ∀ b : Bond n, Continuous (fun s : ℝ => Eb τ s b) := by
    intro b; unfold Eb
    apply Continuous.add continuous_const
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const
  intro B
  induction B with
  | nil => intro C hC; simpa using hC
  | cons b rest ih =>
    intro C hC
    simp only [List.foldl_cons]
    apply ih (fun s => Eb τ s b * Dw s * C s * Dw s * Eb τ s b)
    exact ((((hE b).mul hD).mul hC).mul hD).mul (hE b)

theorem foldl_sandwich {n : ℕ} (E : Bond n → QOp n) (hE : ∀ b, (E b)ᴴ = E b) :
    ∀ (B : System n) (C : QOp n),
      B.foldl (fun C b => E b * C * E b) C = ((B.map E).prod)ᴴ * C * (B.map E).prod := by
  intro B
  induction B with
  | nil => intro C; simp
  | cons b rest ih =>
    intro C
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, hE]
    simp [mul_assoc]

theorem genPoly_zero {n : ℕ} (K : QOp n) :
    genPoly K (fun _ => 0) (fun _ => 0) = K (fun _ => 0) (fun _ => 0) := by
  have hp : ∀ x : Config n, (∏ i, ((fun _ : Fin n => (0 : ℂ)) i) ^ (x i).val) =
      if x = (fun _ => 0) then 1 else 0 := by
    intro x
    split_ifs with h
    · subst h; simp
    · have : ∃ i, x i ≠ 0 := by
        by_contra hc; push Not at hc; exact h (funext hc)
      obtain ⟨i, hi⟩ := this
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have : (x i).val ≠ 0 := by
        intro h0; apply hi; exact Fin.ext h0
      simp [zero_pow this]
  unfold genPoly
  simp_rw [hp]
  simp

end GRAMaux

open GRAMaux in
theorem solution {n : ℕ} (B : System n) (hLY : IsLeeYang B) (ε : ℝ) (hε : 0 ≤ ε) :
    IsLY ((layerL B ε)ᴴ * layerL B ε) := by
  set τ : ℝ := ε / 2 with hτdef
  have hτ : 0 ≤ τ := by positivity
  set E : Bond n → QOp n := fun b => mexp ((-τ : ℂ) • bondHamiltonian b) with hEdef
  have hEH : ∀ b, (E b)ᴴ = E b := by
    intro b
    simp only [hEdef, mexp]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (bond_basic b).1.eq]
    congr 2
    simp
  have hL : layerL B ε = (B.map E).prod := by
    unfold layerL
    congr 1
    apply List.map_congr_left
    intro b _
    simp only [hEdef, hτdef]
    congr 2
    push_cast; ring
  have hQ1 : Qs τ 1 B = (layerL B ε)ᴴ * layerL B ε := by
    have hE1 : ∀ b, Eb τ 1 b = E b := by intro b; simp [Eb, hEdef]
    have hD1 : (Dw 1 : QOp n) = 1 := by unfold Dw; simpa using diagWeight_one
    unfold Qs
    simp only [hE1, hD1, mul_one]
    rw [foldl_sandwich E hEH, hL]; simp
  intro z0 w0 hz0 hw0
  -- radius
  obtain ⟨r, hr0, hr1, hrz⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖z0 i‖ ≤ r ∧ ‖w0 i‖ ≤ r := by
    let m : NNReal := Finset.univ.sup (fun i => max ‖z0 i‖₊ ‖w0 i‖₊)
    have hm : m < 1 := by
      apply (Finset.sup_lt_iff (by simp)).2
      intro i _
      apply max_lt
      · exact_mod_cast hz0 i
      · exact_mod_cast hw0 i
    refine ⟨max (m : ℝ) (1/2), by positivity, max_lt (by exact_mod_cast hm) (by norm_num), ?_⟩
    intro i
    have hi : max ‖z0 i‖₊ ‖w0 i‖₊ ≤ m := Finset.le_sup (f := fun i => max ‖z0 i‖₊ ‖w0 i‖₊) (Finset.mem_univ i)
    constructor
    · refine le_trans ?_ (le_max_left _ _)
      exact_mod_cast le_trans (le_max_left _ _) hi
    · refine le_trans ?_ (le_max_left _ _)
      exact_mod_cast le_trans (le_max_right _ _) hi
  let F : ℝ → ℂ → ℂ := fun s c => genPoly (Qs τ s B) (fun i => c * z0 i) (fun i => c * w0 i)
  have hQc : Continuous (fun s : ℝ => Qs τ s B) := by
    unfold Qs
    exact Qs_cont τ B (fun s => Dw s) (by
      unfold Dw diagWeight
      apply Continuous.matrix_diagonal
      apply continuous_pi; intro x
      fun_prop)
  have hcont : Continuous (fun p : ℝ × ℂ => F p.1 p.2) := by
    simp only [F, genPoly]
    apply continuous_finsetSum; intro x _
    apply continuous_finsetSum; intro x' _
    have := (hQc.comp (continuous_fst (X := ℝ) (Y := ℂ))).matrix_elem x x'
    exact (this.mul (by fun_prop)).mul (by fun_prop)
  have hdiff : ∀ s : ℝ, Differentiable ℂ (F s) := by
    intro s
    simp only [F, genPoly]
    fun_prop
  have hne : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℂ, ‖c‖ < 1 / r → F s c ≠ 0 := by
    intro s hs c hc
    have hLYs := Qs_LY τ s hτ hs.1 hs.2 B (Dw s) hLY (diagWeight_LY _ (by
      intro i; simp [abs_of_pos hs.1, hs.2.le]))
    have hcr : ‖c‖ * r < 1 := by
      rw [lt_div_iff₀ hr0] at hc; exact hc
    apply hLYs
    · intro i; rw [norm_mul]
      calc ‖c‖ * ‖z0 i‖ ≤ ‖c‖ * r := by gcongr; exact (hrz i).1
        _ < 1 := hcr
    · intro i; rw [norm_mul]
      calc ‖c‖ * ‖w0 i‖ ≤ ‖c‖ * r := by gcongr; exact (hrz i).2
        _ < 1 := hcr
  have h0 : F 1 0 ≠ 0 := by
    simp only [F, zero_mul]
    rw [genPoly_zero, hQ1]
    -- (LᴴL)_{00} ≠ 0
    set L := layerL B ε
    have hU : IsUnit L := by
      rw [hL]; apply List.prod_isUnit
      intro m hm
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hm
      exact Matrix.isUnit_exp _
    obtain ⟨L', hL'⟩ : ∃ L' : QOp n, L' * L = 1 := by
      obtain ⟨u, hu⟩ := hU
      exact ⟨(u⁻¹ : (QOp n)ˣ), by rw [← hu]; simp⟩
    have hcol : ∃ j, L j (fun _ => 0) ≠ 0 := by
      by_contra hc; push Not at hc
      have := congrFun (congrFun hL' (fun _ => 0)) (fun _ => 0)
      rw [Matrix.mul_apply] at this
      simp [hc] at this
    obtain ⟨j, hj⟩ := hcol
    intro h
    rw [Matrix.mul_apply] at h
    have hre := congrArg Complex.re h
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm : ∀ k, (star (L k (fun _ => 0)) * L k (fun _ => 0)).re =
        Complex.normSq (L k (fun _ => 0)) := by
      intro k; simp [Complex.normSq_apply]
    simp_rw [hterm] at hre
    have hpos : 0 < ∑ k, Complex.normSq (L k (fun _ => 0)) :=
      lt_of_lt_of_le (Complex.normSq_pos.2 hj)
        (Finset.single_le_sum (f := fun k => Complex.normSq (L k (fun _ => 0)))
          (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j))
    linarith
  have hR : ‖(1 : ℂ)‖ < 1 / r := by
    rw [norm_one, lt_div_iff₀ hr0]; linarith
  have := hurwitz_limit F (1 / r) hcont hdiff hne h0 1 hR
  simp only [F, one_mul, hQ1] at this
  exact this

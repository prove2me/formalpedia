-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lepskii_estimate_loglog
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:49:10.01313+00:00
-- url     : https://prove2.me/submissions/331cff3e-7a68-4230-9869-bccab65a0b89

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
import Definitions.hex_b2.hex_b5.Def_TroppMatrixConcentration_spectral
import Theorems.hex_55.hex_9b.Thm_TroppMatrixConcentration_hermitian_bernstein
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA
open MITMSynthesis
namespace LEP
@[simp] theorem bind_val {α β : Type} (x : Timed α) (f : α → Timed β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem bind_cost {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] theorem pure_val {α : Type} (a : α) : (pure a : Timed α).val = a := rfl
@[simp] theorem pure_cost {α : Type} (a : α) : (pure a : Timed α).cost = 0 := rfl
@[simp] theorem op_val {α : Type} (a : α) : (op a).val = a := rfl
@[simp] theorem op_cost {α : Type} (a : α) : (op a).cost = 1 := rfl
@[simp] theorem tab_val {ι α : Type} [Fintype ι] (f : ι → Timed α) : (tab f).val = fun i => (f i).val := rfl
@[simp] theorem tab_cost {ι α : Type} [Fintype ι] (f : ι → Timed α) : (tab f).cost = ∑ i, ((f i).cost + 1) := rfl
@[simp] theorem sumC_val {ι β : Type} [Fintype ι] [AddCommMonoid β] (f : ι → Timed β) :
    (sumC f).val = ∑ i, (f i).val := rfl
@[simp] theorem sumC_cost {ι β : Type} [Fintype ι] [AddCommMonoid β] (f : ι → Timed β) :
    (sumC f).cost = ∑ i, ((f i).cost + 1) := rfl
@[simp] theorem allC_val {ι : Type} [Fintype ι] (f : ι → Timed Bool) :
    (allC f).val = decide (∀ i, (f i).val = true) := rfl
@[simp] theorem allC_cost {ι : Type} [Fintype ι] (f : ι → Timed Bool) :
    (allC f).cost = ∑ i, ((f i).cost + 1) := rfl
theorem ite_val {α : Type} (c : Prop) [Decidable c] (x y : Timed α) :
    (if c then x else y).val = if c then x.val else y.val := by split_ifs <;> rfl
@[simp] theorem matSubC_val {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    (matSubC A B).val = A - B := rfl
@[simp] theorem smulMatC_val {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    (smulMatC c A).val = c • A := rfl
end LEP
open LEP
noncomputable def lepXhT (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) (i : Fin (I + 1)) : Timed (Matrix (Fin d) (Fin d) ℂ) := do
    let b ← op ((2 : ℝ) ^ (i : ℕ) * βmin2)
    let μ ← op (Real.sqrt (M * b / L))
    let Y ← tab fun m : Fin M => do
      let idx ← op ((i : ℕ) * M + (m : ℕ))
      funCalcC ch (clip μ) (X idx)
    let S ← tab fun a => tab fun b => sumC fun m : Fin M => op (Y m a b)
    smulMatC ((M : ℂ)⁻¹) S
noncomputable def lepOkT (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (Xhat : Fin (I + 1) → Matrix (Fin d) (Fin d) ℂ) (i0 : Fin (I + 1)) : Timed Bool :=
  allC fun i : Fin (I + 1) =>
    if i0 < i then do
      let D ← matSubC (Xhat i0) (Xhat i)
      let nrm ← opNormC ch D
      let t ← op (8 * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M))
      op (decide (nrm ≤ t))
    else pure true
theorem lepskii_eq (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    lepskii ch d M βmin2 βmax2 δ X = (do
      let I ← op (lepskiiI βmin2 βmax2)
      let L ← op (Real.log (4 * d * I / δ))
      let Xhat ← tab (lepXhT ch d M βmin2 L I X)
      let ok ← tab (lepOkT ch d M βmin2 L I Xhat)
      let i0 ← findFirstC ok
      pure (Xhat i0)) := rfl
theorem lepXhT_val (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) (i : Fin (I + 1)) :
    (lepXhT ch d M βmin2 L I X i).val = (M : ℂ)⁻¹ • ∑ m : Fin M,
      (funCalcC ch (clip (Real.sqrt (M * ((2 : ℝ) ^ (i : ℕ) * βmin2) / L))) (X ((i : ℕ) * M + (m : ℕ)))).val := by
  ext a b
  change (M : ℂ)⁻¹ * (∑ m : Fin M, (funCalcC ch (clip (Real.sqrt (M * ((2 : ℝ) ^ (i : ℕ) * βmin2) / L)))
    (X ((i : ℕ) * M + (m : ℕ)))).val a b) = _
  simp [Matrix.sum_apply]
theorem lepOkT_val (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (Xhat : Fin (I + 1) → Matrix (Fin d) (Fin d) ℂ) (i0 : Fin (I + 1)) :
    (lepOkT ch d M βmin2 L I Xhat i0).val = true ↔ ∀ i : Fin (I + 1), i0 < i →
      (opNormC ch (Xhat i0 - Xhat i)).val ≤ 8 * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) := by
  unfold lepOkT
  simp only [allC_val, decide_eq_true_eq]
  apply forall_congr'; intro i
  by_cases h : i0 < i
  · rw [if_pos h]
    simp only [bind_val, op_val, matSubC_val, h, true_implies]
    exact decide_eq_true_iff
  · rw [if_neg h]
    simp [h]
theorem lepskii_val (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    (lepskii ch d M βmin2 βmax2 δ X).val =
      (lepXhT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2) X
        (findFirstC (fun i0 => (lepOkT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ))
          (lepskiiI βmin2 βmax2) (fun i => (lepXhT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2) X i).val) i0).val)).val).val := by
  rw [lepskii_eq]; rfl
namespace LEP
theorem foldC_cost {α β : Type} (F : β → α → Timed β) (hF : ∀ b a, (F b a).cost = 1) :
    ∀ (l : List α) (b : β), (foldC F l b).cost = 2 * l.length := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons a as ih =>
    intro b
    show (F b a).cost + (1 + (foldC F as (F b a).val).cost) = _
    rw [hF, ih]; simp; ring
theorem foldC_some {N : ℕ} (F : Option (Fin (N + 1)) → Fin (N + 1) → Timed (Option (Fin (N + 1))))
    (h1 : ∀ j i, (F (some j) i).val = some j) :
    ∀ (l : List (Fin (N + 1))) (j : Fin (N + 1)), (foldC F l (some j)).val = some j := by
  intro l
  induction l with
  | nil => intro j; rfl
  | cons a as ih =>
    intro j
    show (foldC F as (F (some j) a).val).val = _
    rw [h1, ih]
theorem foldC_none {N : ℕ} (ok : Fin (N + 1) → Bool)
    (F : Option (Fin (N + 1)) → Fin (N + 1) → Timed (Option (Fin (N + 1))))
    (h1 : ∀ j i, (F (some j) i).val = some j)
    (h2 : ∀ i, (F none i).val = if ok i then some i else none) :
    ∀ (l : List (Fin (N + 1))), (foldC F l none).val = l.find? ok := by
  intro l
  induction l with
  | nil => rfl
  | cons a as ih =>
    show (foldC F as (F none a).val).val = _
    rw [h2]
    by_cases h : ok a = true
    · rw [if_pos h, foldC_some F h1, List.find?_cons_of_pos h]
    · rw [if_neg h, ih, List.find?_cons_of_neg (by simpa using h)]
theorem findFirstC_val {N : ℕ} (ok : Fin (N + 1) → Bool) :
    (findFirstC ok).val = ((List.finRange (N + 1)).find? ok).getD 0 := by
  show ((foldC _ (List.finRange (N + 1)) none).val).getD 0 = _
  rw [foldC_none ok _ (fun _ _ => rfl) (fun _ => rfl)]
theorem findFirstC_cost {N : ℕ} (ok : Fin (N + 1) → Bool) :
    (findFirstC ok).cost = 2 * (N + 1) + 1 := by
  show (foldC _ (List.finRange (N + 1)) none).cost + 1 = _
  rw [foldC_cost _ (fun _ _ => rfl)]; simp
theorem findFirstC_spec {N : ℕ} (ok : Fin (N + 1) → Bool) (i : Fin (N + 1)) (hi : ok i = true) :
    ok (findFirstC ok).val = true ∧ (findFirstC ok).val ≤ i := by
  rw [findFirstC_val]
  have hex : ∃ j ∈ List.finRange (N + 1), ok j = true := ⟨i, List.mem_finRange i, hi⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hj]
  simp only [Option.getD_some]
  rw [List.find?_eq_some_iff_getElem] at hj
  obtain ⟨hokj, k, hk, hkj, hbefore⟩ := hj
  refine ⟨hokj, ?_⟩
  by_contra hlt
  push Not at hlt
  have hk' : k = (j : ℕ) := by
    rw [List.getElem_finRange] at hkj
    rw [← hkj]; simp
  have := hbefore (i : ℕ) (by rw [hk']; exact hlt)
  simp [List.getElem_finRange] at this
  exact absurd hi (by simpa using this)
theorem opNormC_cost (ch : SpectralChooser) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (opNormC ch A).cost = d ^ 3 + 1 + 2 * d := by
  show d ^ 3 + 1 + (foldC _ (List.finRange d) _).cost = _
  rw [foldC_cost _ (fun _ _ => rfl)]; simp
theorem funCalcC_cost (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).cost = 3 * d ^ 3 + 5 * d ^ 2 + 5 * d + 1 := by
  simp [funCalcC, eighC, conjTransposeC, matMulC, Finset.sum_const, bind]
  ring
theorem lepXhT_cost (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) (i : Fin (I + 1)) :
    (lepXhT ch d M βmin2 L I X i).cost =
      2 + M * (3 * d ^ 3 + 5 * d ^ 2 + 5 * d + 3) + d * (d * (2 * M + 1) + 1) + d * (2 * d + 1) := by
  simp [lepXhT, bind, funCalcC_cost, smulMatC, Finset.sum_const]
  ring
theorem matSubC_cost {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (matSubC A B).cost = d * (2 * d + 1) := by
  simp [matSubC, Finset.sum_const]; ring_nf; simp
theorem lepOkT_cost_le (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (Xhat : Fin (I + 1) → Matrix (Fin d) (Fin d) ℂ) (i0 : Fin (I + 1)) :
    (lepOkT ch d M βmin2 L I Xhat i0).cost ≤ (I + 1) * (d ^ 3 + 2 * d ^ 2 + 3 * d + 5) := by
  unfold lepOkT
  rw [allC_cost]
  calc ∑ i : Fin (I + 1), ((if i0 < i then (do
      let D ← matSubC (Xhat i0) (Xhat i)
      let nrm ← opNormC ch D
      let t ← op (8 * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M))
      op (decide (nrm ≤ t))) else pure true).cost + 1)
      ≤ ∑ _i : Fin (I + 1), (d ^ 3 + 2 * d ^ 2 + 3 * d + 5) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i0 < i
        · rw [if_pos h]
          show (matSubC (Xhat i0) (Xhat i)).cost + ((opNormC ch (matSubC (Xhat i0) (Xhat i)).val).cost + (1 + 1)) + 1 ≤ _
          rw [opNormC_cost, matSubC_cost]
          nlinarith
        · rw [if_neg h]
          simp [pure]
    _ = _ := by simp
end LEP
open LEP
theorem lepskii_cost_eq (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    (lepskii ch d M βmin2 βmax2 δ X).cost =
      1 + (1 + ((tab (lepXhT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2) X)).cost
        + ((tab (lepOkT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2)
              (fun i => (lepXhT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2) X i).val))).cost
        + ((findFirstC (fun i0 => (lepOkT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ))
          (lepskiiI βmin2 βmax2) (fun i => (lepXhT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2) X i).val) i0).val)).cost + 0)))) := by
  rw [lepskii_eq]; rfl
theorem lepskii_cost_le (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) (hd : 1 ≤ d) (hM : 1 ≤ M) :
    (lepskii ch d M βmin2 βmax2 δ X).cost ≤ 50 * (lepskiiI βmin2 βmax2 + 1) ^ 2 * M * d ^ 3 := by
  rw [lepskii_cost_eq, tab_cost, tab_cost, findFirstC_cost]
  set I := lepskiiI βmin2 βmax2
  set L := Real.log (4 * d * I / δ)
  set n := I + 1 with hn
  have hD1 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  have hD2 : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right hd (by norm_num)
  have hD3 : d ≤ d ^ 3 := by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 3 by norm_num)
  have hn1 : 1 ≤ n := by omega
  have hA : ∑ i : Fin (I + 1), ((lepXhT ch d M βmin2 L I X i).cost + 1) ≤ n * (26 * M * d ^ 3) := by
    calc _ ≤ ∑ _i : Fin (I + 1), 26 * M * d ^ 3 := by
          apply Finset.sum_le_sum; intro i _
          rw [lepXhT_cost]
          have h1 : M * d ^ 2 ≤ M * d ^ 3 := Nat.mul_le_mul_left _ hD2
          have h2 : M * d ≤ M * d ^ 3 := Nat.mul_le_mul_left _ hD3
          have h3 : M ≤ M * d ^ 3 := by nlinarith
          have h4 : d ^ 3 ≤ M * d ^ 3 := by nlinarith
          have e1 : d * (d * (2 * M + 1) + 1) = 2 * (M * d ^ 2) + d ^ 2 + d := by ring
          have e2 : d * (2 * d + 1) = 2 * d ^ 2 + d := by ring
          rw [e1, e2]
          nlinarith
      _ = _ := by simp [hn]
  have hB : ∑ i0 : Fin (I + 1), ((lepOkT ch d M βmin2 L I
      (fun i => (lepXhT ch d M βmin2 L I X i).val) i0).cost + 1) ≤ n * (n * (12 * d ^ 3)) := by
    calc _ ≤ ∑ _i : Fin (I + 1), n * (12 * d ^ 3) := by
          apply Finset.sum_le_sum; intro i0 _
          have := lepOkT_cost_le ch d M βmin2 L I (fun i => (lepXhT ch d M βmin2 L I X i).val) i0
          have h5 : (I + 1) * (d ^ 3 + 2 * d ^ 2 + 3 * d + 5) + 1 ≤ n * (12 * d ^ 3) := by
            have : d ^ 3 + 2 * d ^ 2 + 3 * d + 5 ≤ 11 * d ^ 3 := by omega
            rw [hn]
            nlinarith
          omega
      _ = _ := by simp [hn]
  have hnM : n ≤ n * M := by nlinarith
  calc _ ≤ 1 + (1 + (n * (26 * M * d ^ 3) + (n * (n * (12 * d ^ 3)) + (2 * (I + 1) + 1 + 0)))) := by
        omega
    _ ≤ 50 * n ^ 2 * M * d ^ 3 := by
        have k1 : n ≤ n ^ 2 := by nlinarith
        have k2 : n * (n * (12 * d ^ 3)) ≤ 12 * (n ^ 2 * M * d ^ 3) := by
          have : n * (n * d ^ 3) ≤ n * (n * d ^ 3) * M := Nat.le_mul_of_pos_right _ hM
          nlinarith
        have k3 : n * (26 * M * d ^ 3) ≤ 26 * (n ^ 2 * M * d ^ 3) := by
          have : n * M * d ^ 3 ≤ n ^ 2 * M * d ^ 3 := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact k1
          nlinarith
        have k4 : 1 ≤ n ^ 2 * M * d ^ 3 := by
          have := Nat.one_le_pow 2 n hn1
          have : 1 ≤ n ^ 2 * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        have k5 : n ≤ n ^ 2 * M * d ^ 3 := by
          have : n * 1 * 1 ≤ n ^ 2 * M * d ^ 3 := by
            apply Nat.mul_le_mul; apply Nat.mul_le_mul k1 hM; exact hD1
          simpa using this
        have k6 : 50 * n ^ 2 * M * d ^ 3 = 50 * (n ^ 2 * M * d ^ 3) := by ring
        omega
theorem lepskii_local (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X X' : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ j < (lepskiiI βmin2 βmax2 + 1) * M, X j = X' j) :
    (lepskii ch d M βmin2 βmax2 δ X).val = (lepskii ch d M βmin2 βmax2 δ X').val := by
  have key : ∀ i : Fin (lepskiiI βmin2 βmax2 + 1),
      (lepXhT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2) X i).val =
      (lepXhT ch d M βmin2 (Real.log (4 * d * (lepskiiI βmin2 βmax2) / δ)) (lepskiiI βmin2 βmax2) X' i).val := by
    intro i
    rw [lepXhT_val, lepXhT_val]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [h]
    have hi := i.isLt
    have hm := m.isLt
    calc (i : ℕ) * M + m < (i : ℕ) * M + M := by omega
      _ = ((i : ℕ) + 1) * M := by ring
      _ ≤ (lepskiiI βmin2 βmax2 + 1) * M := Nat.mul_le_mul_right _ (by omega)
  rw [lepskii_val, lepskii_val]
  simp only [key]
theorem lepskiiI_facts (βmin2 βmax2 : ℝ) (hb : 0 < βmin2) (h8 : 8 * βmin2 ≤ βmax2) :
    3 ≤ lepskiiI βmin2 βmax2 ∧
    ((lepskiiI βmin2 βmax2 : ℝ) + 1) ≤ 3 * Real.log (βmax2 / βmin2) ∧
    4 * (lepskiiI βmin2 βmax2 : ℝ) ≤ (βmax2 / βmin2) ^ 2 ∧
    βmax2 / βmin2 ≤ (2 : ℝ) ^ (lepskiiI βmin2 βmax2) ∧
    8 ≤ βmax2 / βmin2 := by
  set r := βmax2 / βmin2 with hr
  have hr8 : 8 ≤ r := by rw [hr, le_div_iff₀ hb]; linarith
  have hl2 := Real.log_two_gt_d9
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlr : 3 * Real.log 2 ≤ Real.log r := by
    rw [← hlog8]; exact Real.log_le_log (by norm_num) hr8
  have hlogb : 3 ≤ Real.logb 2 r := by
    rw [Real.logb, le_div_iff₀ (by linarith)]; linarith
  have hI1 : (lepskiiI βmin2 βmax2 : ℝ) < Real.logb 2 r + 1 := by
    unfold lepskiiI; exact Nat.ceil_lt_add_one (by linarith)
  have hI2 : Real.logb 2 r ≤ (lepskiiI βmin2 βmax2 : ℝ) := by
    unfold lepskiiI; exact Nat.le_ceil _
  have hlogb' : Real.logb 2 r ≤ 1.5 * Real.log r := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have : 0 ≤ Real.log r := by linarith
    nlinarith
  have hlr1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
  refine ⟨?_, ?_, ?_, ?_, hr8⟩
  · have : (3 : ℝ) ≤ lepskiiI βmin2 βmax2 := le_trans hlogb hI2
    exact_mod_cast this
  · linarith
  · nlinarith
  · have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hI2
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at this
    exact this
end QuantumOnePCA369.PauliPCA
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA
open MITMSynthesis
namespace LEPS
open Matrix Unitary
variable {d : ℕ}
theorem chooser_unitary (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    (ch.eig d A).2 ∈ unitary (Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨h1, -, -⟩ := ch.spec d A hA
  have h1' : star (ch.eig d A).2 * (ch.eig d A).2 = 1 := h1
  exact ⟨h1', _root_.mul_eq_one_comm.mp h1'⟩
noncomputable def chU (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    unitary (Matrix (Fin d) (Fin d) ℂ) := ⟨(ch.eig d A).2, chooser_unitary ch A hA⟩
theorem chooser_decomp (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    A = (ch.eig d A).2 * diagonal (fun i => ((ch.eig d A).1 i : ℂ)) * star (ch.eig d A).2 := by
  obtain ⟨-, h2, -⟩ := ch.spec d A hA
  have hu := chooser_unitary ch A hA
  rw [← h2, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
theorem chooser_mem_spectrum (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (i : Fin d) : (ch.eig d A).1 i ∈ spectrum ℝ A := by
  have hd := chooser_decomp ch A hA
  have : spectrum ℝ A = spectrum ℝ (diagonal (fun i => ((ch.eig d A).1 i : ℂ))) := by
    conv_lhs => rw [hd]
    exact Unitary.spectrum_star_right_conjugate (U := chU ch A hA)
  rw [this]
  apply spectrum.of_algebraMap_mem ℂ
  simp [spectrum_diagonal]
noncomputable def chAux (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (Matrix (Fin d) (Fin d) ℂ) where
  toFun g := conjStarAlgAut ℝ _ (chU ch A hA) <|
    diagonal (RCLike.ofReal ∘ g ∘ fun i ↦ ⟨(ch.eig d A).1 i, chooser_mem_spectrum ch A hA i⟩)
  map_zero' := by simp [Pi.zero_def, Function.comp_def]
  map_one' := by simp [Pi.one_def, Function.comp_def]
  map_mul' f g := by
    simp only [ContinuousMap.coe_mul, ← map_mul, diagonal_mul_diagonal, Function.comp_apply]
    rfl
  map_add' f g := by
    simp only [ContinuousMap.coe_add, ← map_add, diagonal_add, Function.comp_apply]
    rfl
  commutes' r := by
    simp only [Function.comp_def, algebraMap_apply, smul_eq_mul, mul_one]
    rw [← mul_one (algebraMap _ _ _), ← coe_mul_star_self (chU ch A hA),
      ← Algebra.left_comm, coe_star, ← mul_assoc, conjStarAlgAut_apply]
    rfl
  map_star' f := by
    simp only [star_trivial, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def,
      Function.comp_apply, RCLike.star_def, RCLike.conj_ofReal]
    rfl
theorem chAux_id (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    chAux ch A hA (.restrict (spectrum ℝ A) (.id ℝ)) = A := by
  conv_rhs => rw [chooser_decomp ch A hA]
  rfl
theorem cfc_eq_chooser (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (g : ℝ → ℝ) :
    cfc g A = (ch.eig d A).2 * diagonal (fun i => ((g ((ch.eig d A).1 i) : ℝ) : ℂ)) * star (ch.eig d A).2 := by
  have hA' : IsSelfAdjoint A := hA
  have h0 : FiniteDimensional ℝ C(spectrum ℝ A, ℝ) :=
    FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℝ (M := ℝ)) DFunLike.coe_injective
  have hcont : Continuous (chAux ch A hA) :=
    LinearMap.continuous_of_finiteDimensional (chAux ch A hA).toLinearMap
  have := cfcHom_eq_of_continuous_of_map_id hA' (chAux ch A hA) hcont (chAux_id ch A hA)
  rw [cfc_apply g A hA' (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop), this]
  rfl
theorem funCalcC_val (ch : SpectralChooser) (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val =
      (ch.eig d A).2 * diagonal (fun i => ((g ((ch.eig d A).1 i) : ℝ) : ℂ)) * star (ch.eig d A).2 := by
  ext a b
  change ∑ l, ((ch.eig d A).2 a l * ((g ((ch.eig d A).1 l) : ℝ) : ℂ)) * star ((ch.eig d A).2 b l) = _
  simp [Matrix.mul_apply, Matrix.diagonal, star_eq_conjTranspose]
theorem funCalcC_eq_cfc (ch : SpectralChooser) (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) : (funCalcC ch g A).val = cfc g A := by
  rw [funCalcC_val, cfc_eq_chooser ch A hA]
theorem foldMax_ge (e : Fin d → ℝ) : ∀ (l : List (Fin d)) (b : ℝ),
    b ≤ (foldC (fun (acc : ℝ) (i : Fin d) => op (max acc |e i|)) l b).val ∧
    ∀ i ∈ l, |e i| ≤ (foldC (fun (acc : ℝ) (i : Fin d) => op (max acc |e i|)) l b).val := by
  intro l
  induction l with
  | nil => intro b; exact ⟨le_rfl, by simp⟩
  | cons a as ih =>
    intro b
    show b ≤ (foldC _ as (max b |e a|)).val ∧ ∀ i ∈ a :: as, |e i| ≤ (foldC _ as (max b |e a|)).val
    obtain ⟨h1, h2⟩ := ih (max b |e a|)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_trans (le_max_right _ _) h1
    · exact h2 i hi
theorem foldMax_le (e : Fin d → ℝ) : ∀ (l : List (Fin d)) (b c : ℝ), b ≤ c → (∀ i ∈ l, |e i| ≤ c) →
    (foldC (fun (acc : ℝ) (i : Fin d) => op (max acc |e i|)) l b).val ≤ c := by
  intro l
  induction l with
  | nil => intro b c hb _; exact hb
  | cons a as ih =>
    intro b c hb hl
    show (foldC _ as (max b |e a|)).val ≤ c
    exact ih _ c (max_le hb (hl a (by simp))) (fun i hi => hl i (by simp [hi]))
theorem opNormC_val (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    (opNormC ch A).val = ‖A‖ := by
  have hn : ‖A‖ = ‖(fun i => ((ch.eig d A).1 i : ℂ))‖ := by
    conv_lhs => rw [chooser_decomp ch A hA]
    have hu := chooser_unitary ch A hA
    rw [show star (ch.eig d A).2 = ((star (chU ch A hA) : unitary _) : Matrix (Fin d) (Fin d) ℂ) from rfl,
      CStarRing.norm_mul_coe_unitary,
      show (ch.eig d A).2 = ((chU ch A hA : unitary _) : Matrix (Fin d) (Fin d) ℂ) from rfl,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [hn]
  show (foldC (fun (acc : ℝ) (i : Fin d) => op (max acc |(ch.eig d A).1 i|)) (List.finRange d) 0).val = _
  apply le_antisymm
  · apply foldMax_le _ _ _ _ (norm_nonneg _)
    intro i _
    have := norm_le_pi_norm (fun i => ((ch.eig d A).1 i : ℂ)) i
    simpa using this
  · obtain ⟨h1, h2⟩ := foldMax_ge (ch.eig d A).1 (List.finRange d) 0
    refine (pi_norm_le_iff_of_nonneg h1).mpr ?_
    intro i
    simpa using h2 i (List.mem_finRange i)
noncomputable def qf (B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : ℝ := (star x ⬝ᵥ (B *ᵥ x)).re
noncomputable def nx (x : Fin d → ℂ) : ℝ := (star x ⬝ᵥ x).re
theorem nx_eq (x : Fin d → ℂ) : nx x = ∑ i, Complex.normSq (x i) := by
  simp [nx, dotProduct, Complex.normSq_apply, Complex.mul_re]
theorem nx_nonneg (x : Fin d → ℂ) : 0 ≤ nx x := by
  rw [nx_eq]; exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
theorem qf_add (B B' : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : qf (B + B') x = qf B x + qf B' x := by
  simp [qf, Matrix.add_mulVec, dotProduct_add]
theorem qf_sub (B B' : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : qf (B - B') x = qf B x - qf B' x := by
  simp [qf, Matrix.sub_mulVec, dotProduct_sub]
theorem qf_smul (r : ℝ) (B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    qf ((r : ℂ) • B) x = r * qf B x := by
  simp [qf, Matrix.smul_mulVec, dotProduct_smul]
theorem qf_entries (B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    qf B x = ∑ a, ∑ b, (star (x a) * B a b * x b).re := by
  simp only [qf, dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; congr 1; simp only [Pi.star_apply]; ring
theorem qf_unitary_diag (V : Matrix (Fin d) (Fin d) ℂ) (f : Fin d → ℝ) (x : Fin d → ℂ) :
    qf (V * diagonal (fun i => (f i : ℂ)) * star V) x =
      ∑ i, f i * Complex.normSq ((star V *ᵥ x) i) := by
  unfold qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have : star x ᵥ* V = star (star V *ᵥ x) := by
    rw [Matrix.star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [this]
  simp only [dotProduct, mulVec_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring
theorem nx_unitary (V : Matrix (Fin d) (Fin d) ℂ) (hV : V * star V = 1) (x : Fin d → ℂ) :
    nx (star V *ᵥ x) = nx x := by
  unfold nx
  have : star (star V *ᵥ x) = star x ᵥ* V := by
    rw [Matrix.star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [this, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
theorem qf_cfc (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (g : ℝ → ℝ) (x : Fin d → ℂ) :
    qf (cfc g A) x = ∑ i, g ((ch.eig d A).1 i) * Complex.normSq ((star (ch.eig d A).2 *ᵥ x) i) := by
  rw [cfc_eq_chooser ch A hA, qf_unitary_diag]
theorem qf_cfc_abs_le (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (g : ℝ → ℝ) (c : ℝ) (hg : ∀ x, |g x| ≤ c) (x : Fin d → ℂ) :
    |qf (cfc g A) x| ≤ c * nx x := by
  rw [qf_cfc ch A hA, ← nx_unitary _ (Unitary.mul_star_self_of_mem (chooser_unitary ch A hA)) x, nx_eq,
    Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hg _) (Complex.normSq_nonneg _)
theorem qf_cfc_le (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (g h : ℝ → ℝ) (hgh : ∀ x, g x ≤ h x) (x : Fin d → ℂ) :
    qf (cfc g A) x ≤ qf (cfc h A) x := by
  rw [qf_cfc ch A hA, qf_cfc ch A hA]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hgh _) (Complex.normSq_nonneg _)
theorem herm_norm_le (ch : SpectralChooser) (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ x, |qf B x| ≤ c * nx x) : ‖B‖ ≤ c := by
  rw [← opNormC_val ch B hB]
  show (foldC (fun (acc : ℝ) (i : Fin d) => op (max acc |(ch.eig d B).1 i|)) (List.finRange d) 0).val ≤ c
  apply foldMax_le _ _ _ _ hc
  intro i _
  have hB' : B = cfc id B := (cfc_id' ℝ B hB.isSelfAdjoint).symm
  let x : Fin d → ℂ := (ch.eig d B).2 *ᵥ Pi.single i 1
  have hu := chooser_unitary ch B hB
  have hy : star (ch.eig d B).2 *ᵥ x = Pi.single i 1 := by
    simp only [x, Matrix.mulVec_mulVec, Unitary.star_mul_self_of_mem hu, Matrix.one_mulVec]
  have h1 := h x
  rw [hB', qf_cfc ch B hB, hy] at h1
  rw [← nx_unitary _ (Unitary.mul_star_self_of_mem hu) x, hy, nx_eq] at h1
  have e1 : ∀ j : Fin d, Complex.normSq ((Pi.single i (1 : ℂ) : Fin d → ℂ) j) = if j = i then 1 else 0 := by
    intro j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, id] at h1
  simpa using h1
theorem herm_qf_le_norm (ch : SpectralChooser) (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian)
    (x : Fin d → ℂ) : |qf B x| ≤ ‖B‖ * nx x := by
  have hB' : B = cfc id B := (cfc_id' ℝ B hB.isSelfAdjoint).symm
  have hu := chooser_unitary ch B hB
  have he : ∀ i, |(ch.eig d B).1 i| ≤ ‖B‖ := by
    intro i
    rw [← opNormC_val ch B hB]
    exact (foldMax_ge (ch.eig d B).1 (List.finRange d) 0).2 i (List.mem_finRange i)
  conv_lhs => rw [hB']
  rw [qf_cfc ch B hB, ← nx_unitary _ (Unitary.mul_star_self_of_mem hu) x, nx_eq, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (he i) (Complex.normSq_nonneg _)
theorem spectrum_sub_range (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (x : ℝ) (hx : x ∈ spectrum ℝ A) : ∃ i, x = (ch.eig d A).1 i := by
  have hd := chooser_decomp ch A hA
  have : spectrum ℝ A = spectrum ℝ (diagonal (fun i => ((ch.eig d A).1 i : ℂ))) := by
    conv_lhs => rw [hd]
    exact Unitary.spectrum_star_right_conjugate (U := chU ch A hA)
  rw [this] at hx
  have := spectrum.algebraMap_mem ℂ hx
  simp [spectrum_diagonal] at this
  obtain ⟨i, hi⟩ := this
  exact ⟨i, by exact_mod_cast hi.symm⟩
theorem lambdaMax_le_norm (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    TroppMatrixConcentration.lambdaMax A ≤ ‖A‖ := by
  unfold TroppMatrixConcentration.lambdaMax
  apply Real.sSup_le _ (norm_nonneg _)
  intro x hx
  obtain ⟨i, rfl⟩ := spectrum_sub_range ch A hA x hx
  rw [← opNormC_val ch A hA]
  exact le_trans (le_abs_self _) ((foldMax_ge (ch.eig d A).1 (List.finRange d) 0).2 i (List.mem_finRange i))
theorem qf_le_lambdaMax (ch : SpectralChooser) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (x : Fin d → ℂ) : qf A x ≤ TroppMatrixConcentration.lambdaMax A * nx x := by
  have hA' : A = cfc id A := (cfc_id' ℝ A hA.isSelfAdjoint).symm
  have hu := chooser_unitary ch A hA
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  have he : ∀ i, (ch.eig d A).1 i ≤ TroppMatrixConcentration.lambdaMax A := fun i =>
    le_csSup hfin.bddAbove (chooser_mem_spectrum ch A hA i)
  conv_lhs => rw [hA']
  rw [qf_cfc ch A hA, ← nx_unitary _ (Unitary.mul_star_self_of_mem hu) x, nx_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (Complex.normSq_nonneg _)
theorem norm_le_of_lambdaMax (ch : SpectralChooser) (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (h1 : TroppMatrixConcentration.lambdaMax B ≤ t)
    (h2 : TroppMatrixConcentration.lambdaMax (-B) ≤ t) : ‖B‖ ≤ t := by
  apply herm_norm_le ch B hB t ht
  intro x
  have a1 := qf_le_lambdaMax ch B hB x
  have a2 := qf_le_lambdaMax ch (-B) hB.neg x
  have hn : qf (-B) x = - qf B x := by simp [qf, Matrix.neg_mulVec]
  have hx := nx_nonneg x
  rw [hn] at a2
  rw [abs_le]
  constructor <;> nlinarith
end LEPS
end QuantumOnePCA369.PauliPCA
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace QuantumOnePCA369.PauliPCA
namespace LEPP
open Matrix
variable {d : ℕ}
theorem mat_ms_eq (d : ℕ) : (TroppMatrixConcentration.matrixMeasurableSpace : MeasurableSpace (Matrix (Fin d) (Fin d) ℂ)) = MeasurableSpace.pi := by
  unfold TroppMatrixConcentration.matrixMeasurableSpace
  exact (BorelSpace.measurable_eq (α := Fin d → Fin d → ℂ)).symm
theorem measurable_of' : Measurable (fun f : Fin d → Fin d → ℂ => (Matrix.of f : Matrix (Fin d) (Fin d) ℂ)) := by
  show @Measurable _ _ MeasurableSpace.pi TroppMatrixConcentration.matrixMeasurableSpace _
  rw [mat_ms_eq]; exact measurable_id
noncomputable def Fcl (μ : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := cfc (clip μ) A
theorem clip_cont (μ : ℝ) : Continuous (clip μ) := by unfold clip; fun_prop
theorem measurable_Fcl (μ : ℝ) : Measurable (Fcl (d := d) μ) := by
  classical
  have hs : IsClosed {A : Matrix (Fin d) (Fin d) ℂ | IsSelfAdjoint A} :=
    isClosed_eq continuous_star continuous_id
  have he : Fcl (d := d) μ = Set.piecewise {A | IsSelfAdjoint A} (fun A => cfc (clip μ) A) (fun _ => 0) := by
    funext A
    by_cases h : IsSelfAdjoint A
    · simp [Set.piecewise, h, Fcl]
    · simp [Set.piecewise, h, Fcl, cfc_apply_of_not_predicate A h]
  rw [he]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hs.measurableSet
  refine ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) (clip μ) ?_ continuousOn_id (fun x hx => hx)
    (clip_cont μ).continuousOn
  simp
noncomputable def entryCLM (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => B a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
theorem integral_entry {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → Matrix (Fin d) (Fin d) ℂ) (hG : Integrable G P) (a b : Fin d) :
    (∫ ω, G ω ∂P) a b = ∫ ω, G ω a b ∂P := by
  have := (entryCLM a b).integral_comp_comm hG
  exact this.symm
open LEPS
theorem clip_abs_le (μ x : ℝ) (hμ : 0 ≤ μ) : |clip μ x| ≤ μ := by
  unfold clip; rw [abs_le]; constructor
  · exact le_min (by linarith) (le_max_right _ _)
  · exact min_le_left _ _
theorem norm_Fcl_le (ch : SpectralChooser) (μ : ℝ) (hμ : 0 ≤ μ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖Fcl μ A‖ ≤ μ := by
  by_cases hA : A.IsHermitian
  · have hC : (Fcl μ A).IsHermitian := (cfc_predicate (clip μ) A : IsSelfAdjoint _)
    exact herm_norm_le ch _ hC μ hμ (fun x => qf_cfc_abs_le ch A hA (clip μ) μ (fun y => clip_abs_le μ y hμ) x)
  · have : ¬ IsSelfAdjoint A := hA
    simp [Fcl, cfc_apply_of_not_predicate A this, hμ]
theorem herm_integral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → Matrix (Fin d) (Fin d) ℂ) (hG : Integrable G P) (hH : ∀ ω, (G ω).IsHermitian) :
    (∫ ω, G ω ∂P).IsHermitian := by
  ext a b
  rw [conjTranspose_apply, integral_entry P G hG, integral_entry P G hG]
  have : ∀ ω, star (G ω b a) = G ω a b := fun ω => by
    have h := congrFun (congrFun (hH ω) a) b
    rw [conjTranspose_apply] at h; exact h
  simp_rw [← this]
  exact (integral_conj).symm
noncomputable def qfLin (x : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ where
  toFun B := qf B x
  map_add' B B' := qf_add B B' x
  map_smul' r B := by
    simp only [qf, RingHom.id_apply, smul_eq_mul]
    rw [show (r • B) *ᵥ x = (r : ℂ) • (B *ᵥ x) by
      ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]]
    simp [dotProduct_smul]
noncomputable def qfCLM (x : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (qfLin x)
theorem qf_integral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → Matrix (Fin d) (Fin d) ℂ) (hG : Integrable G P) (x : Fin d → ℂ) :
    qf (∫ ω, G ω ∂P) x = ∫ ω, qf (G ω) x ∂P := by
  have := (qfCLM x).integral_comp_comm hG
  exact this.symm
theorem qf_meanE {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (H : Ω → Fin d → Fin d → ℂ) (hH : ∀ a b, Integrable (fun ω => H ω a b) P) (x : Fin d → ℂ) :
    qf (Matrix.of fun a b => ∫ ω, H ω a b ∂P) x = ∫ ω, qf (Matrix.of (H ω)) x ∂P := by
  have hi : ∀ a b, Integrable (fun ω => (star (x a) * H ω a b * x b).re) P := fun a b =>
    (((hH a b).const_mul (star (x a))).mul_const (x b)).re
  simp_rw [qf_entries, Matrix.of_apply]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have := integral_re (((hH a b).const_mul (star (x a))).mul_const (x b))
  rw [integral_mul_const, integral_const_mul] at this
  exact this.symm
theorem herm_cfc (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) : (cfc g A).IsHermitian :=
  (cfc_predicate g A : IsSelfAdjoint _)
theorem mul_self_cfc (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    A * A = cfc (fun t : ℝ => t * t) A := by
  rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) A, cfc_id' ℝ A hA.isSelfAdjoint]
theorem Fcl_mul_self (μ : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Fcl μ A * Fcl μ A = cfc (fun t : ℝ => clip μ t * clip μ t) A := by
  unfold Fcl
  rw [cfc_mul (clip μ) (clip μ) A (by exact (clip_cont μ).continuousOn) (by exact (clip_cont μ).continuousOn)]
theorem qf_sq_nonneg (ch : SpectralChooser) (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian)
    (x : Fin d → ℂ) : 0 ≤ qf (B * B) x := by
  rw [mul_self_cfc B hB, qf_cfc ch B hB]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _) (Complex.normSq_nonneg _)
theorem qf_Fcl_sq_le (ch : SpectralChooser) (μ : ℝ) (hμ0 : 0 ≤ μ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (x : Fin d → ℂ) : qf (Fcl μ A * Fcl μ A) x ≤ qf (A * A) x := by
  rw [Fcl_mul_self, mul_self_cfc A hA]
  apply qf_cfc_le ch A hA
  intro t
  unfold clip
  by_cases h1 : t ≤ μ
  · by_cases h2 : -μ ≤ t
    · rw [max_eq_left h2, min_eq_right h1]
    · push Not at h2
      rw [max_eq_right h2.le]
      by_cases h3 : μ ≤ -μ
      · rw [min_eq_left h3]; nlinarith
      · push Not at h3; rw [min_eq_right h3.le]; nlinarith
  · push Not at h1
    rw [min_eq_left (le_trans h1.le (le_max_left _ _))]
    nlinarith
theorem qf_Fcl_bias (ch : SpectralChooser) (μ : ℝ) (hμ : 0 < μ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (x : Fin d → ℂ) :
    |qf (Fcl μ A) x - qf A x| ≤ qf (A * A) x / μ := by
  have hA' : A = cfc id A := (cfc_id' ℝ A hA.isSelfAdjoint).symm
  rw [mul_self_cfc A hA, Fcl, show qf A x = qf (cfc id A) x by rw [← hA']]
  rw [qf_cfc ch A hA, qf_cfc ch A hA, qf_cfc ch A hA, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _), mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  set t := (ch.eig d A).1 i
  rw [le_div_iff₀ hμ, id]
  unfold clip
  by_cases h1 : t ≤ μ
  · by_cases h2 : -μ ≤ t
    · rw [max_eq_left h2, min_eq_right h1]; simp; nlinarith
    · push Not at h2
      rw [max_eq_right h2.le, min_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith)]; nlinarith
  · push Not at h1
    rw [min_eq_left (le_trans h1.le (le_max_left _ _)), abs_of_nonpos (by linarith)]
    nlinarith
theorem herm_mul_self {B : Matrix (Fin d) (Fin d) ℂ} (hB : B.IsHermitian) : (B * B).IsHermitian := by
  unfold Matrix.IsHermitian; rw [conjTranspose_mul, hB]
section Block
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
theorem meas_Xm (X : ℕ → Ω → Fin d → Fin d → ℂ) (hMeas : ∀ j, Measurable (X j)) (j : ℕ) :
    Measurable (fun ω => (Matrix.of (X j ω) : Matrix (Fin d) (Fin d) ℂ)) :=
  measurable_of'.comp (hMeas j)
theorem meas_Y (μ : ℝ) (X : ℕ → Ω → Fin d → Fin d → ℂ) (hMeas : ∀ j, Measurable (X j)) (j : ℕ) :
    Measurable (fun ω => Fcl μ (Matrix.of (X j ω))) :=
  (measurable_Fcl μ).comp (meas_Xm X hMeas j)
theorem int_Y (ch : SpectralChooser) (μ : ℝ) (hμ : 0 ≤ μ) (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hMeas : ∀ j, Measurable (X j)) (j : ℕ) :
    Integrable (fun ω => Fcl μ (Matrix.of (X j ω))) P :=
  Integrable.of_bound (meas_Y μ X hMeas j).aestronglyMeasurable μ
    (Filter.Eventually.of_forall fun ω => norm_Fcl_le ch μ hμ _)
theorem integral_Y_eq (μ : ℝ) (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hId : ∀ j, IdentDistrib (X j) (X 0) P P) (j : ℕ) (G : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hG : Measurable G) :
    ∫ ω, G (Matrix.of (X j ω)) ∂P = ∫ ω, G (Matrix.of (X 0 ω)) ∂P :=
  ((hId j).comp (hG.comp measurable_of')).integral_eq
theorem herm_c (ch : SpectralChooser) (μ : ℝ) (hμ : 0 ≤ μ) (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hMeas : ∀ j, Measurable (X j)) :
    (∫ ω, Fcl μ (Matrix.of (X 0 ω)) ∂P).IsHermitian :=
  herm_integral P _ (int_Y P ch μ hμ X hMeas 0) (fun ω => herm_cfc _ _)
theorem norm_c_le (ch : SpectralChooser) (μ : ℝ) (hμ : 0 ≤ μ) (X : ℕ → Ω → Fin d → Fin d → ℂ) :
    ‖∫ ω, Fcl μ (Matrix.of (X 0 ω)) ∂P‖ ≤ μ := by
  have := norm_integral_le_of_norm_le_const (μ := P) (C := μ)
    (f := fun ω => Fcl μ (Matrix.of (X 0 ω))) (Filter.Eventually.of_forall fun ω => norm_Fcl_le ch μ hμ _)
  simpa using this
theorem herm_meanE (H : Ω → Fin d → Fin d → ℂ)
    (hH : ∀ ω, (Matrix.of (H ω)).IsHermitian) :
    (Matrix.of fun a b => ∫ ω, H ω a b ∂P).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, Matrix.of_apply]
  show starRingEnd ℂ (∫ ω, H ω b a ∂P) = _
  rw [← integral_conj]
  congr 1; funext ω
  have h := congrFun (congrFun (hH ω) a) b
  simpa [conjTranspose_apply] using h
theorem int_qf_X (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hInt1 : ∀ a b, Integrable (fun ω => X 0 ω a b) P) (x : Fin d → ℂ) :
    Integrable (fun ω => qf (Matrix.of (X 0 ω)) x) P := by
  simp_rw [qf_entries, Matrix.of_apply]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (((hInt1 a b).const_mul (star (x a))).mul_const (x b)).re
theorem int_qf_XX (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P) (x : Fin d → ℂ) :
    Integrable (fun ω => qf (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) x) P := by
  simp_rw [qf_entries]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (((hInt2 a b).const_mul (star (x a))).mul_const (x b)).re
theorem qf_EXX (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P) (x : Fin d → ℂ) :
    qf (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) x =
      ∫ ω, qf (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) x ∂P :=
  qf_meanE P (fun ω a b => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) hInt2 x
theorem herm_EXX (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hHerm : ∀ j ω, (Matrix.of (X j ω)).IsHermitian) :
    (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P).IsHermitian :=
  herm_meanE P (fun ω a b => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b)
    (fun ω => by
      show (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)).IsHermitian
      unfold Matrix.IsHermitian
      rw [conjTranspose_mul, hHerm 0 ω])
theorem int_qf {G : Ω → Matrix (Fin d) (Fin d) ℂ} (hG : Integrable G P) (x : Fin d → ℂ) :
    Integrable (fun ω => qf (G ω) x) P :=
  (qfCLM x).integrable_comp hG
theorem int_bdd {G : Ω → Matrix (Fin d) (Fin d) ℂ} (hG : Measurable G) (C : ℝ) (hC : ∀ ω, ‖G ω‖ ≤ C) :
    Integrable G P :=
  Integrable.of_bound hG.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
theorem bias_le (ch : SpectralChooser) (μ β2 : ℝ) (hμ : 0 < μ) (hβ : 0 ≤ β2)
    (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hMeas : ∀ j, Measurable (X j)) (hHerm : ∀ j ω, (Matrix.of (X j ω)).IsHermitian)
    (hInt1 : ∀ a b, Integrable (fun ω => X 0 ω a b) P)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P)
    (hβ2 : opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2) :
    ‖(∫ ω, Fcl μ (Matrix.of (X 0 ω)) ∂P) - Matrix.of (fun a b => ∫ ω, X 0 ω a b ∂P)‖ ≤ β2 / μ := by
  have hYi := int_Y P ch μ hμ.le X hMeas 0
  have hB : ((∫ ω, Fcl μ (Matrix.of (X 0 ω)) ∂P) - Matrix.of (fun a b => ∫ ω, X 0 ω a b ∂P)).IsHermitian :=
    (herm_c P ch μ hμ.le X hMeas).sub (herm_meanE P (X 0) (hHerm 0))
  apply herm_norm_le ch _ hB _ (div_nonneg hβ hμ.le)
  intro x
  rw [qf_sub, qf_integral P _ hYi, qf_meanE P (X 0) hInt1, ← integral_sub (int_qf P hYi x) (int_qf_X P X hInt1 x)]
  have hXX := int_qf_XX P X hInt2 x
  calc |∫ ω, (qf (Fcl μ (Matrix.of (X 0 ω))) x - qf (Matrix.of (X 0 ω)) x) ∂P|
      ≤ ∫ ω, |qf (Fcl μ (Matrix.of (X 0 ω))) x - qf (Matrix.of (X 0 ω)) x| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, qf (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) x / μ ∂P := by
        apply integral_mono ((int_qf P hYi x).sub (int_qf_X P X hInt1 x)).abs (hXX.div_const μ)
        intro ω
        exact qf_Fcl_bias ch μ hμ _ (hHerm 0 ω) x
    _ = qf (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) x / μ := by
        rw [integral_div, qf_EXX P X hInt2 x]
    _ ≤ β2 / μ * nx x := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hμ.le
        have h1 := herm_qf_le_norm ch _ (herm_EXX P X hHerm) x
        have h2 : ‖(Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P)‖ ≤ β2 := hβ2
        nlinarith [le_abs_self (qf (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) x),
          nx_nonneg x]
theorem var_le (ch : SpectralChooser) (μ β2 : ℝ) (hμ : 0 ≤ μ) (hβ : 0 ≤ β2)
    (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hMeas : ∀ j, Measurable (X j)) (hHerm : ∀ j ω, (Matrix.of (X j ω)).IsHermitian)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P)
    (hβ2 : opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2) :
    ‖∫ ω, (Fcl μ (Matrix.of (X 0 ω)) - ∫ ω', Fcl μ (Matrix.of (X 0 ω')) ∂P) ^ 2 ∂P‖ ≤ β2 := by
  set c := ∫ ω', Fcl μ (Matrix.of (X 0 ω')) ∂P with hc
  set Y := fun ω => Fcl μ (Matrix.of (X 0 ω)) with hY
  have hYm : Measurable Y := meas_Y μ X hMeas 0
  have hYi : Integrable Y P := int_Y P ch μ hμ X hMeas 0
  have hcH : c.IsHermitian := herm_c P ch μ hμ X hMeas
  have hYH : ∀ ω, (Y ω).IsHermitian := fun ω => herm_cfc _ _
  have hYb : ∀ ω, ‖Y ω‖ ≤ μ := fun ω => norm_Fcl_le ch μ hμ _
  have hZi : Integrable (fun ω => (Y ω - c) ^ 2) P := by
    refine int_bdd P ((continuous_pow 2).measurable.comp (hYm.sub_const c)) ((μ + ‖c‖) ^ 2) ?_
    intro ω
    refine le_trans (norm_pow_le' _ (by norm_num)) ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_sub_le _ _) (by linarith [hYb ω])) 2
  have hYYi : Integrable (fun ω => Y ω * Y ω) P :=
    int_bdd P ((continuous_mul).measurable.comp (hYm.prodMk hYm)) (μ * μ)
      (fun ω => le_trans (norm_mul_le _ _) (mul_le_mul (hYb ω) (hYb ω) (norm_nonneg _) hμ))
  have hYci : Integrable (fun ω => Y ω * c) P := hYi.mul_const c
  have hcYi : Integrable (fun ω => c * Y ω) P := hYi.const_mul c
  have hWH : (∫ ω, (Y ω - c) ^ 2 ∂P).IsHermitian :=
    herm_integral P _ hZi (fun ω => by rw [sq]; exact herm_mul_self ((hYH ω).sub hcH))
  apply herm_norm_le ch _ hWH β2 hβ
  intro x
  have hexp : ∀ ω, qf ((Y ω - c) ^ 2) x = qf (Y ω * Y ω) x - qf (Y ω * c) x - qf (c * Y ω) x + qf (c * c) x := by
    intro ω
    rw [show (Y ω - c) ^ 2 = Y ω * Y ω - Y ω * c - c * Y ω + c * c by rw [sq]; noncomm_ring]
    rw [qf_add, qf_sub, qf_sub]
  have hq : qf (∫ ω, (Y ω - c) ^ 2 ∂P) x = ∫ ω, qf (Y ω * Y ω) x ∂P - qf (c * c) x := by
    rw [qf_integral P _ hZi]
    simp_rw [hexp]
    have i1 : Integrable (fun ω => qf (Y ω * Y ω) x - qf (Y ω * c) x) P :=
      (int_qf P hYYi x).sub (int_qf P hYci x)
    have i2 : Integrable (fun ω => qf (Y ω * Y ω) x - qf (Y ω * c) x - qf (c * Y ω) x) P :=
      i1.sub (int_qf P hcYi x)
    rw [integral_add i2 (integrable_const _), integral_sub i1 (int_qf P hcYi x),
      integral_sub (int_qf P hYYi x) (int_qf P hYci x), integral_const]
    rw [← qf_integral P _ hYci, ← qf_integral P _ hcYi, integral_mul_const_of_integrable hYi,
      integral_const_mul_of_integrable hYi, show (∫ ω, Y ω ∂P) = c from hc.symm]
    simp
  have hlow : 0 ≤ qf (∫ ω, (Y ω - c) ^ 2 ∂P) x := by
    rw [qf_integral P _ hZi]
    apply integral_nonneg
    intro ω
    show 0 ≤ qf ((Y ω - c) ^ 2) x
    rw [sq]
    exact qf_sq_nonneg ch _ ((hYH ω).sub hcH) x
  have hup : ∫ ω, qf (Y ω * Y ω) x ∂P ≤ β2 * nx x := by
    calc ∫ ω, qf (Y ω * Y ω) x ∂P ≤ ∫ ω, qf (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) x ∂P :=
          integral_mono (int_qf P hYYi x) (int_qf_XX P X hInt2 x)
            (fun ω => qf_Fcl_sq_le ch μ hμ _ (hHerm 0 ω) x)
      _ = qf (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) x :=
          (qf_EXX P X hInt2 x).symm
      _ ≤ β2 * nx x := by
          have h1 := herm_qf_le_norm ch _ (herm_EXX P X hHerm) x
          have h2 : ‖(Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P)‖ ≤ β2 := hβ2
          nlinarith [le_abs_self (qf (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) x),
            nx_nonneg x]
  have hcc := qf_sq_nonneg ch c hcH x
  rw [abs_le]; constructor <;> nlinarith [nx_nonneg x]
theorem bern_tail (ch : SpectralChooser) [NeZero d] {M : ℕ} (Z : Fin M → Ω → Matrix (Fin d) (Fin d) ℂ)
    (L B : ℝ) (hL : 0 < L) (hB : 0 ≤ B)
    (hMeas : ∀ k, Measurable (Z k)) (hHerm : ∀ k ω, (Z k ω).IsHermitian)
    (hbd : ∀ k ω, ‖Z k ω‖ ≤ L) (hInd : iIndepFun Z P) (hMean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    (hVar : ‖∑ k, ∫ ω, Z k ω ^ 2 ∂P‖ ≤ M * B) (t : ℝ) (ht : 0 < t) :
    P {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, Z k ω)} ≤
      ENNReal.ofReal (d * Real.exp (-(t ^ 2 / 2) / (M * B + L * t / 3))) := by
  have hb := TroppMatrixConcentration.hermitian_bernstein P Z L hL.le hMeas
    (fun k => Filter.Eventually.of_forall (hHerm k))
    (fun k => MemLp.of_bound (hMeas k).aestronglyMeasurable L (Filter.Eventually.of_forall (hbd k)))
    hInd hMean (fun k => Filter.Eventually.of_forall fun ω =>
      le_trans (lambdaMax_le_norm ch _ (hHerm k ω)) (hbd k ω))
  obtain ⟨hv, -, htail⟩ := hb
  have h1 := htail t ht.le
  rw [hv] at h1
  set v := TroppMatrixConcentration.spectralNorm (∑ k, ∫ ω, Z k ω ^ 2 ∂P) with hvdef
  have hv0 : 0 ≤ v := norm_nonneg _
  have hvle : v ≤ M * B := hVar
  have hpos : 0 < v + L * t / 3 := by positivity
  have hpos2 : 0 < M * B + L * t / 3 := by positivity
  unfold TroppMatrixConcentration.bernsteinTail at h1
  rw [if_neg hpos.ne'] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans h1 ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (by positivity) hpos (by linarith)
theorem block_tail (ch : SpectralChooser) [NeZero d] (μ β2 t : ℝ) (hμ : 0 < μ) (hβ : 0 ≤ β2) (ht : 0 < t)
    (M : ℕ) (hM : 1 ≤ M) (i : ℕ)
    (X : ℕ → Ω → Fin d → Fin d → ℂ)
    (hX : iIndepFun X P) (hId : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hMeas : ∀ j, Measurable (X j)) (hHerm : ∀ j ω, (Matrix.of (X j ω)).IsHermitian)
    (hInt1 : ∀ a b, Integrable (fun ω => X 0 ω a b) P)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P)
    (hβ2 : opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2) :
    P {ω | β2 / μ + t / M < ‖(M : ℂ)⁻¹ • ∑ m : Fin M, Fcl μ (Matrix.of (X (i * M + m) ω)) -
        Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)‖} ≤
      ENNReal.ofReal (2 * (d * Real.exp (-(t ^ 2 / 2) / (M * β2 + 2 * μ * t / 3)))) := by
  set c := ∫ ω', Fcl μ (Matrix.of (X 0 ω')) ∂P with hc
  set A := Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P) with hA
  set Z : Fin M → Ω → Matrix (Fin d) (Fin d) ℂ := fun m ω => Fcl μ (Matrix.of (X (i * M + m) ω)) - c with hZ
  have hcH : c.IsHermitian := herm_c P ch μ hμ.le X hMeas
  have hcb : ‖c‖ ≤ μ := norm_c_le P ch μ hμ.le X
  have hZm : ∀ m, Measurable (Z m) := fun m => (meas_Y μ X hMeas _).sub_const c
  have hZH : ∀ m ω, (Z m ω).IsHermitian := fun m ω => (herm_cfc _ _).sub hcH
  have hZb : ∀ m ω, ‖Z m ω‖ ≤ 2 * μ := fun m ω =>
    le_trans (norm_sub_le _ _) (by linarith [norm_Fcl_le ch μ hμ.le (Matrix.of (X (i * M + m) ω))])
  have hGm : Measurable (fun f : Fin d → Fin d → ℂ => Fcl μ (Matrix.of f) - c) :=
    ((measurable_Fcl μ).comp measurable_of').sub_const c
  have hInd : iIndepFun Z P := by
    have hinj : Function.Injective (fun m : Fin M => i * M + (m : ℕ)) := by
      intro a b h; ext; simpa using h
    exact (hX.precomp hinj).comp (fun _ => fun f => Fcl μ (Matrix.of f) - c) (fun _ => hGm)
  have hMean : ∀ m, ∫ ω, Z m ω ∂P = 0 := by
    intro m
    simp only [hZ]
    rw [integral_sub (int_Y P ch μ hμ.le X hMeas _) (integrable_const c), integral_const,
      integral_Y_eq P μ X hId _ (Fcl μ) (measurable_Fcl μ)]
    simp [hc]
  have hsq : Measurable (fun B : Matrix (Fin d) (Fin d) ℂ => (Fcl μ B - c) ^ 2) :=
    (continuous_pow 2).measurable.comp ((measurable_Fcl μ).sub_const c)
  have hVar : ‖∑ m, ∫ ω, Z m ω ^ 2 ∂P‖ ≤ M * β2 := by
    have heq : ∀ m, ∫ ω, Z m ω ^ 2 ∂P = ∫ ω, (Fcl μ (Matrix.of (X 0 ω)) - c) ^ 2 ∂P := fun m =>
      integral_Y_eq P μ X hId _ (fun B => (Fcl μ B - c) ^ 2) hsq
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    refine le_trans norm_nsmul_le ?_
    exact mul_le_mul_of_nonneg_left (var_le P ch μ β2 hμ.le hβ X hMeas hHerm hInt2 hβ2) (Nat.cast_nonneg _)
  have hBias := bias_le P ch μ β2 hμ hβ X hMeas hHerm hInt1 hInt2 hβ2
  have hL : 0 < 2 * μ := by linarith
  have t1 := bern_tail P ch Z (2 * μ) β2 hL hβ hZm hZH hZb hInd hMean hVar t ht
  have hInd' : iIndepFun (fun m => fun ω => -Z m ω) P :=
    hInd.comp (fun _ => fun B => -B) (fun _ => measurable_neg)
  have t2 := bern_tail P ch (fun m ω => -Z m ω) (2 * μ) β2 hL hβ (fun m => (hZm m).neg)
    (fun m ω => (hZH m ω).neg) (fun m ω => by rw [norm_neg]; exact hZb m ω) hInd'
    (fun m => by rw [integral_neg, hMean m, neg_zero])
    (by simpa [neg_sq] using hVar) t ht
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : {ω | β2 / μ + t / M < ‖(M : ℂ)⁻¹ • ∑ m : Fin M, Fcl μ (Matrix.of (X (i * M + m) ω)) - A‖} ⊆
      {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, Z k ω)} ∪
      {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, (fun m ω => -Z m ω) k ω)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
    have hSH : (∑ k, Z k ω).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl (fun k _ => hZH k ω)
    have hn : ‖∑ k, Z k ω‖ ≤ t := by
      apply norm_le_of_lambdaMax ch _ hSH t ht.le hcon.1.le
      rw [← Finset.sum_neg_distrib]; exact hcon.2.le
    have hid : (M : ℂ)⁻¹ • ∑ m : Fin M, Fcl μ (Matrix.of (X (i * M + m) ω)) - A =
        (M : ℂ)⁻¹ • ∑ k, Z k ω + (c - A) := by
      have hs : ∑ m : Fin M, Fcl μ (Matrix.of (X (i * M + m) ω)) = ∑ k, Z k ω + (M : ℂ) • c := by
        simp only [hZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ]; abel
      rw [hs, smul_add, inv_smul_smul₀ (by exact_mod_cast (show M ≠ 0 by omega))]
      abel
    rw [hid] at hω
    have h3 : ‖(M : ℂ)⁻¹ • ∑ k, Z k ω‖ ≤ t / M := by
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hn hMpos.le
    have h4 := norm_add_le ((M : ℂ)⁻¹ • ∑ k, Z k ω) (c - A)
    linarith
  calc P {ω | β2 / μ + t / M < ‖(M : ℂ)⁻¹ • ∑ m : Fin M, Fcl μ (Matrix.of (X (i * M + m) ω)) - A‖}
      ≤ P ({ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, Z k ω)} ∪
        {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, (fun m ω => -Z m ω) k ω)}) := measure_mono hsub
    _ ≤ P {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, Z k ω)} +
        P {ω | t ≤ TroppMatrixConcentration.lambdaMax (∑ k, (fun m ω => -Z m ω) k ω)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (d * Real.exp (-(t ^ 2 / 2) / (M * β2 + 2 * μ * t / 3))) +
        ENNReal.ofReal (d * Real.exp (-(t ^ 2 / 2) / (M * β2 + 2 * μ * t / 3))) := add_le_add t1 t2
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
end Block
end LEPP
end QuantumOnePCA369.PauliPCA
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace QuantumOnePCA369.PauliPCA
namespace LEPM
open MITMSynthesis LEP LEPS LEPP
theorem select (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (Xh : Fin (I + 1) → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ i, (Xh i).IsHermitian) (istar : Fin (I + 1))
    (hgood : ∀ i, istar ≤ i → ‖Xh i - A‖ ≤ 4 * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M))
    (hmono : ∀ i j : Fin (I + 1), i ≤ j → Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) ≤
      Real.sqrt ((2 : ℝ) ^ (j : ℕ) * βmin2 * L / M)) :
    ‖Xh (findFirstC (fun i0 => (lepOkT ch d M βmin2 L I Xh i0).val)).val - A‖ ≤
      12 * Real.sqrt ((2 : ℝ) ^ (istar : ℕ) * βmin2 * L / M) := by
  set s := fun i : Fin (I + 1) => Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hok : (lepOkT ch d M βmin2 L I Xh istar).val = true := by
    rw [lepOkT_val]
    intro i hi
    rw [opNormC_val ch _ ((hH istar).sub (hH i))]
    have h1 := hgood istar le_rfl
    have h2 := hgood i hi.le
    have h3 := hmono istar i hi.le
    calc ‖Xh istar - Xh i‖ = ‖(Xh istar - A) - (Xh i - A)‖ := by congr 1; abel
      _ ≤ ‖Xh istar - A‖ + ‖Xh i - A‖ := norm_sub_le _ _
      _ ≤ 8 * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) := by
        linarith
  obtain ⟨hok0, hle⟩ := findFirstC_spec (fun i0 => (lepOkT ch d M βmin2 L I Xh i0).val) istar hok
  set i0 := (findFirstC (fun i0 => (lepOkT ch d M βmin2 L I Xh i0).val)).val
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [lepOkT_val] at hok0
    have h1 := hok0 istar hlt
    rw [opNormC_val ch _ ((hH i0).sub (hH istar))] at h1
    have h2 := hgood istar le_rfl
    calc ‖Xh i0 - A‖ = ‖(Xh i0 - Xh istar) + (Xh istar - A)‖ := by congr 1; abel
      _ ≤ ‖Xh i0 - Xh istar‖ + ‖Xh istar - A‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · rw [heq]
    have h2 := hgood istar le_rfl
    linarith [hs0 istar]
theorem Xh_herm (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (Xs : ℕ → Matrix (Fin d) (Fin d) ℂ) (i : Fin (I + 1)) :
    (lepXhT ch d M βmin2 L I Xs i).val.IsHermitian := by
  rw [lepXhT_val]
  have hF : ∀ (g : ℝ → ℝ) (B : Matrix (Fin d) (Fin d) ℂ), (funCalcC ch g B).val.IsHermitian := by
    intro g B
    rw [funCalcC_val]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    congr 3
    funext j
    simp
  have hS : (∑ m : Fin M, (funCalcC ch (clip (Real.sqrt (M * ((2 : ℝ) ^ (i : ℕ) * βmin2) / L)))
      (Xs ((i : ℕ) * M + (m : ℕ)))).val).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun m _ => hF _ _)
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hS]
  congr 1
  simp
theorem Xh_eq (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ)
    (Xs : ℕ → Matrix (Fin d) (Fin d) ℂ) (hXs : ∀ j, (Xs j).IsHermitian) (i : Fin (I + 1)) :
    (lepXhT ch d M βmin2 L I Xs i).val = (M : ℂ)⁻¹ • ∑ m : Fin M,
      Fcl (Real.sqrt (M * ((2 : ℝ) ^ (i : ℕ) * βmin2) / L)) (Xs ((i : ℕ) * M + (m : ℕ))) := by
  rw [lepXhT_val]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [funCalcC_eq_cfc ch _ _ (hXs _)]
  rfl
theorem blk_arith (d : ℕ) (M b L β2 : ℝ) (hM : 0 < M) (hb : 0 < b) (hL : 0 < L) (hβ : 0 ≤ β2)
    (hβb : β2 ≤ b) :
    β2 / Real.sqrt (M * b / L) + (3 * M * Real.sqrt (b * L / M)) / M ≤ 4 * Real.sqrt (b * L / M) ∧
    2 * (d * Real.exp (-((3 * M * Real.sqrt (b * L / M)) ^ 2 / 2) /
      (M * β2 + 2 * Real.sqrt (M * b / L) * (3 * M * Real.sqrt (b * L / M)) / 3))) ≤
      2 * d * Real.exp (-L) := by
  set μ := Real.sqrt (M * b / L) with hμ
  set s := Real.sqrt (b * L / M) with hs
  have hμpos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hμs : μ * s = b := by
    rw [hμ, hs, ← Real.sqrt_mul (by positivity)]
    rw [show M * b / L * (b * L / M) = b ^ 2 by field_simp]
    exact Real.sqrt_sq hb.le
  have hs2 : s ^ 2 = b * L / M := Real.sq_sqrt (by positivity)
  constructor
  · have h1 : β2 / μ ≤ s := by
      rw [div_le_iff₀ hμpos]; nlinarith
    have h2 : 3 * M * s / M = 3 * s := by field_simp
    linarith
  · have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hden : M * β2 + 2 * μ * (3 * M * s) / 3 = M * β2 + 2 * M * b := by
      rw [← hμs]; ring
    have hnum : (3 * M * s) ^ 2 = 9 * M * b * L := by
      rw [mul_pow, hs2]; field_simp; ring
    rw [hden, hnum]
    have hden_pos : 0 < M * β2 + 2 * M * b := by positivity
    have : L ≤ 9 * M * b * L / 2 / (M * β2 + 2 * M * b) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left hβb hM.le]
    have hexp : Real.exp (-(9 * M * b * L / 2) / (M * β2 + 2 * M * b)) ≤ Real.exp (-L) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]; linarith
    nlinarith [Real.exp_pos (-L)]
theorem bad_bound (ch : SpectralChooser) (d M : ℕ) (βmin2 L : ℝ) (I : ℕ) [NeZero d] (hM : 1 ≤ M)
    (hLpos : 0 < L) (hb : 0 < βmin2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → Fin d → ℂ) (β2 : ℝ)
    (hX : iIndepFun X P) (hId : ∀ j, IdentDistrib (X j) (X 0) P P) (hMeas : ∀ j, Measurable (X j))
    (hHerm : ∀ j ω, (Matrix.of (X j ω)).IsHermitian)
    (hInt1 : ∀ a b, Integrable (fun ω => X 0 ω a b) P)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P)
    (hβ2 : opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2)
    (hβ0 : 0 ≤ β2) (i : Fin (I + 1)) (hbi : β2 ≤ (2 : ℝ) ^ (i : ℕ) * βmin2) :
    P {ω | 4 * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) <
      ‖(lepXhT ch d M βmin2 L I (fun j => Matrix.of (X j ω)) i).val -
        Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)‖} ≤
      ENNReal.ofReal (2 * d * Real.exp (-L)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hbpos : 0 < (2 : ℝ) ^ (i : ℕ) * βmin2 := by positivity
  obtain ⟨ar1, ar2⟩ := blk_arith d M ((2 : ℝ) ^ (i : ℕ) * βmin2) L β2 hMpos hbpos hLpos hβ0 hbi
  have hμpos : 0 < Real.sqrt (M * ((2 : ℝ) ^ (i : ℕ) * βmin2) / L) := Real.sqrt_pos.mpr (by positivity)
  have htpos : 0 < 3 * M * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) := by
    have : 0 < Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hbt := block_tail P ch (Real.sqrt (M * ((2 : ℝ) ^ (i : ℕ) * βmin2) / L)) β2
    (3 * M * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M)) hμpos hβ0 htpos M hM i X hX hId hMeas hHerm
    hInt1 hInt2 hβ2
  refine le_trans (measure_mono ?_) (le_trans hbt (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    have heq := Xh_eq ch d M βmin2 L I (fun j => Matrix.of (X j ω)) (fun j => hHerm j ω) i
    have hω' : 4 * Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) <
        ‖(lepXhT ch d M βmin2 L I (fun j => Matrix.of (X j ω)) i).val -
          Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)‖ := hω
    rw [heq] at hω'
    exact lt_of_le_of_lt ar1 hω'
  · have e : (2 : ℝ) * d * Real.exp (-L) = 2 * (d * Real.exp (-L)) := by ring
    rw [e] at ar2 ⊢
    exact ar2
theorem dlemma (d I δ : ℝ) (hd : 0 < d) (hI : 0 < I) (hδ : 0 < δ) :
    δ / (2 * I) = 2 * d * (4 * d * I / δ)⁻¹ := by
  field_simp; ring
set_option maxHeartbeats 1000000 in
theorem accuracy (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 : ℝ)
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hb : 0 < βmin2) (h8 : 8 * βmin2 ≤ βmax2)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → Fin d → ℂ) (β2 δ : ℝ)
    (hX : iIndepFun X P) (hId : ∀ j, IdentDistrib (X j) (X 0) P P) (hMeas : ∀ j, Measurable (X j))
    (hHerm : ∀ j ω, (Matrix.of (X j ω)).IsHermitian)
    (hInt1 : ∀ a b, Integrable (fun ω => X 0 ω a b) P)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P)
    (hβ2 : opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2)
    (hβmin : βmin2 ≤ β2) (hβmax : β2 ≤ βmax2) (hδ : 0 < δ) :
    P {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val -
                Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)) ≤
              1000 * Real.sqrt (β2 * Real.log (βmax2 / βmin2 * d / δ) / M)} ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans prob_le_one (by simpa using ENNReal.ofReal_le_ofReal hδ1)
  push Not at hδ1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hI3, hI1, hI4, hI2, hr8⟩ := lepskiiI_facts βmin2 βmax2 hb h8
  set I := lepskiiI βmin2 βmax2 with hIdef
  set r := βmax2 / βmin2 with hr
  set L := Real.log (4 * d * I / δ) with hLdef
  set A := Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P) with hA
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hIR : (3 : ℝ) ≤ I := by exact_mod_cast hI3
  have hβ0 : 0 ≤ β2 := by linarith
  have hgt1 : 1 < 4 * d * I / δ := by rw [lt_div_iff₀ hδ]; nlinarith
  have hLpos : 0 < L := Real.log_pos hgt1
  have hrd1 : 1 ≤ r * d / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have hlog0 : 0 ≤ Real.log (r * d / δ) := Real.log_nonneg hrd1
  have hLle : L ≤ 2 * Real.log (r * d / δ) := by
    rw [show (2 : ℝ) * Real.log (r * d / δ) = ((2 : ℕ) : ℝ) * Real.log (r * d / δ) by norm_num,
      ← Real.log_pow]
    apply Real.log_le_log (by linarith)
    rw [div_pow, div_le_div_iff₀ hδ (by positivity)]
    have : 4 * (d : ℝ) * I * δ ^ 2 ≤ (r * d) ^ 2 * δ := by
      have e1 : 4 * (d : ℝ) * I * δ ^ 2 ≤ 4 * d * I * δ := by
        have : δ ^ 2 ≤ δ := by nlinarith
        have : (0 : ℝ) ≤ 4 * d * I := by positivity
        nlinarith
      have e2 : 4 * (d : ℝ) * I * δ ≤ r ^ 2 * d * δ := by
        have : (0 : ℝ) ≤ d * δ := by positivity
        nlinarith
      have e3 : r ^ 2 * (d : ℝ) * δ ≤ (r * d) ^ 2 * δ := by
        have : (d : ℝ) ≤ d ^ 2 := by nlinarith
        have : 0 ≤ r ^ 2 * δ := by positivity
        nlinarith
      linarith
    linarith
  have hex : ∃ k, β2 ≤ (2 : ℝ) ^ k * βmin2 := ⟨I, by
    have : βmax2 = r * βmin2 := by rw [hr]; field_simp
    nlinarith⟩
  classical
  set k := Nat.find hex with hk
  have hkspec : β2 ≤ (2 : ℝ) ^ k * βmin2 := Nat.find_spec hex
  have hkI : k ≤ I := Nat.find_min' hex (by
    have : βmax2 = r * βmin2 := by rw [hr]; field_simp
    nlinarith)
  have hkb : (2 : ℝ) ^ k * βmin2 ≤ 2 * β2 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simp; linarith
    · have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this
      have e : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]; nlinarith
  set istar : Fin (I + 1) := ⟨k, by omega⟩ with histar
  set s := fun i : Fin (I + 1) => Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) with hs
  have hmono : ∀ i j : Fin (I + 1), i ≤ j → s i ≤ s j := by
    intro i j hij
    apply Real.sqrt_le_sqrt
    have : (2 : ℝ) ^ (i : ℕ) ≤ 2 ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) hij
    have : 0 ≤ βmin2 * L / M := by positivity
    have e1 : (2 : ℝ) ^ (i : ℕ) * βmin2 * L / M = 2 ^ (i : ℕ) * (βmin2 * L / M) := by ring
    have e2 : (2 : ℝ) ^ (j : ℕ) * βmin2 * L / M = 2 ^ (j : ℕ) * (βmin2 * L / M) := by ring
    rw [e1, e2]; nlinarith
  have hfinal : 12 * s istar ≤ 1000 * Real.sqrt (β2 * Real.log (r * d / δ) / M) := by
    have h1 : s istar ≤ Real.sqrt (4 * (β2 * Real.log (r * d / δ) / M)) := by
      apply Real.sqrt_le_sqrt
      show (2 : ℝ) ^ k * βmin2 * L / M ≤ 4 * (β2 * Real.log (r * d / δ) / M)
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hMpos]
      have h0 : 0 ≤ 2 * β2 := by linarith
      have := mul_le_mul hkb hLle hLpos.le h0
      linarith
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    have h2 : 0 ≤ Real.sqrt (β2 * Real.log (r * d / δ) / M) := Real.sqrt_nonneg _
    clear_value s
    linarith only [h1, h2]
  set Xh := fun (ω : Ω) (i : Fin (I + 1)) =>
    (lepXhT ch d M βmin2 L I (fun j => Matrix.of (X j ω)) i).val with hXh
  set Bad := fun i : Fin (I + 1) => {ω | istar ≤ i ∧ 4 * s i < ‖Xh ω i - A‖} with hBad
  have hsub : {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val - A) ≤
      1000 * Real.sqrt (β2 * Real.log (r * d / δ) / M)} ⊆ ⋃ i, Bad i := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_iUnion, hBad, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hn
    have hsel := select ch d M βmin2 L I (Xh ω) A (fun i => Xh_herm ch d M βmin2 L I _ i) istar hn hmono
    apply hω
    rw [lepskii_val]
    unfold opNorm
    exact le_trans hsel hfinal
  have hI0 : (0 : ℝ) < I := by linarith
  have hblock : ∀ i : Fin (I + 1), P (Bad i) ≤ ENNReal.ofReal (δ / (2 * I)) := by
    intro i
    by_cases hi : istar ≤ i
    · have hbi : β2 ≤ (2 : ℝ) ^ (i : ℕ) * βmin2 := by
        have : (2 : ℝ) ^ k ≤ 2 ^ (i : ℕ) := pow_le_pow_right₀ (by norm_num) hi
        exact le_trans hkspec (mul_le_mul_of_nonneg_right this hb.le)
      have h1 := bad_bound ch d M βmin2 L I hM hLpos hb P X β2 hX hId hMeas hHerm hInt1 hInt2 hβ2 hβ0 i hbi
      refine le_trans (measure_mono ?_) (le_trans h1 (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      · intro ω hω; exact hω.2
      · rw [hLdef, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hgt1)]
        exact (dlemma (d : ℝ) I δ (by linarith only [hdR]) hI0 hδ).symm
    · have : Bad i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun ω hω => hi (show istar ≤ i ∧ _ from hω).1)
      rw [this, measure_empty]; exact zero_le
  calc P {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val - A) ≤
        1000 * Real.sqrt (β2 * Real.log (r * d / δ) / M)}
      ≤ P (⋃ i, Bad i) := measure_mono hsub
    _ ≤ ∑ i, P (Bad i) := measure_iUnion_fintype_le P Bad
    _ ≤ ∑ _i : Fin (I + 1), ENNReal.ofReal (δ / (2 * I)) := Finset.sum_le_sum fun i _ => hblock i
    _ = ENNReal.ofReal ((I + 1) * (δ / (2 * I))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
set_option maxHeartbeats 1000000 in
theorem accuracy_loglog (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 : ℝ)
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hb : 0 < βmin2) (h8 : 8 * βmin2 ≤ βmax2)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → Fin d → ℂ) (β2 δ : ℝ)
    (hX : iIndepFun X P) (hId : ∀ j, IdentDistrib (X j) (X 0) P P) (hMeas : ∀ j, Measurable (X j))
    (hHerm : ∀ j ω, (Matrix.of (X j ω)).IsHermitian)
    (hInt1 : ∀ a b, Integrable (fun ω => X 0 ω a b) P)
    (hInt2 : ∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P)
    (hβ2 : opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2)
    (hβmin : βmin2 ≤ β2) (hβmax : β2 ≤ βmax2) (hδ : 0 < δ) :
    P {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val -
                Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)) ≤
              30 * Real.sqrt (β2 * Real.log (Real.logb 2 (βmax2 / βmin2) * d / δ) / M)} ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans prob_le_one (by simpa using ENNReal.ofReal_le_ofReal hδ1)
  push Not at hδ1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hI3, hI1, hI4, hI2, hr8⟩ := lepskiiI_facts βmin2 βmax2 hb h8
  set I := lepskiiI βmin2 βmax2 with hIdef
  set r := βmax2 / βmin2 with hr
  set L := Real.log (4 * d * I / δ) with hLdef
  set A := Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P) with hA
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hIR : (3 : ℝ) ≤ I := by exact_mod_cast hI3
  have hβ0 : 0 ≤ β2 := by linarith
  have hgt1 : 1 < 4 * d * I / δ := by rw [lt_div_iff₀ hδ]; nlinarith
  have hLpos : 0 < L := Real.log_pos hgt1
  have hlr : (3 : ℝ) ≤ Real.logb 2 r := by
    have h8r : (8 : ℝ) ≤ r := hr8
    have : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]; simp
    rw [← this]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8r
  have hIle : (I : ℝ) ≤ 2 * Real.logb 2 r := by
    have : (I : ℝ) < Real.logb 2 r + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hX3 : 3 ≤ Real.logb 2 r * d / δ := by
    rw [le_div_iff₀ hδ]; nlinarith
  have hlogX0 : 0 ≤ Real.log (Real.logb 2 r * d / δ) := Real.log_nonneg (by linarith)
  have hLle : L ≤ 3 * Real.log (Real.logb 2 r * d / δ) := by
    have h1 : 4 * d * I / δ ≤ 8 * (Real.logb 2 r * d / δ) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hδ]; nlinarith
    have h2 : L ≤ Real.log (8 * (Real.logb 2 r * d / δ)) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by linarith)] at h2
    have h3 : Real.log 8 ≤ 2 * Real.log (Real.logb 2 r * d / δ) := by
      rw [show (2 : ℝ) * Real.log (Real.logb 2 r * d / δ) = ((2 : ℕ) : ℝ) * Real.log (Real.logb 2 r * d / δ) by norm_num,
        ← Real.log_pow]
      apply Real.log_le_log (by norm_num)
      nlinarith
    linarith
  have hex : ∃ k, β2 ≤ (2 : ℝ) ^ k * βmin2 := ⟨I, by
    have : βmax2 = r * βmin2 := by rw [hr]; field_simp
    nlinarith⟩
  classical
  set k := Nat.find hex with hk
  have hkspec : β2 ≤ (2 : ℝ) ^ k * βmin2 := Nat.find_spec hex
  have hkI : k ≤ I := Nat.find_min' hex (by
    have : βmax2 = r * βmin2 := by rw [hr]; field_simp
    nlinarith)
  have hkb : (2 : ℝ) ^ k * βmin2 ≤ 2 * β2 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simp; linarith
    · have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this
      have e : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]; nlinarith
  set istar : Fin (I + 1) := ⟨k, by omega⟩ with histar
  set s := fun i : Fin (I + 1) => Real.sqrt ((2 : ℝ) ^ (i : ℕ) * βmin2 * L / M) with hs
  have hmono : ∀ i j : Fin (I + 1), i ≤ j → s i ≤ s j := by
    intro i j hij
    apply Real.sqrt_le_sqrt
    have : (2 : ℝ) ^ (i : ℕ) ≤ 2 ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) hij
    have : 0 ≤ βmin2 * L / M := by positivity
    have e1 : (2 : ℝ) ^ (i : ℕ) * βmin2 * L / M = 2 ^ (i : ℕ) * (βmin2 * L / M) := by ring
    have e2 : (2 : ℝ) ^ (j : ℕ) * βmin2 * L / M = 2 ^ (j : ℕ) * (βmin2 * L / M) := by ring
    rw [e1, e2]; nlinarith
  have hfinal : 12 * s istar ≤ 30 * Real.sqrt (β2 * Real.log (Real.logb 2 r * d / δ) / M) := by
    have h1 : s istar ≤ Real.sqrt ((5 / 2) ^ 2 * (β2 * Real.log (Real.logb 2 r * d / δ) / M)) := by
      apply Real.sqrt_le_sqrt
      show (2 : ℝ) ^ k * βmin2 * L / M ≤ (5 / 2) ^ 2 * (β2 * Real.log (Real.logb 2 r * d / δ) / M)
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hMpos]
      have h0 : 0 ≤ 2 * β2 := by linarith
      have := mul_le_mul hkb hLle hLpos.le h0
      have hb0 : 0 ≤ β2 * Real.log (Real.logb 2 r * d / δ) := mul_nonneg hβ0 hlogX0
      nlinarith
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
    have h2 : 0 ≤ Real.sqrt (β2 * Real.log (Real.logb 2 r * d / δ) / M) := Real.sqrt_nonneg _
    clear_value s
    linarith only [h1, h2]
  set Xh := fun (ω : Ω) (i : Fin (I + 1)) =>
    (lepXhT ch d M βmin2 L I (fun j => Matrix.of (X j ω)) i).val with hXh
  set Bad := fun i : Fin (I + 1) => {ω | istar ≤ i ∧ 4 * s i < ‖Xh ω i - A‖} with hBad
  have hsub : {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val - A) ≤
      30 * Real.sqrt (β2 * Real.log (Real.logb 2 r * d / δ) / M)} ⊆ ⋃ i, Bad i := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_iUnion, hBad, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hn
    have hsel := select ch d M βmin2 L I (Xh ω) A (fun i => Xh_herm ch d M βmin2 L I _ i) istar hn hmono
    apply hω
    rw [lepskii_val]
    unfold opNorm
    exact le_trans hsel hfinal
  have hI0 : (0 : ℝ) < I := by linarith
  have hblock : ∀ i : Fin (I + 1), P (Bad i) ≤ ENNReal.ofReal (δ / (2 * I)) := by
    intro i
    by_cases hi : istar ≤ i
    · have hbi : β2 ≤ (2 : ℝ) ^ (i : ℕ) * βmin2 := by
        have : (2 : ℝ) ^ k ≤ 2 ^ (i : ℕ) := pow_le_pow_right₀ (by norm_num) hi
        exact le_trans hkspec (mul_le_mul_of_nonneg_right this hb.le)
      have h1 := bad_bound ch d M βmin2 L I hM hLpos hb P X β2 hX hId hMeas hHerm hInt1 hInt2 hβ2 hβ0 i hbi
      refine le_trans (measure_mono ?_) (le_trans h1 (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      · intro ω hω; exact hω.2
      · rw [hLdef, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hgt1)]
        exact (dlemma (d : ℝ) I δ (by linarith only [hdR]) hI0 hδ).symm
    · have : Bad i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun ω hω => hi (show istar ≤ i ∧ _ from hω).1)
      rw [this, measure_empty]; exact zero_le
  calc P {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val - A) ≤
        30 * Real.sqrt (β2 * Real.log (Real.logb 2 r * d / δ) / M)}
      ≤ P (⋃ i, Bad i) := measure_mono hsub
    _ ≤ ∑ i, P (Bad i) := measure_iUnion_fintype_le P Bad
    _ ≤ ∑ _i : Fin (I + 1), ENNReal.ofReal (δ / (2 * I)) := Finset.sum_le_sum fun i _ => hblock i
    _ = ENNReal.ofReal ((I + 1) * (δ / (2 * I))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
end LEPM
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 : ℝ),
        1 ≤ d → 1 ≤ M → 0 < βmin2 → 8 * βmin2 ≤ βmax2 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℕ → Ω → Fin d → Fin d → ℂ) (β2 δ : ℝ),
          iIndepFun X P → (∀ j, IdentDistrib (X j) (X 0) P P) → (∀ j, Measurable (X j)) →
          (∀ j ω, (Matrix.of (X j ω)).IsHermitian) →
          (∀ a b, Integrable (fun ω => X 0 ω a b) P) →
          (∀ a b, Integrable (fun ω => (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b) P) →
          opNorm (Matrix.of fun a b => ∫ ω, (Matrix.of (X 0 ω) * Matrix.of (X 0 ω)) a b ∂P) ≤ β2 →
          βmin2 ≤ β2 → β2 ≤ βmax2 → 0 < δ →
          P {ω | ¬ opNorm ((lepskii ch d M βmin2 βmax2 δ (fun j => Matrix.of (X j ω))).val -
                Matrix.of (fun a b => ∫ ω', X 0 ω' a b ∂P)) ≤
              C * Real.sqrt (β2 * Real.log (Real.logb 2 (βmax2 / βmin2) * d / δ) / M)} ≤ ENNReal.ofReal δ := by
  refine ⟨30, by norm_num, ?_⟩
  intro ch d M βmin2 βmax2 hd hM hb h8 Ω _ P _ X β2 δ hX hId hMeas hHerm hInt1 hInt2 hβ2 hβmin hβmax hδ
  exact LEPM.accuracy_loglog ch d M βmin2 βmax2 hd hM hb h8 P X β2 δ hX hId hMeas hHerm hInt1 hInt2 hβ2
    hβmin hβmax hδ

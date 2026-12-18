-- Prove2me | solution 1 for SparseTCount.main_exact_sparse_qrom
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:16:02.193098+00:00
-- url     : https://prove2.me/submissions/8b9c84e9-3ec4-4090-988d-579581c14c83
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM
import Theorems.hex_1e.hex_8d.Thm_SparseTCount_theorem_3_2
import Theorems.hex_c9.hex_3f.Thm_SparseTCount_theorem_5_3
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace A8G

open SparseTCount QAlgorithms

lemma reg3_apply {n m a : ℕ} (x : Qubits n) (z : Qubits m) (w : Qubits a) (i : Fin (n + m + a)) :
    reg3 x z w i = if h : i.val < n then x ⟨i.val, h⟩ else
      if h2 : i.val < n + m then z ⟨i.val - n, by omega⟩ else w ⟨i.val - (n + m), by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [reg3, Fin.append_left]
    refine Fin.addCases (fun j₀ => ?_) (fun j₁ => ?_) j
    · simp only [Fin.append_left, Fin.coe_castAdd, j₀.isLt, dif_pos]
    · simp only [Fin.append_right, Fin.coe_castAdd, Fin.coe_natAdd]
      rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; ext; simp
  · simp only [reg3, Fin.append_right, Fin.coe_natAdd]
    rw [dif_neg (by omega), dif_neg (by omega)]
    congr 1; ext; simp

/-- Move the last ancilla to address position `n`. -/
def sig (n m a : ℕ) : Fin (n + m + (a + 1)) ≃ Fin ((n + 1) + m + a) where
  toFun i := ⟨if i.val < n then i.val else if i.val < n + m + a then i.val + 1 else n,
    by split_ifs <;> omega⟩
  invFun j := ⟨if j.val < n then j.val else if j.val = n then n + m + a else j.val - 1,
    by split_ifs <;> omega⟩
  left_inv i := by
    ext
    simp only
    split_ifs <;> omega
  right_inv j := by
    ext
    simp only
    split_ifs <;> omega

lemma snoc_apply {n : ℕ} (x : Qubits n) (b : Bool) (i : Fin (n + 1)) :
    (Fin.snoc x b : Qubits (n + 1)) i = if h : i.val < n then x ⟨i.val, h⟩ else b := by
  simp only [Fin.snoc]
  split_ifs <;> rfl

lemma reg3_sig {n m a : ℕ} (x : Qubits n) (z : Qubits m) (w : Qubits a) (b : Bool) :
    (reg3 x z (Fin.snoc w b : Qubits (a + 1))) ∘ (sig n m a).symm =
      reg3 (Fin.snoc x b : Qubits (n + 1)) z w := by
  funext j
  simp only [Function.comp_apply, reg3_apply, snoc_apply]
  simp only [sig, Equiv.coe_fn_symm_mk]
  by_cases h1 : j.val < n
  · simp [h1]
    intro h; exact absurd h (by omega)
  · by_cases h2 : j.val = n
    · simp [h2]
      intro h; exact absurd h (by omega)
    · have h3 : n < j.val := by omega
      simp only [h1, h2, if_false, dif_neg (show ¬ (j.val - 1 < n) by omega)]
      by_cases h4 : j.val < n + 1 + m
      · rw [dif_pos (show j.val - 1 < n + m by omega), dif_neg (show ¬ (j.val < n + 1) by omega),
          dif_pos h4]
        congr 1; ext; simp; omega
      · rw [dif_neg (show ¬ (j.val - 1 < n + m) by omega), dif_neg (show ¬ (j.val < n + 1) by omega),
          dif_neg h4]
        rw [dif_pos (show j.val - 1 - (n + m) < a by omega)]
        congr 1; ext; simp; omega

/-! ### Rewiring a circuit along a wire bijection -/

/-- Rewire a circuit on `N2` wires to `N1` wires along `σ : Fin N1 ≃ Fin N2`. -/
def rewire {N1 N2 : ℕ} (σ : Fin N1 ≃ Fin N2) (c : UCircuit N2) : UCircuit N1 :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans σ.symm.toEmbedding⟩

/-- Relabel basis states along `σ`. -/
def relab {N1 N2 : ℕ} (σ : Fin N1 ≃ Fin N2) : Qubits N1 ≃ Qubits N2 :=
  Equiv.arrowCongr σ (Equiv.refl Bool)

lemma relab_apply {N1 N2 : ℕ} (σ : Fin N1 ≃ Fin N2) (y : Qubits N1) :
    relab σ y = y ∘ σ.symm := rfl

lemma embedOp_rewire {k N1 N2 : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N2)
    (σ : Fin N1 ≃ Fin N2) :
    embedOp M (w.trans σ.symm.toEmbedding) = (embedOp M w).submatrix (relab σ) (relab σ) := by
  classical
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, relab_apply]
  have hiff : (∀ i : Fin N1, i ∉ Set.range (w.trans σ.symm.toEmbedding) → y i = z i) ↔
      (∀ j : Fin N2, j ∉ Set.range w → (y ∘ σ.symm) j = (z ∘ σ.symm) j) := by
    constructor
    · intro h j hj
      apply h
      rintro ⟨l, hl⟩
      apply hj
      refine ⟨l, ?_⟩
      have : σ.symm (w l) = σ.symm j := hl
      exact σ.symm.injective this
    · intro h i hi
      have := h (σ i) (fun ⟨l, hl⟩ => hi ⟨l, by simp [hl]⟩)
      simpa using this
  by_cases hc : ∀ i : Fin N1, i ∉ Set.range (w.trans σ.symm.toEmbedding) → y i = z i
  · rw [if_pos hc, if_pos (hiff.mp hc)]
    rfl
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]

lemma unitary_cons' {N : ℕ} (g : GateApp CliffT N) (c : UCircuit N) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one]

lemma rewire_unitary {N1 N2 : ℕ} (σ : Fin N1 ≃ Fin N2) (c : UCircuit N2) :
    Circuit.unitary (rewire σ c) = (Circuit.unitary c).submatrix (relab σ) (relab σ) := by
  induction c with
  | nil =>
    simp only [rewire, List.map_nil]
    show (1 : Matrix (Qubits N1) (Qubits N1) ℂ) = (1 : Matrix (Qubits N2) (Qubits N2) ℂ).submatrix _ _
    rw [Matrix.submatrix_one_equiv]
  | cons g c ih =>
    have e : rewire σ (g :: c) = ⟨g.gate, g.mem, g.wires.trans σ.symm.toEmbedding⟩ :: rewire σ c := rfl
    rw [e, unitary_cons', ih, unitary_cons']
    simp only
    rw [embedOp_rewire, Matrix.submatrix_mul_equiv]

lemma tCount_rewire {N1 N2 : ℕ} (σ : Fin N1 ≃ Fin N2) (c : UCircuit N2) :
    tCount (rewire σ c) = tCount c := by
  classical
  simp only [tCount, rewire, List.countP_map]
  rfl

/-! ### Monotonicity of the bound -/

lemma gmono (n m : ℕ) (hm : 2 ≤ m) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 ^ n) :
    x * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / x)) ≤ y * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / y)) := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsplit : Real.logb 2 ((2 : ℝ) ^ (n + 1) / x) =
      Real.logb 2 ((2 : ℝ) ^ (n + 1) / y) + Real.logb 2 (y / x) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hLy : 1 ≤ Real.logb 2 ((2 : ℝ) ^ (n + 1) / y) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) / y := by
      rw [le_div_iff₀ hy0, pow_succ]
      nlinarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 ((2 : ℝ) ^ (n + 1) / y) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have hlog : x * Real.logb 2 (y / x) ≤ 2 * (y - x) := by
    have ht : 1 ≤ y / x := by rw [le_div_iff₀ hx]; linarith
    have hl0 : 0 ≤ Real.log (y / x) := Real.log_nonneg ht
    have hl1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hb : Real.logb 2 (y / x) ≤ 2 * (y / x - 1) := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have : x * (y / x - 1) = y - x := by field_simp
    nlinarith
  rw [hsplit]
  set L := Real.logb 2 ((2 : ℝ) ^ (n + 1) / y)
  have hyx : 0 ≤ y - x := by linarith
  nlinarith

/-- `zeros (a+1) = snoc (zeros a) false`. -/
lemma zeros_snoc (a : ℕ) : (zeros (a + 1) : Qubits (a + 1)) = Fin.snoc (zeros a) false := by
  funext i
  rw [snoc_apply]
  split_ifs <;> rfl

end A8G

open SparseTCount QAlgorithms A8G in
/-- Main result (arXiv:2607.28260v2, abstract p. 1 and Table 1 p. 4; Theorems 3.2 and 5.3): the
worst-case T count of exact `s`-sparse QROM with `n`-bit addresses and `m`-bit data is
`Θ(n + min{s, √(s(m + log₂(2^{n+1}/s)))})` for all `m ≥ 2` and `4 ≤ s ≤ 2^n`. -/
theorem solution :
    ∃ C c : ℝ, 0 < c ∧
      ∀ n m s : ℕ, 2 ≤ m → 4 ≤ s → s ≤ 2 ^ n →
        (∀ d : DataVec n m, (supp d).card ≤ s →
          ∃ (a : ℕ) (W : UCircuit (n + m + a)), IsExactQROMCircuit W d Set.univ ∧
            (tCount W : ℝ) ≤
              C * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))))) ∧
        (∃ d : DataVec n m, (supp d).card ≤ s ∧
          ∀ (a : ℕ) (A : ACircuit (n + m + a)), IsAdaptiveQROM A d Set.univ 0 →
            c * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) ≤
              expTOn A (qromInputs (m := m) (a := a) Set.univ)) := by
  classical
  obtain ⟨C₂, hC₂, k, h32, -⟩ := SparseTCount.theorem_3_2
  obtain ⟨c, hc, h53⟩ := SparseTCount.theorem_5_3
  refine ⟨3 * C₂, c, hc, ?_⟩
  intro n m s hm hs4 hsN
  have hn2 : 2 ≤ n := by
    by_contra h
    push_neg at h
    have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨fun d hd => ?_, h53 n m s hn2 hm hs4 hsN⟩
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs4
  have hsNR : (s : ℝ) ≤ 2 ^ n := by exact_mod_cast hsN
  have hg0 : 0 ≤ min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))) :=
    le_min (by linarith) (Real.sqrt_nonneg _)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  rcases (show (supp d).card = 0 ∨ (supp d).card = 1 ∨ 2 ≤ (supp d).card by omega) with h0 | h1 | h2
  · -- empty support: the empty circuit
    have hdz : ∀ x, d x = zeros m := by
      intro x
      by_contra hx
      have : x ∈ supp d := by simp [supp, hx]
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this
      simp at this
    refine ⟨0, [], ?_, ?_⟩
    · intro x _ y
      show (1 : Matrix _ _ ℂ) y _ = _
      rw [hdz x, Matrix.one_apply]
    · simp only [tCount, List.countP_nil, Nat.cast_zero]
      have : 0 ≤ 3 * C₂ * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) :=
        mul_nonneg (by linarith) (by linarith)
      exact this
  · -- one-point support: a dummy address bit
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
    set d'' : DataVec (n + 1) m := fun x' => d (fun i => x' (Fin.castSucc i)) with hd''
    have hd''snoc : ∀ (x : Qubits n) (b : Bool), d'' (Fin.snoc x b) = d x := by
      intro x b
      simp only [hd'', Fin.snoc_castSucc]
    have hx₀mem : x₀ ∈ supp d := by rw [hx₀]; exact Finset.mem_singleton_self x₀
    have hdx₀ : d x₀ ≠ zeros m := by simpa [supp] using hx₀mem
    have hsub1 : ({Fin.snoc x₀ false, Fin.snoc x₀ true} : Finset (Qubits (n + 1))) ⊆ supp d'' := by
      intro x' hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx' with h | h <;> rw [h, hd''snoc] <;> exact hdx₀
    have hne : (Fin.snoc x₀ false : Qubits (n + 1)) ≠ Fin.snoc x₀ true := by
      intro h
      have := congrFun h (Fin.last n)
      simp at this
    have hcard2 : 2 ≤ (supp d'').card := by
      have := Finset.card_le_card hsub1
      rw [Finset.card_pair hne] at this
      exact this
    have hcardle : (supp d'').card ≤ 2 := by
      have hsub2 : supp d'' ⊆ Finset.univ.image (fun b : Bool => (Fin.snoc x₀ b : Qubits (n + 1))) := by
        intro x' hx'
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        have hin : (fun i => x' (Fin.castSucc i)) ∈ supp d := by simpa [supp] using hx'
        rw [hx₀, Finset.mem_singleton] at hin
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨x' (Fin.last n), ?_⟩
        rw [← hin]
        exact Fin.snoc_init_self x'
      have := Finset.card_le_card hsub2
      have h3 := Finset.card_image_le (s := (Finset.univ : Finset Bool))
        (f := fun b : Bool => (Fin.snoc x₀ b : Qubits (n + 1)))
      simp only [Finset.card_univ, Fintype.card_bool] at h3
      omega
    obtain ⟨a, W'', hW'', hT'', -⟩ := h32 (n + 1) m (supp d'') d'' rfl hcard2
    refine ⟨a + 1, rewire (sig n m a) W'', ?_, ?_⟩
    · intro x _ y
      rw [rewire_unitary, Matrix.submatrix_apply, relab_apply, relab_apply, zeros_snoc, reg3_sig]
      rw [hW'' (Fin.snoc x false) trivial (y ∘ (sig n m a).symm), hd''snoc]
      have hiff : (y ∘ (sig n m a).symm = reg3 (Fin.snoc x false) (d x) (zeros a)) ↔
          y = reg3 x (d x) (Fin.snoc (zeros a) false) := by
        rw [← reg3_sig x (d x) (zeros a) false]
        constructor
        · intro h
          apply (relab (sig n m a)).injective
          rw [relab_apply, relab_apply]
          exact h
        · intro h; rw [h]
      by_cases hy : y = reg3 x (d x) (Fin.snoc (zeros a) false)
      · rw [if_pos (hiff.mpr hy), if_pos hy]
      · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy]
    · rw [tCount_rewire]
      have hc2 : ((supp d'').card : ℝ) ≤ 2 := by exact_mod_cast hcardle
      have hmin : min ((supp d'').card : ℝ) (Real.sqrt ((supp d'').card * (m + Real.logb 2
          ((2 : ℝ) ^ (n + 1 + 1) / (supp d'').card)))) ≤ 2 := le_trans (min_le_left _ _) hc2
      have hnn : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
      rw [hnn] at hT''
      calc (tCount W'' : ℝ) ≤ C₂ * ((n : ℝ) + 1 + 2) := by
            apply le_trans hT''
            apply mul_le_mul_of_nonneg_left _ hC₂.le
            linarith
        _ ≤ 3 * C₂ * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) := by
            have : (n : ℝ) + 1 + 2 ≤ 3 * (n + min (s : ℝ)
                (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) := by linarith
            nlinarith
  · -- support of size at least two: Theorem 3.2 and monotonicity
    obtain ⟨a, W, hW, hT, -⟩ := h32 n m (supp d) d rfl h2
    refine ⟨a, W, hW, ?_⟩
    have hs'R : (2 : ℝ) ≤ (supp d).card := by exact_mod_cast h2
    have hss : ((supp d).card : ℝ) ≤ s := by exact_mod_cast hd
    have hmono := gmono n m hm ((supp d).card : ℝ) s (by linarith) hss hsNR
    have hmin : min ((supp d).card : ℝ) (Real.sqrt ((supp d).card * (m + Real.logb 2
        ((2 : ℝ) ^ (n + 1) / (supp d).card)))) ≤
        min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))) :=
      min_le_min hss (Real.sqrt_le_sqrt hmono)
    calc (tCount W : ℝ) ≤ C₂ * (n + min ((supp d).card : ℝ) (Real.sqrt ((supp d).card * (m +
          Real.logb 2 ((2 : ℝ) ^ (n + 1) / (supp d).card))))) := hT
      _ ≤ C₂ * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) := by
          apply mul_le_mul_of_nonneg_left _ hC₂.le
          linarith
      _ ≤ 3 * C₂ * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) := by
          have : 0 ≤ (n : ℝ) + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))) := by
            linarith
          nlinarith

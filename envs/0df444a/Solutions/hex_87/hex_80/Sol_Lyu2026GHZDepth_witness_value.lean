-- Prove2me | solution 1 for Lyu2026GHZDepth.witness_value
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T17:45:52.021281+00:00
-- url     : https://prove2.me/submissions/12290ca0-f236-441e-8af9-b394fe877bee

import Mathlib
import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
set_option autoImplicit false

open Finset

namespace Lyu2026GHZDepth



/-- Lemma 1 (products on block-constant strings): if `ψ` is a product over `π` and `u` is
block-constant on `π`, then `ψ(u) ψ(ū) = ψ(0^N) ψ(1^N)`. -/
theorem lemma1_block {N : ℕ} {π : QPartition N} {ψ : Vec N} (hψ : IsProductOver π ψ)
    {u : Str N} (hu : BlockConst π u) :
    ψ u * ψ (flipStr u) = ψ (zeroStr N) * ψ (oneStr N) := by
  obtain ⟨φ, hφ⟩ := hψ
  rw [hφ, hφ, hφ, hφ, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl (fun B hB => ?_)
  obtain ⟨i0, hi0⟩ := π.nonempty_of_mem_parts hB
  have hc : ∀ i ∈ B, u i = u i0 := fun i hi => hu B hB i hi i0 hi0
  cases h : u i0
  · have e1 : (fun i : B => u i) = (fun i : B => zeroStr N i) :=
      funext fun i => by simp [zeroStr, hc i i.2, h]
    have e2 : (fun i : B => flipStr u i) = (fun i : B => oneStr N i) :=
      funext fun i => by simp [flipStr, oneStr, hc i i.2, h]
    rw [e1, e2]
  · have e1 : (fun i : B => u i) = (fun i : B => oneStr N i) :=
      funext fun i => by simp [oneStr, hc i i.2, h]
    have e2 : (fun i : B => flipStr u i) = (fun i : B => zeroStr N i) :=
      funext fun i => by simp [flipStr, zeroStr, hc i i.2, h]
    rw [e1, e2, mul_comm]

/-- A cut string `z_A` is block-constant on every partition that contains the cut. -/
theorem blockConst_cutStr {N : ℕ} {π : QPartition N} {A : Finset (Fin N)} (hA : CutIn π A) :
    BlockConst π (cutStr A) := by
  intro B hB i hi j hj
  rcases hA B hB with h | h
  · simp [cutStr, h hi, h hj]
  · have hi' : i ∉ A := Finset.disjoint_left.mp h hi
    have hj' : j ∉ A := Finset.disjoint_left.mp h hj
    simp [cutStr, hi', hj']

/-- Lemma 1 for cuts: `ψ(z_A) ψ(z̄_A) = ψ(0^N) ψ(1^N)` for every cut `A ∈ π`. -/
theorem lemma1_cut {N : ℕ} {π : QPartition N} {ψ : Vec N} (hψ : IsProductOver π ψ)
    {A : Finset (Fin N)} (hA : CutIn π A) :
    ψ (cutStr A) * ψ (flipStr (cutStr A)) = ψ (zeroStr N) * ψ (oneStr N) :=
  lemma1_block hψ (blockConst_cutStr hA)

/-- For `k < N`, a partition whose blocks have at most `k` qubits has at least two blocks, so it
is a `k`-partition. -/
theorem isKPartition_of_card_le {N k : ℕ} (hk : k < N) {π : QPartition N}
    (h : ∀ B ∈ π.parts, B.card ≤ k) : IsKPartition k π := by
  refine ⟨?_, h⟩
  by_contra hc
  have hc : π.parts.card ≤ 1 := by omega
  have h1 : ∑ B ∈ π.parts, B.card ≤ π.parts.card • k := sum_le_card_nsmul _ _ _ h
  rw [π.sum_card_parts, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have : π.parts.card * k ≤ k := by
    calc π.parts.card * k ≤ 1 * k := Nat.mul_le_mul_right _ (by omega)
      _ = k := one_mul k
  omega

/-- Every `k`-partition contains a cut: a block not containing qubit `0`. -/
theorem exists_block_cut {N k : ℕ} {π : QPartition N} (hπ : IsKPartition k π) :
    ∃ B ∈ π.parts, B ∈ cutReps N ∧ CutIn π B := by
  obtain ⟨B1, hB1, B2, hB2, hne⟩ := Finset.one_lt_card.mp (show 1 < π.parts.card by have := hπ.1; omega)
  have hdisj : Disjoint B1 B2 := π.disjoint hB1 hB2 hne
  have key : ∀ B ∈ π.parts, (∀ i : Fin N, i.val = 0 → i ∉ B) → B ∈ cutReps N ∧ CutIn π B := by
    intro B hB h0
    refine ⟨?_, ?_⟩
    · simp only [cutReps, mem_filter, mem_univ, true_and]
      exact ⟨π.nonempty_of_mem_parts hB, h0⟩
    · intro C hC
      by_cases hCB : C = B
      · exact Or.inl (hCB ▸ subset_refl _)
      · exact Or.inr (π.disjoint hC hB hCB)
  by_cases h1 : ∀ i : Fin N, i.val = 0 → i ∉ B1
  · exact ⟨B1, hB1, key B1 hB1 h1⟩
  · simp only [not_forall, not_not] at h1
    obtain ⟨i, hi0, hi⟩ := h1
    refine ⟨B2, hB2, key B2 hB2 ?_⟩
    intro j hj0 hj
    have : i = j := Fin.ext (by omega)
    subst this
    exact Finset.disjoint_left.mp hdisj hi hj

/-- The all-ones vector `y = 1` is a `k`-covering (every `k`-partition contains a cut). -/
theorem isCovering_one (N k : ℕ) : IsCovering N k (fun _ => 1) := by
  classical
  refine ⟨fun _ => zero_le_one, fun π hπ => ?_⟩
  obtain ⟨B, -, hBR, hBC⟩ := exists_block_cut hπ
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.mpr ⟨B, mem_filter.mpr ⟨hBR, hBC⟩⟩

open Classical in
/-- Weak LP duality: the value of every `k`-packing is at most the value of every `k`-covering. -/
theorem weak_duality {N k : ℕ} {y : Finset (Fin N) → ℝ} {β : QPartition N → ℝ}
    (hy : IsCovering N k y) (hβ : IsPacking N k β) : packVal N k β ≤ covVal N y := by
  unfold packVal covVal
  calc ∑ π ∈ univ.filter (fun π => IsKPartition k π), β π
      ≤ ∑ π ∈ univ.filter (fun π => IsKPartition k π),
          β π * ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A := by
        apply sum_le_sum
        intro π hπ
        exact le_mul_of_one_le_right (hβ.1 π) (hy.2 π (mem_filter.mp hπ).2)
    _ = ∑ A ∈ cutReps N, y A *
          ∑ π ∈ univ.filter (fun π => IsKPartition k π ∧ CutIn π A), β π := by
        have e1 : ∀ π : QPartition N,
            β π * ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A =
              ∑ A ∈ cutReps N, if CutIn π A then β π * y A else 0 := by
          intro π
          rw [sum_filter, mul_sum]
          refine sum_congr rfl (fun A _ => ?_)
          split_ifs <;> simp
        have e2 : ∀ A : Finset (Fin N),
            y A * ∑ π ∈ univ.filter (fun π => IsKPartition k π ∧ CutIn π A), β π =
              ∑ π ∈ univ.filter (fun π => IsKPartition k π),
                if CutIn π A then β π * y A else 0 := by
          intro A
          rw [← filter_filter, sum_filter (s := univ.filter (fun π => IsKPartition k π)), mul_sum]
          refine sum_congr rfl (fun π _ => ?_)
          split_ifs <;> simp [mul_comm]
        rw [sum_congr rfl (fun π _ => e1 π), sum_comm]
        exact sum_congr rfl (fun A _ => (e2 A).symm)
    _ ≤ ∑ A ∈ cutReps N, y A := by
        apply sum_le_sum
        intro A hA
        exact mul_le_of_le_one_right (hy.1 A) (hβ.2 A hA)




/-- Entries of a mixture `∑_j w_j |ψ_j⟩⟨ψ_j|`. -/
theorem mixture_apply {N n : ℕ} (w : Fin n → ℝ) (ψ : Fin n → Vec N) (z z' : Str N) :
    (∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j)) z z' = ∑ j, ((w j : ℝ) : ℂ) * (ψ j z * star (ψ j z')) := by
  simp [Matrix.sum_apply, pureOp]

/-- Diagonal entries of a mixture: `Re σ(z) = ∑_j w_j |ψ_j(z)|²`. -/
theorem mixture_diag_re {N n : ℕ} (w : Fin n → ℝ) (ψ : Fin n → Vec N) (z : Str N) :
    ((∑ j, ((w j : ℝ) : ℂ) • pureOp (ψ j)) z z).re = ∑ j, w j * ‖ψ j z‖ ^ 2 := by
  rw [mixture_apply, Complex.re_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have h : ψ j z * star (ψ j z) = ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star (ψ j z) = (starRingEnd ℂ) (ψ j z) from rfl, Complex.mul_conj']
    push_cast; ring
  rw [h, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The per-state step of Lemma 3: for a product `ψ` over a `k`-partition and a `k`-covering `y`,
`|ψ(0^N) ψ(1^N)| ≤ ∑_A y_A |ψ(z_A)| |ψ(z̄_A)|`. -/
theorem pure_witness {N k : ℕ} {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y)
    {π : QPartition N} (hπ : IsKPartition k π) {ψ : Vec N} (hψ : IsProductOver π ψ) :
    ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ ≤
      ∑ A ∈ cutReps N, y A * (‖ψ (cutStr A)‖ * ‖ψ (flipStr (cutStr A))‖) := by
  classical
  have hS := hy.2 π hπ
  have h0 : 0 ≤ ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ := by positivity
  calc ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖
      ≤ (∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A) *
          (‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖) := le_mul_of_one_le_left h0 hS
    _ = ∑ A ∈ (cutReps N).filter (fun A => CutIn π A),
          y A * (‖ψ (cutStr A)‖ * ‖ψ (flipStr (cutStr A))‖) := by
        rw [sum_mul]
        refine sum_congr rfl (fun A hA => ?_)
        have hc := lemma1_cut hψ (mem_filter.mp hA).2
        rw [← norm_mul, ← norm_mul, hc]
    _ ≤ ∑ A ∈ cutReps N, y A * (‖ψ (cutStr A)‖ * ‖ψ (flipStr (cutStr A))‖) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro A _ _
        exact mul_nonneg (hy.1 A) (by positivity)

/-- Lemma 3 (witnesses), first inequality: every `k`-producible `σ` (with `k < N`) and every
`k`-covering `y` satisfy `|σ(0^N, 1^N)| ≤ ∑_A y_A √(σ(z_A) σ(z̄_A))`. -/
theorem lemma3_witness {N k : ℕ} (hk : k < N) {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y)
    {σ : Op N} (hσ : IsKProducible k σ) :
    ‖σ (zeroStr N) (oneStr N)‖ ≤
      ∑ A ∈ cutReps N, y A * Real.sqrt ((σ (cutStr A) (cutStr A)).re *
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) := by
  obtain ⟨n, w, ψ, π, hw0, -, -, hblk, hprod, rfl⟩ := hσ
  have hpure := fun j => pure_witness hy (isKPartition_of_card_le hk (hblk j)) (hprod j)
  rw [mixture_apply]
  calc ‖∑ j, ((w j : ℝ) : ℂ) * (ψ j (zeroStr N) * star (ψ j (oneStr N)))‖
      ≤ ∑ j, ‖((w j : ℝ) : ℂ) * (ψ j (zeroStr N) * star (ψ j (oneStr N)))‖ := norm_sum_le _ _
    _ = ∑ j, w j * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖) := by
        refine sum_congr rfl (fun j _ => ?_)
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hw0 j)]
    _ ≤ ∑ j, w j * ∑ A ∈ cutReps N, y A *
          (‖ψ j (cutStr A)‖ * ‖ψ j (flipStr (cutStr A))‖) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hpure j) (hw0 j))
    _ = ∑ A ∈ cutReps N, y A * ∑ j, (Real.sqrt (w j) * ‖ψ j (cutStr A)‖) *
          (Real.sqrt (w j) * ‖ψ j (flipStr (cutStr A))‖) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl (fun A _ => sum_congr rfl (fun j _ => ?_))
        have hs : Real.sqrt (w j) * Real.sqrt (w j) = w j := Real.mul_self_sqrt (hw0 j)
        calc w j * (y A * (‖ψ j (cutStr A)‖ * ‖ψ j (flipStr (cutStr A))‖))
            = (Real.sqrt (w j) * Real.sqrt (w j)) *
                (y A * (‖ψ j (cutStr A)‖ * ‖ψ j (flipStr (cutStr A))‖)) := by rw [hs]
          _ = _ := by ring
    _ ≤ ∑ A ∈ cutReps N, y A *
          (Real.sqrt (∑ j, (Real.sqrt (w j) * ‖ψ j (cutStr A)‖) ^ 2) *
            Real.sqrt (∑ j, (Real.sqrt (w j) * ‖ψ j (flipStr (cutStr A))‖) ^ 2)) :=
        sum_le_sum (fun A _ => mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (hy.1 A))
    _ = _ := by
        refine sum_congr rfl (fun A _ => ?_)
        rw [mixture_diag_re, mixture_diag_re]
        have e : ∀ z : Str N, ∑ j, (Real.sqrt (w j) * ‖ψ j z‖) ^ 2 = ∑ j, w j * ‖ψ j z‖ ^ 2 := by
          intro z
          refine sum_congr rfl (fun j _ => ?_)
          rw [mul_pow, Real.sq_sqrt (hw0 j)]
        rw [e, e, ← Real.sqrt_mul (sum_nonneg (fun j _ => mul_nonneg (hw0 j) (by positivity)))]

/-- `√(ab) ≤ (a + b)/2` for `a, b ≥ 0`. -/
theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg (a - b)]

/-- Lemma 3 (witnesses), second inequality: `Tr(W_y σ) ≥ 0`, i.e.
`2 Re σ(0^N, 1^N) ≤ ∑_A y_A [σ(z_A) + σ(z̄_A)]`, for every `k`-producible `σ` (`k < N`). -/
theorem lemma3_witness_re {N k : ℕ} (hk : k < N) {y : Finset (Fin N) → ℝ}
    (hy : IsCovering N k y) {σ : Op N} (hσ : IsKProducible k σ) :
    2 * (σ (zeroStr N) (oneStr N)).re ≤
      ∑ A ∈ cutReps N, y A * ((σ (cutStr A) (cutStr A)).re +
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) := by
  have hnn : ∀ z, 0 ≤ (σ z z).re := by
    obtain ⟨n, w, ψ, π, hw0, -, -, -, -, rfl⟩ := hσ
    intro z
    rw [mixture_diag_re]
    exact sum_nonneg (fun j _ => mul_nonneg (hw0 j) (by positivity))
  have h1 := lemma3_witness hk hy hσ
  have h2 : ∑ A ∈ cutReps N, y A * Real.sqrt ((σ (cutStr A) (cutStr A)).re *
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) ≤
      ∑ A ∈ cutReps N, y A * (((σ (cutStr A) (cutStr A)).re +
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) / 2) :=
    sum_le_sum (fun A _ => mul_le_mul_of_nonneg_left (sqrt_mul_le_half_add (hnn _) (hnn _))
      (hy.1 A))
  have h3 : ∑ A ∈ cutReps N, y A * (((σ (cutStr A) (cutStr A)).re +
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) / 2) =
      (∑ A ∈ cutReps N, y A * ((σ (cutStr A) (cutStr A)).re +
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re)) / 2 := by
    rw [sum_div]
    refine sum_congr rfl (fun A _ => by ring)
  have h4 := Complex.re_le_norm (σ (zeroStr N) (oneStr N))
  linarith




/-- `0^N ≠ 1^N` for `N ≥ 1`. -/
theorem zeroStr_ne_oneStr {N : ℕ} (hN : 1 ≤ N) : zeroStr N ≠ oneStr N := by
  intro h
  have := congrFun h ⟨0, by omega⟩
  simp [zeroStr, oneStr] at this

/-- Qubit `0` lies outside every cut representative. -/
theorem zero_notMem_of_cutReps {N : ℕ} {A : Finset (Fin N)} (hA : A ∈ cutReps N) (h : 0 < N) :
    (⟨0, h⟩ : Fin N) ∉ A := by
  simp only [cutReps, mem_filter, mem_univ, true_and] at hA
  exact hA.2 _ rfl

/-- Cut strings are neither `0^N` nor `1^N`, and neither are their flips. -/
theorem cutStr_ne {N : ℕ} {A : Finset (Fin N)} (hA : A ∈ cutReps N) :
    cutStr A ≠ zeroStr N ∧ cutStr A ≠ oneStr N ∧
      flipStr (cutStr A) ≠ zeroStr N ∧ flipStr (cutStr A) ≠ oneStr N := by
  have hA' := hA
  simp only [cutReps, mem_filter, mem_univ, true_and] at hA'
  obtain ⟨⟨a, ha⟩, -⟩ := hA'
  have hN : 0 < N := Fin.pos a
  have h0 := zero_notMem_of_cutReps hA hN
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun h ⟨0, hN⟩; simp [cutStr, zeroStr, h0] at this
  · have := congrFun h a; simp [cutStr, oneStr, ha] at this
  · have := congrFun h a; simp [cutStr, flipStr, zeroStr, ha] at this
  · have := congrFun h ⟨0, hN⟩; simp [cutStr, flipStr, oneStr, h0] at this

/-- The GHZ coherence of the white-noise state: `ρ(x)(0^N, 1^N) = x/2` (`N ≥ 1`). -/
theorem rhoWN_coherence {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    rhoWN N x (zeroStr N) (oneStr N) = ((x / 2 : ℝ) : ℂ) := by
  have hne := zeroStr_ne_oneStr hN
  simp only [rhoWN, Matrix.add_apply, Matrix.smul_apply, pureOp, ghz, Matrix.one_apply, hne,
    if_false, true_or, or_true, if_true, smul_eq_mul, mul_zero, add_zero]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [show star (((1 / Real.sqrt 2 : ℝ)) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) from Complex.conj_ofReal _]
  push_cast
  field_simp
  rw [← Complex.ofReal_pow, h2]
  push_cast
  ring

/-- Off the GHZ strings, the white-noise populations are `ρ(x)(z) = (1-x)/2^N`. -/
theorem rhoWN_diag_re {N : ℕ} (x : ℝ) {z : Str N} (h0 : z ≠ zeroStr N) (h1 : z ≠ oneStr N) :
    (rhoWN N x z z).re = (1 - x) / 2 ^ N := by
  simp only [rhoWN, Matrix.add_apply, Matrix.smul_apply, pureOp, ghz, h0, h1, or_self, if_false,
    zero_mul, smul_eq_mul, mul_zero, zero_add, Matrix.one_apply_eq, mul_one]
  exact Complex.ofReal_re _

/-- The witness value on `ρ(x)`: `∑_A y_A [ρ(z_A) + ρ(z̄_A)] - 2 Re ρ(0^N, 1^N) = 2 Y (1-x)/2^N - x`
with `Y = ∑_A y_A` (so `Tr(W_y ρ(x)) = 2Y(1-x)/2^N - x`). -/
theorem witness_value_arch {N : ℕ} (hN : 1 ≤ N) (x : ℝ) (y : Finset (Fin N) → ℝ) :
    ∑ A ∈ cutReps N, y A * ((rhoWN N x (cutStr A) (cutStr A)).re +
        (rhoWN N x (flipStr (cutStr A)) (flipStr (cutStr A))).re) -
      2 * (rhoWN N x (zeroStr N) (oneStr N)).re =
      2 * covVal N y * (1 - x) / 2 ^ N - x := by
  rw [rhoWN_coherence hN, Complex.ofReal_re]
  have e : ∀ A ∈ cutReps N, y A * ((rhoWN N x (cutStr A) (cutStr A)).re +
        (rhoWN N x (flipStr (cutStr A)) (flipStr (cutStr A))).re) =
      y A * (2 * (1 - x) / 2 ^ N) := by
    intro A hA
    obtain ⟨h1, h2, h3, h4⟩ := cutStr_ne hA
    rw [rhoWN_diag_re x h1 h2, rhoWN_diag_re x h3 h4]
    ring
  rw [sum_congr rfl e, ← sum_mul, covVal]
  ring

/-- Threshold algebra: for `Y ≥ 0`, `2Y(1-x)/2^N - x < 0` iff `2Y/(2^N + 2Y) < x`. -/
theorem witness_neg_iff {N : ℕ} {Y x : ℝ} (hY : 0 ≤ Y) :
    2 * Y * (1 - x) / 2 ^ N - x < 0 ↔ 2 * Y / (2 ^ N + 2 * Y) < x := by
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  have hq : (0 : ℝ) < 2 ^ N + 2 * Y := by linarith
  rw [div_lt_iff₀ hq, sub_neg, div_lt_iff₀ hp]
  constructor <;> intro h <;> nlinarith

/-- Lemma 3 applied to white noise: if a `k`-covering of value `Y` has `2Y/(2^N + 2Y) < x`,
then `ρ(x)` is not `k`-producible (`k < N`). -/
theorem not_producible_of_covering {N k : ℕ} (hk : k < N) {y : Finset (Fin N) → ℝ}
    (hy : IsCovering N k y) {x : ℝ} (hx : 2 * covVal N y / (2 ^ N + 2 * covVal N y) < x) :
    ¬ IsKProducible k (rhoWN N x) := by
  intro h
  have hN : 1 ≤ N := by omega
  have hY : 0 ≤ covVal N y := sum_nonneg (fun A _ => hy.1 A)
  have hw := lemma3_witness_re hk hy h
  have hv := witness_value_arch hN x y
  have := (witness_neg_iff hY).mpr hx
  linarith

/-- The set of covering values is nonempty and bounded below by `0`. -/
theorem covVals_nonempty (N k : ℕ) : (covVal N '' {y | IsCovering N k y}).Nonempty :=
  ⟨_, ⟨_, isCovering_one N k, rfl⟩⟩

theorem covVals_bddBelow (N k : ℕ) : BddBelow (covVal N '' {y | IsCovering N k y}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact sum_nonneg (fun A _ => hy.1 A)

/-- `Y*(N, k) ≥ 0`. -/
theorem Ystar_nonneg (N k : ℕ) : 0 ≤ Ystar N k := by
  apply le_csInf (covVals_nonempty N k)
  rintro _ ⟨y, hy, rfl⟩
  exact sum_nonneg (fun A _ => hy.1 A)

/-- `x*_k(N) < 1` (since `Y* < ∞`). -/
theorem xstar_lt_one (N k : ℕ) : xstar N k < 1 := by
  have h0 := Ystar_nonneg N k
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  unfold xstar
  rw [div_lt_one (by linarith)]
  linarith

/-- Theorem 1, "only if" half: if `ρ(x)` is `k`-producible (`k < N`), then `x ≤ x*_k(N)`. -/
theorem thm1_only_if {N k : ℕ} (hk : k < N) {x : ℝ} (h : IsKProducible k (rhoWN N x)) :
    x ≤ xstar N k := by
  have hN : 1 ≤ N := by omega
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  -- every covering value `Y` gives `x 2^N ≤ 2 Y (1 - x)`
  have key : ∀ Y ∈ covVal N '' {y | IsCovering N k y}, x * 2 ^ N ≤ 2 * Y * (1 - x) := by
    rintro _ ⟨y, hy, rfl⟩
    have hY : 0 ≤ covVal N y := sum_nonneg (fun A _ => hy.1 A)
    have hn : ¬ 2 * covVal N y / (2 ^ N + 2 * covVal N y) < x :=
      fun hx => not_producible_of_covering hk hy hx h
    rw [← witness_neg_iff hY] at hn
    push Not at hn
    rw [le_sub_iff_add_le, zero_add, le_div_iff₀ hp] at hn
    linarith
  have hx1 : x < 1 := by
    by_contra hc
    have := key _ ⟨_, isCovering_one N k, rfl⟩
    have hv : 0 ≤ covVal N (fun _ => 1) := sum_nonneg (fun _ _ => zero_le_one)
    nlinarith [mul_nonneg hv (show 0 ≤ x - 1 by linarith)]
  have hstar : x * 2 ^ N ≤ 2 * Ystar N k * (1 - x) := by
    have hl : x * 2 ^ N / (2 * (1 - x)) ≤ Ystar N k := by
      apply le_csInf (covVals_nonempty N k)
      intro Y hY
      rw [div_le_iff₀ (by linarith)]
      linarith [key Y hY]
    rw [div_le_iff₀ (by linarith)] at hl
    linarith
  have h0 := Ystar_nonneg N k
  unfold xstar
  rw [le_div_iff₀ (by linarith)]
  linarith




/-- There are `2^{N-1} - 1` nontrivial unordered cuts (`N ≥ 1`). -/
theorem card_cutReps {N : ℕ} (hN : 1 ≤ N) : (cutReps N).card = 2 ^ (N - 1) - 1 := by
  set z0 : Fin N := ⟨0, by omega⟩
  have e : cutReps N = ((univ.erase z0).powerset).erase ∅ := by
    ext A
    simp only [cutReps, mem_filter, mem_univ, true_and, mem_erase, mem_powerset, ne_eq,
      ← nonempty_iff_ne_empty]
    constructor
    · rintro ⟨hne, h0⟩
      refine ⟨hne, fun i hi => mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      rintro rfl
      exact h0 z0 rfl hi
    · rintro ⟨hne, hsub⟩
      refine ⟨hne, fun i hi hiA => ?_⟩
      have : i = z0 := Fin.ext hi
      exact (mem_erase.mp (hsub hiA)).1 this
  rw [e, card_erase_of_mem (empty_mem_powerset _), card_powerset,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- The partition into single qubits is a `1`-partition for `N ≥ 2`, and contains every cut. -/
theorem isKPartition_bot {N : ℕ} (hN : 2 ≤ N) : IsKPartition 1 (⊥ : QPartition N) := by
  refine ⟨?_, ?_⟩
  · rw [Finpartition.parts_bot, card_map, card_univ, Fintype.card_fin]
    exact hN
  · intro B hB
    rw [Finpartition.parts_bot, mem_map] at hB
    obtain ⟨i, -, rfl⟩ := hB
    simp

/-- In a partition whose blocks have at most one qubit, every set is a union of blocks. -/
theorem cutIn_of_card_le_one {N : ℕ} {π : QPartition N} (h : ∀ B ∈ π.parts, B.card ≤ 1)
    (A : Finset (Fin N)) : CutIn π A := by
  intro B hB
  obtain ⟨b, hb⟩ := π.nonempty_of_mem_parts hB
  have hall : ∀ x ∈ B, x = b := fun x hx => Finset.card_le_one.mp (h B hB) x hx b hb
  by_cases hbA : b ∈ A
  · exact Or.inl (fun x hx => (hall x hx) ▸ hbA)
  · exact Or.inr (Finset.disjoint_left.mpr (fun x hx hxA => hbA ((hall x hx) ▸ hxA)))

/-- `Y*(N, 1) = 1` (`N ≥ 2`): full separability. -/
theorem Ystar_one {N : ℕ} (hN : 2 ≤ N) : Ystar N 1 = 1 := by
  classical
  set A0 : Finset (Fin N) := {⟨1, by omega⟩}
  have hA0 : A0 ∈ cutReps N := by
    simp only [cutReps, mem_filter, mem_univ, true_and, A0, singleton_nonempty, mem_singleton]
    intro i hi h
    subst h
    simp at hi
  set y0 : Finset (Fin N) → ℝ := fun A => if A = A0 then 1 else 0
  have hy0 : IsCovering N 1 y0 := by
    refine ⟨fun A => by simp only [y0]; split_ifs <;> norm_num, fun π hπ => ?_⟩
    have hmem : A0 ∈ (cutReps N).filter (fun A => CutIn π A) :=
      mem_filter.mpr ⟨hA0, cutIn_of_card_le_one hπ.2 A0⟩
    rw [sum_ite_eq' _ A0, if_pos hmem]
  have hv : covVal N y0 = 1 := by
    simp only [covVal, y0]
    rw [sum_ite_eq' _ A0, if_pos hA0]
  apply le_antisymm
  · rw [← hv]
    exact csInf_le (covVals_bddBelow N 1) ⟨y0, hy0, rfl⟩
  · apply le_csInf (covVals_nonempty N 1)
    rintro _ ⟨y, hy, rfl⟩
    have h := hy.2 ⊥ (isKPartition_bot hN)
    have hf : (cutReps N).filter (fun A => CutIn (⊥ : QPartition N) A) = cutReps N :=
      filter_true_of_mem (fun A _ => cutIn_of_card_le_one (isKPartition_bot hN).2 A)
    rw [hf] at h
    exact h

/-- `x*_1(N) = 1/(2^{N-1} + 1)` (`N ≥ 2`), the full-separability threshold of Dür and Cirac. -/
theorem xstar_one {N : ℕ} (hN : 2 ≤ N) : xstar N 1 = 1 / (2 ^ (N - 1) + 1) := by
  have h2 : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  unfold xstar
  rw [Ystar_one hN, h2]
  have : (0 : ℝ) < 2 ^ (N - 1) := by positivity
  field_simp

/-- The bipartition `{A, Aᶜ}` of the qubits, for a cut representative `A`. -/
def bipart {N : ℕ} (A : Finset (Fin N)) (hA : A ∈ cutReps N) : QPartition N :=
  Finpartition.ofErase {A, univ \ A}
    (by
      have hne : A ≠ univ \ A := by
        obtain ⟨a, ha⟩ := (mem_filter.mp hA).2.1
        intro h
        have := h ▸ ha
        simp at this
        exact this ha
      rw [supIndep_pair hne]
      exact disjoint_sdiff)
    (by simp)

theorem bipart_parts {N : ℕ} (A : Finset (Fin N)) (hA : A ∈ cutReps N) :
    (bipart A hA).parts = {A, univ \ A} := by
  have hN : 0 < N := Fin.pos (mem_filter.mp hA).2.1.choose
  have h0 := zero_notMem_of_cutReps hA hN
  unfold bipart Finpartition.ofErase
  simp only
  apply erase_eq_of_notMem
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (mem_filter.mp hA).2.1
    rw [← h] at this
    exact not_nonempty_empty this
  · have : (⟨0, hN⟩ : Fin N) ∈ univ \ A := by simp [h0]
    rw [← h] at this
    simp at this

/-- The only cut that belongs to the bipartition `{A, Aᶜ}` is `A` itself. -/
theorem cutIn_bipart_iff {N : ℕ} {A C : Finset (Fin N)} (hA : A ∈ cutReps N)
    (hC : C ∈ cutReps N) : CutIn (bipart A hA) C ↔ C = A := by
  have hN : 0 < N := Fin.pos (mem_filter.mp hA).2.1.choose
  constructor
  · intro h
    have h1 := h (univ \ A) (by rw [bipart_parts]; simp)
    have h2 := h A (by rw [bipart_parts]; simp)
    have hCsub : C ⊆ A := by
      rcases h1 with h1 | h1
      · exfalso
        have : (⟨0, hN⟩ : Fin N) ∈ C := h1 (by simp [zero_notMem_of_cutReps hA hN])
        exact zero_notMem_of_cutReps hC hN this
      · intro c hc
        by_contra hcA
        exact Finset.disjoint_left.mp h1 (by simp [hcA]) hc
    rcases h2 with h2 | h2
    · exact subset_antisymm hCsub h2
    · exfalso
      obtain ⟨c, hc⟩ := (mem_filter.mp hC).2.1
      exact Finset.disjoint_left.mp h2 (hCsub hc) hc
  · rintro rfl
    intro B hB
    rw [bipart_parts] at hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact Or.inl (subset_refl _)
    · exact Or.inr sdiff_disjoint

/-- The bipartition `{A, Aᶜ}` is an `(N-1)`-partition. -/
theorem isKPartition_bipart {N : ℕ} (A : Finset (Fin N)) (hA : A ∈ cutReps N) :
    IsKPartition (N - 1) (bipart A hA) := by
  have hN : 0 < N := Fin.pos (mem_filter.mp hA).2.1.choose
  have h0 := zero_notMem_of_cutReps hA hN
  have hne : A.Nonempty := (mem_filter.mp hA).2.1
  rw [IsKPartition, bipart_parts]
  have hAc : A ≠ univ \ A := by
    obtain ⟨a, ha⟩ := hne
    intro h
    have := h ▸ ha
    simp at this
    exact this ha
  refine ⟨by rw [card_pair hAc], ?_⟩
  intro B hB
  simp only [mem_insert, mem_singleton] at hB
  have hlt : A.card < N := by
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A, fun h => h0 (h ▸ mem_univ _)⟩)
    simpa using this
  rcases hB with rfl | rfl
  · omega
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := hne.card_pos
    omega

/-- `Y*(N, N-1) = 2^{N-1} - 1` (`N ≥ 2`): biseparability. -/
theorem Ystar_bisep {N : ℕ} (hN : 2 ≤ N) : Ystar N (N - 1) = 2 ^ (N - 1) - 1 := by
  classical
  have hcard : ((cutReps N).card : ℝ) = 2 ^ (N - 1) - 1 := by
    rw [card_cutReps (by omega), Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  apply le_antisymm
  · have hv : covVal N (fun _ => 1) = 2 ^ (N - 1) - 1 := by
      rw [covVal, sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [← hv]
    exact csInf_le (covVals_bddBelow N _) ⟨_, isCovering_one N _, rfl⟩
  · apply le_csInf (covVals_nonempty N _)
    rintro _ ⟨y, hy, rfl⟩
    rw [← hcard, covVal, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    apply sum_le_sum
    intro A hA
    have h := hy.2 (bipart A hA) (isKPartition_bipart A hA)
    have hf : (cutReps N).filter (fun C => CutIn (bipart A hA) C) = {A} := by
      ext C
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hC, hc⟩
        exact (cutIn_bipart_iff hA hC).mp hc
      · rintro rfl
        exact ⟨hA, (cutIn_bipart_iff hA hA).mpr rfl⟩
    rw [hf, sum_singleton] at h
    exact h

/-- `x*_{N-1}(N) = (2^{N-1} - 1)/(2^N - 1)` (`N ≥ 2`), the biseparability threshold of Gühne and
Seevinck. -/
theorem xstar_bisep {N : ℕ} (hN : 2 ≤ N) :
    xstar N (N - 1) = (2 ^ (N - 1) - 1) / (2 ^ N - 1) := by
  have h2 : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : (1 : ℝ) ≤ 2 ^ (N - 1) := one_le_pow₀ (by norm_num)
  unfold xstar
  rw [Ystar_bisep hN, h2]
  have hd : (2 : ℝ) * 2 ^ (N - 1) - 1 ≠ 0 := by linarith
  have hd2 : (2 : ℝ) * 2 ^ (N - 1) + 2 * (2 ^ (N - 1) - 1) ≠ 0 := by linarith
  rw [div_eq_div_iff hd2 hd]
  ring




/-- `Y*(N, k)` is at most the value of any `k`-covering. -/
theorem Ystar_le_covVal {N k : ℕ} {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y) :
    Ystar N k ≤ covVal N y :=
  csInf_le (covVals_bddBelow N k) ⟨y, hy, rfl⟩

/-- `Y*(N, k)` is at least the value of any `k`-packing (weak duality). -/
theorem packVal_le_Ystar {N k : ℕ} {β : QPartition N → ℝ} (hβ : IsPacking N k β) :
    packVal N k β ≤ Ystar N k := by
  apply le_csInf (covVals_nonempty N k)
  rintro _ ⟨y, hy, rfl⟩
  exact weak_duality hy hβ

/-- A block is a union of blocks. -/
theorem cutIn_part {N : ℕ} {π : QPartition N} {B : Finset (Fin N)} (hB : B ∈ π.parts) :
    CutIn π B := by
  intro C hC
  by_cases h : C = B
  · exact Or.inl (h ▸ subset_refl _)
  · exact Or.inr (π.disjoint hC hB h)

/-- The complement of a union of blocks is a union of blocks. -/
theorem cutIn_compl {N : ℕ} {π : QPartition N} {A : Finset (Fin N)} (hA : CutIn π A) :
    CutIn π (univ \ A) := by
  intro C hC
  rcases hA C hC with h | h
  · exact Or.inr (disjoint_of_subset_left h disjoint_sdiff)
  · exact Or.inl (fun c hc => mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp h hc⟩)

/-- A union of two unions of blocks is a union of blocks. -/
theorem cutIn_union {N : ℕ} {π : QPartition N} {A A' : Finset (Fin N)} (hA : CutIn π A)
    (hA' : CutIn π A') : CutIn π (A ∪ A') := by
  intro C hC
  rcases hA C hC with h | h
  · exact Or.inl (subset_union_left.trans' h)
  · rcases hA' C hC with h' | h'
    · exact Or.inl (subset_union_right.trans' h')
    · exact Or.inr (disjoint_union_right.mpr ⟨h, h'⟩)

/-- If `A ⊆ C ⊆ B`-style data: one block containing qubit `0` gives a cut representative from
its complement. -/
theorem compl_mem_cutReps {N : ℕ} {S : Finset (Fin N)} (h0 : ∃ i ∈ S, i.val = 0)
    (hne : (univ \ S).Nonempty) : univ \ S ∈ cutReps N := by
  simp only [cutReps, mem_filter, mem_univ, true_and]
  refine ⟨hne, fun i hi hiS => ?_⟩
  obtain ⟨j, hj, hj0⟩ := h0
  have : i = j := Fin.ext (by omega)
  subst this
  exact (mem_sdiff.mp hiS).2 hj

/-- Lemma 5 (small-cut covering): weight `1` on the cuts of size at most `g = ⌊N/m⌋`,
`m = ⌈N/k⌉`, and `0` on the others, is a `k`-covering (`k ≥ 1`). -/
theorem lemma5_smallcut {N k : ℕ} (hk : 1 ≤ k) :
    IsCovering N k (fun A => if cutSize A ≤ N / minBlocks N k then 1 else 0) := by
  classical
  refine ⟨fun A => by dsimp only; split_ifs <;> norm_num, fun π hπ => ?_⟩
  set c := π.parts.card
  have hsum := π.sum_card_parts
  rw [card_univ, Fintype.card_fin] at hsum
  have hNc : N ≤ c * k := by
    have := sum_le_card_nsmul π.parts card k hπ.2
    rw [hsum, smul_eq_mul] at this
    exact this
  have hm : minBlocks N k ≤ c := by
    unfold minBlocks
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    rw [mul_comm] at hNc
    omega
  have hpne : π.parts.Nonempty := card_pos.mp (by have := hπ.1; omega)
  obtain ⟨B, hB, hBmin⟩ := exists_min_image π.parts card hpne
  have hBc : B.card * c ≤ N := by
    have := card_nsmul_le_sum π.parts card B.card hBmin
    rw [hsum, smul_eq_mul] at this
    linarith [mul_comm c B.card]
  have hBne : B.Nonempty := π.nonempty_of_mem_parts hB
  have hN : 0 < N := by
    have h2c : 2 ≤ c := hπ.1
    have := Nat.mul_le_mul hBne.card_pos h2c
    omega
  have hm0 : 0 < minBlocks N k := by
    unfold minBlocks
    exact Nat.div_pos (by omega) (by omega)
  have hBg : B.card ≤ N / minBlocks N k :=
    le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr hBc) (Nat.div_le_div_left hm hm0)
  -- the cut that splits off `B`
  have key : ∃ A ∈ cutReps N, CutIn π A ∧ cutSize A ≤ B.card := by
    by_cases h0 : ∀ i : Fin N, i.val = 0 → i ∉ B
    · refine ⟨B, ?_, cutIn_part hB, min_le_left _ _⟩
      simp only [cutReps, mem_filter, mem_univ, true_and]
      exact ⟨hBne, h0⟩
    · simp only [not_forall, not_not] at h0
      obtain ⟨i, hi0, hiB⟩ := h0
      obtain ⟨B1, hB1, B2, hB2, hne⟩ := Finset.one_lt_card.mp
        (show 1 < π.parts.card by have := hπ.1; omega)
      have hother : ∃ D ∈ π.parts, D ≠ B := by
        by_cases h1 : B1 = B
        · exact ⟨B2, hB2, fun h => hne (h1.trans h.symm)⟩
        · exact ⟨B1, hB1, h1⟩
      obtain ⟨D, hD, hDB⟩ := hother
      obtain ⟨d, hd⟩ := π.nonempty_of_mem_parts hD
      have hdB : d ∉ B := Finset.disjoint_left.mp (π.disjoint hD hB hDB) hd
      refine ⟨univ \ B, compl_mem_cutReps ⟨i, hiB, hi0⟩ ⟨d, by simp [hdB]⟩,
        cutIn_compl (cutIn_part hB), ?_⟩
      unfold cutSize
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have : B.card ≤ N := by
        have := card_le_univ B
        simpa using this
      omega
  obtain ⟨A, hA, hAc, hAs⟩ := key
  have hmem : A ∈ (cutReps N).filter (fun A => CutIn π A) := mem_filter.mpr ⟨hA, hAc⟩
  have h1 := single_le_sum (f := fun A : Finset (Fin N) =>
    if cutSize A ≤ N / minBlocks N k then (1 : ℝ) else 0)
    (fun A _ => by split_ifs <;> norm_num) hmem
  rw [if_pos (le_trans hAs hBg)] at h1
  exact h1

/-- Bipartition lower bound: every cut whose two sides both have at most `k` qubits is the only
cut of a `k`-partition (the bipartition itself), so `Y*(N, k)` is at least the number of such
cuts. -/
theorem Ystar_ge_balanced {N k : ℕ} :
    (((cutReps N).filter (fun A => A.card ≤ k ∧ N - A.card ≤ k)).card : ℝ) ≤ Ystar N k := by
  classical
  apply le_csInf (covVals_nonempty N k)
  rintro _ ⟨y, hy, rfl⟩
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, covVal]
  calc ∑ A ∈ (cutReps N).filter (fun A => A.card ≤ k ∧ N - A.card ≤ k), (1 : ℝ)
      ≤ ∑ A ∈ (cutReps N).filter (fun A => A.card ≤ k ∧ N - A.card ≤ k), y A := by
        apply sum_le_sum
        intro A hAf
        obtain ⟨hA, hk1, hk2⟩ := mem_filter.mp hAf
        have hK : IsKPartition k (bipart A hA) := by
          refine ⟨(isKPartition_bipart A hA).1, ?_⟩
          intro B hB
          rw [bipart_parts] at hB
          simp only [mem_insert, mem_singleton] at hB
          rcases hB with rfl | rfl
          · exact hk1
          · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            exact hk2
        have h := hy.2 (bipart A hA) hK
        have hf : (cutReps N).filter (fun C => CutIn (bipart A hA) C) = {A} := by
          ext C
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hC, hc⟩
            exact (cutIn_bipart_iff hA hC).mp hc
          · rintro rfl
            exact ⟨hA, (cutIn_bipart_iff hA hA).mpr rfl⟩
        rw [hf, sum_singleton] at h
        exact h
    _ ≤ ∑ A ∈ cutReps N, y A :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A _ _ => hy.1 A)

/-- Every `2`-partition of four qubits contains a `2|2` cut. -/
theorem exists_two_two_cut {π : QPartition 4} (hπ : IsKPartition 2 π) :
    ∃ A ∈ cutReps 4, A.card = 2 ∧ CutIn π A := by
  have hcardB : ∀ B ∈ π.parts, 1 ≤ B.card := fun B hB => (π.nonempty_of_mem_parts hB).card_pos
  obtain ⟨B0, hB0, h0⟩ := π.exists_mem (mem_univ (0 : Fin 4))
  have hB0le := hπ.2 B0 hB0
  have hcard_compl : ∀ S : Finset (Fin 4), (univ \ S).card = 4 - S.card := fun S => by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  by_cases h2 : B0.card = 2
  · refine ⟨univ \ B0, compl_mem_cutReps ⟨0, h0, rfl⟩ ?_, by rw [hcard_compl, h2],
      cutIn_compl (cutIn_part hB0)⟩
    exact card_pos.mp (by rw [hcard_compl, h2]; norm_num)
  · have h1 : B0.card = 1 := by have := hcardB B0 hB0; omega
    have hB0eq : B0 = {0} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      rw [ha] at h0 ⊢
      rw [mem_singleton.mp h0]
    obtain ⟨C, hC, h1C⟩ := π.exists_mem (mem_univ (1 : Fin 4))
    have hCB : C ≠ B0 := by
      intro h
      rw [h, hB0eq] at h1C
      exact absurd (mem_singleton.mp h1C) (by decide)
    have hdisj : Disjoint C B0 := π.disjoint hC hB0 hCB
    have h0C : (0 : Fin 4) ∉ C := fun h => Finset.disjoint_left.mp hdisj h h0
    have hCle := hπ.2 C hC
    by_cases hC2 : C.card = 2
    · refine ⟨C, ?_, hC2, cutIn_part hC⟩
      simp only [cutReps, mem_filter, mem_univ, true_and]
      refine ⟨⟨1, h1C⟩, fun i hi hiC => h0C ?_⟩
      have : i = 0 := Fin.ext hi
      rwa [this] at hiC
    · have hC1 : C.card = 1 := by have := hcardB C hC; omega
      have hU : (B0 ∪ C).card = 2 := by
        rw [card_union_of_disjoint hdisj.symm, h1, hC1]
      refine ⟨univ \ (B0 ∪ C), compl_mem_cutReps ⟨0, mem_union_left _ h0, rfl⟩ ?_,
        by rw [hcard_compl, hU], cutIn_compl (cutIn_union (cutIn_part hB0) (cutIn_part hC))⟩
      exact card_pos.mp (by rw [hcard_compl, hU]; norm_num)

/-- Worked example: `Y*(4, 2) = 3` (weight 1 on each `2|2` cut covers, and the three pairings
force it). -/
theorem Ystar_four_two : Ystar 4 2 = 3 := by
  classical
  apply le_antisymm
  · have hy : IsCovering 4 2 (fun A => if A.card = 2 then 1 else 0) := by
      refine ⟨fun A => by dsimp only; split_ifs <;> norm_num, fun π hπ => ?_⟩
      obtain ⟨A, hA, hA2, hAc⟩ := exists_two_two_cut hπ
      have h1 := single_le_sum (f := fun A : Finset (Fin 4) => if A.card = 2 then (1 : ℝ) else 0)
        (fun A _ => by split_ifs <;> norm_num) (mem_filter.mpr ⟨hA, hAc⟩)
      simp only [hA2, if_true] at h1
      exact h1
    have hv : covVal 4 (fun A => if A.card = 2 then 1 else 0) = 3 := by
      rw [covVal, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : ((cutReps 4).filter (fun A => A.card = 2)).card = 3 := by decide
      rw [this]
      norm_num
    rw [← hv]
    exact Ystar_le_covVal hy
  · have h := @Ystar_ge_balanced 4 2
    have : ((cutReps 4).filter (fun A => A.card ≤ 2 ∧ 4 - A.card ≤ 2)).card = 3 := by decide
    rw [this] at h
    exact_mod_cast h

/-- Worked example: `x*_2(4) = 3/11`. -/
theorem xstar_four_two : xstar 4 2 = 3 / 11 := by
  unfold xstar
  rw [Ystar_four_two]
  norm_num




open Classical in
/-- A partition with `m` blocks contains exactly `2^{m-1} - 1` cuts (`N ≥ 1`). -/
theorem card_cuts_in_partition {N : ℕ} (hN : 1 ≤ N) (π : QPartition N) :
    ((cutReps N).filter (fun A => CutIn π A)).card = 2 ^ (π.parts.card - 1) - 1 := by
  obtain ⟨B0, hB0, h0⟩ := π.exists_mem (mem_univ (⟨0, by omega⟩ : Fin N))
  have hD : (((π.parts.erase B0).powerset).erase ∅).card = 2 ^ (π.parts.card - 1) - 1 := by
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_erase_of_mem hB0]
  rw [← hD]
  symm
  apply card_bij (fun S _ => S.sup id)
  · intro S hS
    obtain ⟨hSne, hSsub⟩ := mem_erase.mp hS
    rw [mem_powerset] at hSsub
    obtain ⟨P, hP⟩ := nonempty_iff_ne_empty.mpr hSne
    have hPp : P ∈ π.parts := (mem_erase.mp (hSsub hP)).2
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [cutReps, mem_filter, mem_univ, true_and]
      refine ⟨?_, fun i hi hiS => ?_⟩
      · obtain ⟨p, hp⟩ := π.nonempty_of_mem_parts hPp
        exact ⟨p, mem_sup.mpr ⟨P, hP, hp⟩⟩
      · obtain ⟨Q, hQ, hiQ⟩ := mem_sup.mp hiS
        have hQ' := mem_erase.mp (hSsub hQ)
        have : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [this] at hiQ
        exact hQ'.1 (π.eq_of_mem_parts hQ'.2 hB0 hiQ h0)
    · intro C hC
      by_cases hCS : C ∈ S
      · exact Or.inl (le_sup (f := id) hCS)
      · refine Or.inr (Finset.disjoint_sup_right.mpr (fun Q hQ => ?_))
        exact π.disjoint hC (mem_erase.mp (hSsub hQ)).2 (fun h => hCS (h ▸ hQ))
  · intro S hS S' hS' heq
    have hsub : ∀ T T' : Finset (Finset (Fin N)), T ⊆ π.parts → T' ⊆ π.parts →
        T.sup id = T'.sup id → T ⊆ T' := by
      intro T T' hT hT' he P hP
      obtain ⟨p, hp⟩ := π.nonempty_of_mem_parts (hT hP)
      have : p ∈ T'.sup id := he ▸ mem_sup.mpr ⟨P, hP, hp⟩
      obtain ⟨P', hP', hp'⟩ := mem_sup.mp this
      rwa [π.eq_of_mem_parts (hT hP) (hT' hP') hp hp']
    have hS1 : S ⊆ π.parts :=
      (mem_powerset.mp (mem_erase.mp hS).2).trans (erase_subset _ _)
    have hS2 : S' ⊆ π.parts :=
      (mem_powerset.mp (mem_erase.mp hS').2).trans (erase_subset _ _)
    exact subset_antisymm (hsub S S' hS1 hS2 heq) (hsub S' S hS2 hS1 heq.symm)
  · intro A hA
    obtain ⟨hAR, hAc⟩ := mem_filter.mp hA
    have hAR' := hAR
    simp only [cutReps, mem_filter, mem_univ, true_and] at hAR'
    obtain ⟨⟨a, ha⟩, hA0⟩ := hAR'
    have h0A : (⟨0, by omega⟩ : Fin N) ∉ A := hA0 _ rfl
    refine ⟨π.parts.filter (fun P => P ⊆ A), ?_, ?_⟩
    · refine mem_erase.mpr ⟨?_, mem_powerset.mpr (fun P hP => ?_)⟩
      · obtain ⟨P, hP, haP⟩ := π.exists_mem (mem_univ a)
        have : P ⊆ A := (hAc P hP).resolve_right
          (fun hd => Finset.disjoint_left.mp hd haP ha)
        exact nonempty_iff_ne_empty.mp ⟨P, mem_filter.mpr ⟨hP, this⟩⟩
      · obtain ⟨hP, hPA⟩ := mem_filter.mp hP
        refine mem_erase.mpr ⟨fun h => h0A (hPA (h ▸ h0)), hP⟩
    · apply subset_antisymm
      · exact Finset.sup_le (fun P hP => (mem_filter.mp hP).2)
      · intro b hb
        obtain ⟨P, hP, hbP⟩ := π.exists_mem (mem_univ b)
        have : P ⊆ A := (hAc P hP).resolve_right
          (fun hd => Finset.disjoint_left.mp hd hbP hb)
        exact mem_sup.mpr ⟨P, mem_filter.mpr ⟨hP, this⟩, hbP⟩

/-- A `k`-partition has at least `m = ⌈N/k⌉` blocks (`k ≥ 1`). -/
theorem minBlocks_le_card {N k : ℕ} (hk : 1 ≤ k) {π : QPartition N}
    (h : ∀ B ∈ π.parts, B.card ≤ k) : minBlocks N k ≤ π.parts.card := by
  have hsum := π.sum_card_parts
  rw [card_univ, Fintype.card_fin] at hsum
  have hNc : N ≤ π.parts.card * k := by
    have := sum_le_card_nsmul π.parts card k h
    rw [hsum, smul_eq_mul] at this
    exact this
  unfold minBlocks
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  rw [mul_comm] at hNc
  omega

/-- For `1 ≤ k < N`, `m = ⌈N/k⌉ ≥ 2`. -/
theorem two_le_minBlocks {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) : 2 ≤ minBlocks N k := by
  unfold minBlocks
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- Uniform weights `y_A = 1/(2^{m-1} - 1)`, `m = ⌈N/k⌉`, form a `k`-covering (`1 ≤ k < N`),
since every `k`-partition has at least `m` blocks and so at least `2^{m-1} - 1` cuts
(Hong, Gao and Yan). -/
theorem uniform_isCovering {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    IsCovering N k (fun _ => 1 / ((2 : ℝ) ^ (minBlocks N k - 1) - 1)) := by
  classical
  have hm := two_le_minBlocks hk hkN
  have hpos : (0 : ℝ) < 2 ^ (minBlocks N k - 1) - 1 := by
    have : (2 : ℝ) ≤ 2 ^ (minBlocks N k - 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (minBlocks N k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨fun _ => le_of_lt (by positivity), fun π hπ => ?_⟩
  rw [sum_const, nsmul_eq_mul, card_cuts_in_partition (by omega), mul_one_div,
    le_div_iff₀ hpos, one_mul]
  have hc := minBlocks_le_card hk hπ.2
  have hc2 : 2 ≤ π.parts.card := hπ.1
  have hle : (2 : ℕ) ^ (minBlocks N k - 1) ≤ 2 ^ (π.parts.card - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ (2 : ℕ) ^ (π.parts.card - 1) := Nat.one_le_two_pow
  rw [Nat.cast_sub h1]
  push_cast
  have : ((2 : ℕ) ^ (minBlocks N k - 1) : ℝ) ≤ ((2 : ℕ) ^ (π.parts.card - 1) : ℝ) := by
    exact_mod_cast hle
  push_cast at this
  linarith

end Lyu2026GHZDepth



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Lyu2026GHZDepth in
theorem solution {N : ℕ} (hN : 1 ≤ N) (x : ℝ) (y : Finset (Fin N) → ℝ) :
    ∑ A ∈ cutReps N, y A * ((rhoWN N x (cutStr A) (cutStr A)).re +
        (rhoWN N x (flipStr (cutStr A)) (flipStr (cutStr A))).re) -
      2 * (rhoWN N x (zeroStr N) (oneStr N)).re =
      2 * covVal N y * (1 - x) / 2 ^ N - x := by
  apply Lyu2026GHZDepth.witness_value_arch <;> assumption

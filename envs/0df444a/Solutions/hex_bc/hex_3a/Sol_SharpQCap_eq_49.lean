-- Prove2me | solution 1 for SharpQCap.eq_49
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:35:48.69501+00:00
-- url     : https://prove2.me/submissions/ca0fd660-e174-4221-904a-b1f66d264fea
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight
import Theorems.hex_65.hex_c9.Thm_SharpQCap_theorem_1
import Theorems.hex_ab.hex_88.Thm_SharpQCap_theorem_8
import Theorems.hex_00.hex_5e.Thm_SharpQCap_eq_41

open Matrix

namespace SharpQCap
namespace E49
open WildeQIT

/-! ### Pauli-channel algebra -/

/-- `A'_c[b, i] = s · σᵢ[b, c]` (the Bell-basis reading of the environment). -/
def Ac (s : ℝ) (c : Fin 2) : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun b i => (s : ℂ) * pauli i b c

/-- `R_{(b, i)} = s |b⟩⟨i|` (the replacer onto `I/2`). -/
def Rk (s : ℝ) (bi : Fin 2 × Fin 4) : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun b' j => if b' = bi.1 ∧ j = bi.2 then (s : ℂ) else 0

/-- The matrix `[v_i v_j Tr(σᵢ X σⱼ†)]_{ij}`. -/
noncomputable def cm (v : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ((v i * v j : ℝ) : ℂ) * (pauli i * X * (pauli j)ᴴ).trace

lemma I_conj : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I

lemma Ac_complete (s : ℝ) :
    ∑ c, (Ac s c)ᴴ * Ac s c = ((2 * s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ac, pauli, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.conj_ofReal] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

lemma Rk_complete (s : ℝ) :
    ∑ bi, (Rk s bi)ᴴ * Rk s bi = ((2 * s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.one_apply, Complex.conj_ofReal] <;> ring_nf

/-- The Bell-basis reading of the environment of `Λ_v` is the Pauli channel with
amplitudes `Mv`, here for `v = (x, y, y, y)`. -/
lemma Ac_cm (s x y : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ c, Ac s c * cm ![x, y, y, y] X * (Ac s c)ᴴ =
      ∑ i, ((2 * s ^ 2 * (![(x + 3 * y) ^ 2 / 4, (x - y) ^ 2 / 4, (x - y) ^ 2 / 4,
        (x - y) ^ 2 / 4] : Fin 4 → ℝ) i : ℝ) : ℂ) • (pauli i * X * (pauli i)ᴴ) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [Ac, cm, pauli, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.trace, Complex.conj_ofReal] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

/-- The replacer reading: `∑ R Y R† = 2 s² · (Tr Y / 2) I`, written as the completely
depolarizing Pauli sum when `Tr Y = Tr X`. -/
lemma Rk_apply (s : ℝ) (Y : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ bi, Rk s bi * Y * (Rk s bi)ᴴ = ((s ^ 2 : ℝ) : ℂ) • (Y.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [Rk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.one_apply, Matrix.trace, Complex.conj_ofReal] <;> ring_nf

lemma pauli_sum_trace (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, ((1 / 4 : ℝ) : ℂ) • (pauli i * X * (pauli i)ᴴ) =
      ((1 / 2 : ℝ) : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [pauli, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.trace, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

lemma trace_cm (x y : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (cm ![x, y, y, y] X).trace = ((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) * X.trace := by
  simp [cm, pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
    Complex.conj_ofReal]
  ring_nf
  simp [Complex.I_sq]
  ring_nf

/-! ### The antidegrading channel for `p ≥ 1/4` -/

lemma pauli_apply_eq (pv : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ pv i) (hs : ∑ i, pv i = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliChannel pv hp hs).apply X = ∑ i, ((pv i : ℝ) : ℂ) • (pauli i * X * (pauli i)ᴴ) := by
  show ∑ i, pauliKraus pv i * X * (pauliKraus pv i)ᴴ = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [pauliKraus, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    RCLike.star_def, Complex.conj_ofReal, cSqrt_mul_self (hp i)]

lemma compl_eq_cm (pv : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ pv i) (hs : ∑ i, pv i = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    compl (pauliChannel pv hp hs) X = cm (fun i => Real.sqrt (pv i)) X := by
  ext i j
  change (pauliKraus pv i * X * (pauliKraus pv j)ᴴ).trace =
    ((Real.sqrt (pv i) * Real.sqrt (pv j) : ℝ) : ℂ) * (pauli i * X * (pauli j)ᴴ).trace
  simp only [pauliKraus, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, RCLike.star_def, Complex.conj_ofReal,
    smul_eq_mul, Complex.ofReal_mul]
  ring

lemma sqrt_depolVec (p : ℝ) :
    (fun i => Real.sqrt (depolVec p i)) =
      ![Real.sqrt (1 - p), Real.sqrt (p / 3), Real.sqrt (p / 3), Real.sqrt (p / 3)] := by
  funext i
  fin_cases i <;> simp [depolVec]

/-- The antidegrading channel `λ A' + (1 - λ) R` on the environment `Fin 4`. -/
noncomputable def adCh (lam s : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : 2 * s ^ 2 = 1)
    [inst : DecidableEq (Fin 4)] : QChannel (Fin 4) (Fin 2) where
  ι := Fin 2 ⊕ (Fin 2 × Fin 4)
  K l := match l with
    | Sum.inl c => (Real.sqrt lam : ℂ) • Ac s c
    | Sum.inr bi => (Real.sqrt (1 - lam) : ℂ) • Rk s bi
  complete := by
    obtain rfl : inst = (fun a b => instDecidableEqFin 4 a b) := Subsingleton.elim _ _
    rw [Fintype.sum_sum_type]
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def,
      Complex.conj_ofReal, cSqrt_mul_self hlam0, cSqrt_mul_self (sub_nonneg.mpr hlam1)]
    rw [← Finset.smul_sum, ← Finset.smul_sum, Ac_complete, Rk_complete, smul_smul, smul_smul,
      ← add_smul]
    rw [hs]
    simp

lemma adCh_apply (lam s : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : 2 * s ^ 2 = 1)
    [inst : DecidableEq (Fin 4)] (Y : Matrix (Fin 4) (Fin 4) ℂ) :
    (adCh lam s hlam0 hlam1 hs).apply Y =
      (lam : ℂ) • ∑ c, Ac s c * Y * (Ac s c)ᴴ + ((1 - lam : ℝ) : ℂ) • ∑ bi, Rk s bi * Y * (Rk s bi)ᴴ := by
  show (∑ l : Fin 2 ⊕ (Fin 2 × Fin 4), (adCh lam s hlam0 hlam1 hs).K l * Y *
    ((adCh lam s hlam0 hlam1 hs).K l)ᴴ) = _
  rw [Fintype.sum_sum_type]
  simp only [adCh, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    RCLike.star_def, Complex.conj_ofReal, cSqrt_mul_self hlam0,
    cSqrt_mul_self (sub_nonneg.mpr hlam1)]
  rw [← Finset.smul_sum, ← Finset.smul_sum]

lemma coeff_eq (p x y lam : ℝ) (hx2 : x ^ 2 = 1 - p) (hy2 : y ^ 2 = p / 3)
    (hD : 0 < 1 - (x - y) ^ 2) (hlam : lam = (3 - 4 * p) / (3 * (1 - (x - y) ^ 2))) :
    1 - p = lam * ((x + 3 * y) ^ 2 / 4) + (1 - lam) * (1 / 4) ∧
      p / 3 = lam * ((x - y) ^ 2 / 4) + (1 - lam) * (1 / 4) := by
  have e1 : (x + 3 * y) ^ 2 - 1 = 3 * (1 - (x - y) ^ 2) := by nlinarith
  have e2 : lam * (3 * (1 - (x - y) ^ 2)) = 3 - 4 * p := by
    rw [hlam]
    field_simp
  constructor
  · nlinarith
  · nlinarith

theorem antideg_of_ge (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4) :
    IsAntidegradable (depolarizing p h0 h1) := by
  unfold IsAntidegradable
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sqrt (1 - p) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (p / 3) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 / 2) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 1 - p := by rw [hx]; exact Real.sq_sqrt (by linarith)
  have hy2 : y ^ 2 = p / 3 := by rw [hy]; exact Real.sq_sqrt (by linarith)
  have hs2 : 2 * s ^ 2 = 1 := by rw [hs, Real.sq_sqrt (by norm_num)]; norm_num
  have hxy : x * y ≥ 0 := mul_nonneg hx0 hy0
  -- `(x - y)^2 ≤ 1/3 < 1`
  have hxle : x ≤ 1 := by nlinarith
  have hyle : y ≤ 1 / 2 := by nlinarith
  have hxge : 1 / 2 ≤ x := by nlinarith
  have hD : 0 < 1 - (x - y) ^ 2 := by nlinarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (3 - 4 * p) / (3 * (1 - (x - y) ^ 2)) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; apply div_nonneg <;> nlinarith
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]
    -- `3(x-y)^2 ≤ 4p`, i.e. `1 - 2p ≤ 2xy`
    have h2xy : 1 - 2 * p ≤ 2 * (x * y) := by
      by_cases hc : 1 - 2 * p ≤ 0
      · linarith
      · push_neg at hc
        have hsq : (1 - 2 * p) ^ 2 ≤ (2 * (x * y)) ^ 2 := by
          have : (2 * (x * y)) ^ 2 = 4 * (x ^ 2 * y ^ 2) := by ring
          rw [this, hx2, hy2]
          nlinarith
        nlinarith [sq_nonneg (1 - 2 * p - 2 * (x * y))]
    nlinarith
  obtain ⟨hc0, hc1⟩ := coeff_eq p x y lam hx2 hy2 hD hlam
  have key : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      @QChannel.apply (Fin 4) (Fin 2) _ _ (Classical.decEq _)
        (adCh lam s hlam0 hlam1 hs2 (inst := Classical.decEq _)) (cm ![x, y, y, y] X) =
      (pauliChannel (depolVec p) (depolVec_nonneg p h0 h1) (depolVec_sum p)).apply X := by
    intro X
    rw [adCh_apply, Ac_cm, Rk_apply, trace_cm, pauli_apply_eq]
    have hrep : ((s ^ 2 : ℝ) : ℂ) • ((((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) * X.trace) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ∑ i, ((1 / 4 : ℝ) : ℂ) • (pauli i * X * (pauli i)ᴴ) := by
      rw [pauli_sum_trace]
      have : x ^ 2 + 3 * y ^ 2 = 1 := by rw [hx2, hy2]; ring
      rw [this, show s ^ 2 = 1 / 2 by linarith]
      simp
    rw [hrep, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [hs2]
    fin_cases i
    · simp only [depolVec, Matrix.cons_val_zero]
      rw [hc0]
      push_cast
      ring
    · simp only [depolVec, Matrix.cons_val_one, Matrix.head_cons]
      rw [hc1]
      push_cast
      ring
    · show (lam : ℂ) * ((1 * ((x - y) ^ 2 / 4) : ℝ) : ℂ) + ((1 - lam : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ)
        = ((p / 3 : ℝ) : ℂ)
      rw [hc1]
      push_cast
      ring
    · show (lam : ℂ) * ((1 * ((x - y) ^ 2 / 4) : ℝ) : ℂ) + ((1 - lam : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ)
        = ((p / 3 : ℝ) : ℂ)
      rw [hc1]
      push_cast
      ring
  refine ⟨adCh lam s hlam0 hlam1 hs2 (inst := Classical.decEq _), fun X => ?_⟩
  have hc : compl (depolarizing p h0 h1) X = cm ![x, y, y, y] X := by
    have := compl_eq_cm (depolVec p) (depolVec_nonneg p h0 h1) (depolVec_sum p) X
    rw [sqrt_depolVec, ← hx, ← hy] at this
    exact this
  exact (key X).symm.trans (congrArg _ hc.symm)

/-! ### No antidegrading map for `p < 1/4` (the `3/2` bound) -/

section Ext

variable {A' B B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
  [Fintype B']

lemma rev3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

lemma apply_entry' {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (N : QChannel X Y)
    (Z : Matrix X X ℂ) (y y' : Y) :
    N.apply Z y y' = ∑ x, ∑ x', (∑ i, N.K i y x * star (N.K i y' x')) * Z x x' := by
  simp only [QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul]
  rw [rev3]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
    Finset.sum_congr rfl (fun i _ => ?_)))
  ring

lemma mul_star_sum {ι : Type} [Fintype ι] (f g : ι → ℂ) :
    (∑ i, f i) * star (∑ j, g j) = ∑ i, ∑ j, f i * star (g j) := by
  rw [star_sum, Finset.sum_mul_sum]

lemma swap22 {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- First marginal of the extension `(id ⊗ 𝒜) ∘ V`: it is `N`. -/
lemma marg1 (N : QChannel A' B) {inst : DecidableEq N.ι} (A : QChannel N.ι B')
    (b1 b1' : B) (a a' : A') :
    ∑ l, ∑ b2, (∑ i, N.K i b1 a * A.K l b2 i) * star (∑ j, N.K j b1' a' * A.K l b2 j) =
      ∑ i, N.K i b1 a * star (N.K i b1' a') := by
  have hc : ∀ i j : N.ι, ∑ l, ∑ b2, A.K l b2 i * star (A.K l b2 j) = if j = i then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun A.complete j) i
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  simp only [mul_star_sum]
  calc ∑ l, ∑ b2, ∑ i, ∑ j, N.K i b1 a * A.K l b2 i * star (N.K j b1' a' * A.K l b2 j)
      = ∑ i, ∑ j, ∑ l, ∑ b2, N.K i b1 a * star (N.K j b1' a') *
          (A.K l b2 i * star (A.K l b2 j)) := by
        rw [swap22]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b _ => ?_))))
        simp only [star_mul]
        ring
    _ = ∑ i, ∑ j, N.K i b1 a * star (N.K j b1' a') *
          (∑ l, ∑ b2, A.K l b2 i * star (A.K l b2 j)) := by
        simp only [Finset.mul_sum]
    _ = ∑ i, N.K i b1 a * star (N.K i b1' a') := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hc, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp

lemma compl_single' (N : QChannel A' B) (x x' : A') (e e' : N.ι) :
    compl N (Matrix.single x x' 1) e e' = ∑ m, N.K e m x * star (N.K e' m x') := by
  have h : compl N (Matrix.single x x' 1) e e' =
      ∑ y, ∑ y', (∑ m, N.K e m y * star (N.K e' m y')) * Matrix.single x x' (1 : ℂ) y y' := by
    simp only [compl, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      conjTranspose_apply, Finset.sum_mul]
    rw [rev3]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ =>
      Finset.sum_congr rfl (fun i _ => ?_)))
    ring
  rw [h, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Matrix.single_apply, Ne.symm hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.single_apply, Ne.symm ha]
  · simp

/-- Second marginal of the extension: it is `𝒜 ∘ N^c`. -/
lemma marg2 (N : QChannel A' B) {inst : DecidableEq N.ι} (A : QChannel N.ι B')
    (b2 b2' : B') (a a' : A') :
    ∑ l, ∑ b1, (∑ i, N.K i b1 a * A.K l b2 i) * star (∑ j, N.K j b1 a' * A.K l b2' j) =
      A.apply (compl N (Matrix.single a a' 1)) b2 b2' := by
  rw [apply_entry']
  simp only [compl_single', mul_star_sum]
  calc ∑ l, ∑ b1, ∑ i, ∑ j, N.K i b1 a * A.K l b2 i * star (N.K j b1 a' * A.K l b2' j)
      = ∑ i, ∑ j, ∑ l, ∑ b1, A.K l b2 i * star (A.K l b2' j) *
          (N.K i b1 a * star (N.K j b1 a')) := by
        rw [swap22]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun b _ => ?_))))
        simp only [star_mul]
        ring
    _ = ∑ i, ∑ j, (∑ l, A.K l b2 i * star (A.K l b2' j)) *
          ∑ m, N.K i m a * star (N.K j m a') := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [Finset.sum_mul_sum]


lemma T11apply_single {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (N : QChannel X Y)
    (x x' : X) (y y' : Y) :
    N.apply (Matrix.single x x' 1) y y' = ∑ i, N.K i y x * star (N.K i y' x') := by
  rw [apply_entry']
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Matrix.single_apply, Ne.symm hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.single_apply, Ne.symm ha]
  · simp

/-- Trace preservation of the extension, column by column. -/
lemma marg_norm (N : QChannel A' B) {inst : DecidableEq N.ι} (A : QChannel N.ι B') (a : A') :
    ∑ l, ∑ b1, ∑ b2, (∑ i, N.K i b1 a * A.K l b2 i) * star (∑ j, N.K j b1 a * A.K l b2 j) = 1 := by
  have h1 : ∀ b1, ∑ l, ∑ b2, (∑ i, N.K i b1 a * A.K l b2 i) *
      star (∑ j, N.K j b1 a * A.K l b2 j) = ∑ i, N.K i b1 a * star (N.K i b1 a) :=
    fun b1 => marg1 N A b1 b1 a a
  calc ∑ l, ∑ b1, ∑ b2, (∑ i, N.K i b1 a * A.K l b2 i) * star (∑ j, N.K j b1 a * A.K l b2 j)
      = ∑ b1, ∑ l, ∑ b2, (∑ i, N.K i b1 a * A.K l b2 i) *
          star (∑ j, N.K j b1 a * A.K l b2 j) := Finset.sum_comm
    _ = ∑ b1, ∑ i, N.K i b1 a * star (N.K i b1 a) := Finset.sum_congr rfl (fun b1 _ => h1 b1)
    _ = 1 := by
        have h := congrFun (congrFun N.complete a) a
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
          if_true] at h
        rw [Finset.sum_comm, ← h]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => ?_))
        ring

end Ext

/-- The quantitative no-cloning inequality on `C² ⊗ C² ⊗ C²`. -/
lemma three_halves (φ : Fin 2 × Fin 2 → Fin 2 → ℂ) :
    ∑ b2, Complex.normSq (∑ r, φ (r, b2) r) + ∑ b1, Complex.normSq (∑ r, φ (b1, r) r) ≤
      3 * ∑ r, ∑ b1, ∑ b2, Complex.normSq (φ (b1, b2) r) := by
  simp only [Fin.sum_univ_two, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((φ (0, 0) 0).re - (φ (1, 0) 1).re - (φ (0, 1) 1).re),
    sq_nonneg ((φ (0, 0) 0).im - (φ (1, 0) 1).im - (φ (0, 1) 1).im),
    sq_nonneg ((φ (1, 0) 1).re - (φ (0, 1) 1).re), sq_nonneg ((φ (1, 0) 1).im - (φ (0, 1) 1).im),
    sq_nonneg ((φ (1, 1) 1).re - (φ (0, 1) 0).re - (φ (1, 0) 0).re),
    sq_nonneg ((φ (1, 1) 1).im - (φ (0, 1) 0).im - (φ (1, 0) 0).im),
    sq_nonneg ((φ (0, 1) 0).re - (φ (1, 0) 0).re), sq_nonneg ((φ (0, 1) 0).im - (φ (1, 0) 0).im),
    sq_nonneg (φ (0, 0) 1).re, sq_nonneg (φ (0, 0) 1).im, sq_nonneg (φ (1, 1) 0).re,
    sq_nonneg (φ (1, 1) 0).im]

lemma trace_sum_depol (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ i : (depolarizing p h0 h1).ι, (∑ r, (depolarizing p h0 h1).K i r r) *
      star (∑ r', (depolarizing p h0 h1).K i r' r') = ((4 * (1 - p) : ℝ) : ℂ) := by
  change ∑ i : Fin 4, (∑ r : Fin 2, pauliKraus (depolVec p) i r r) *
    star (∑ r' : Fin 2, pauliKraus (depolVec p) i r' r') = _
  have hs : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) :=
    cSqrt_mul_self (by linarith)
  simp [Fin.sum_univ_four, Fin.sum_univ_two, pauliKraus, pauli, depolVec, Complex.conj_ofReal]
  ring_nf
  rw [show (Real.sqrt (1 - p) : ℂ) ^ 2 = (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) by ring,
    hs]
  push_cast
  ring

theorem not_antideg_of_lt (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : p < 1 / 4) :
    ¬ IsAntidegradable (depolarizing p h0 h1) := by
  intro hAD
  unfold IsAntidegradable at hAD
  obtain ⟨A, hA⟩ := hAD
  letI : DecidableEq (depolarizing p h0 h1).ι := Classical.decEq _
  let T : A.ι → Fin 2 × Fin 2 → Fin 2 → ℂ := fun l bb a =>
    ∑ i, (depolarizing p h0 h1).K i bb.1 a * A.K l bb.2 i
  have hnorm : ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = z * star z := by
    intro z
    rw [Complex.star_def, Complex.mul_conj]
  -- `Q₁`
  have e : ∑ i : (depolarizing p h0 h1).ι, (∑ r, (depolarizing p h0 h1).K i r r) *
      star (∑ r', (depolarizing p h0 h1).K i r' r') =
      ∑ r, ∑ r', ∑ i, (depolarizing p h0 h1).K i r r * star ((depolarizing p h0 h1).K i r' r') := by
    simp only [mul_star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
  have hQ1 : ((∑ l, ∑ b2, Complex.normSq (∑ r, T l (r, b2) r) : ℝ) : ℂ) =
      ((4 * (1 - p) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, hnorm, mul_star_sum]
    rw [swap22, ← trace_sum_depol p h0 h1, e]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
    exact marg1 (depolarizing p h0 h1) A r r' r r'
  -- `Q₂`
  have hQ2 : ((∑ l, ∑ b1, Complex.normSq (∑ r, T l (b1, r) r) : ℝ) : ℂ) =
      ((4 * (1 - p) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, hnorm, mul_star_sum]
    rw [swap22, ← trace_sum_depol p h0 h1, e]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
    rw [marg2 (depolarizing p h0 h1) A r r' r r', ← hA, T11apply_single]
  -- `Q₃`
  have hQ3 : ((∑ l, ∑ r, ∑ b1, ∑ b2, Complex.normSq (T l (b1, b2) r) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, hnorm]
    rw [Finset.sum_comm]
    have : ∀ r : Fin 2, ∑ l, ∑ b1, ∑ b2, T l (b1, b2) r * star (T l (b1, b2) r) = 1 :=
      fun r => marg_norm (depolarizing p h0 h1) A r
    simp only [this]
    simp
  have hQ1r := Complex.ofReal_injective hQ1
  have hQ2r := Complex.ofReal_injective hQ2
  have hQ3r := Complex.ofReal_injective hQ3
  have hVI : ∑ l, (∑ b2, Complex.normSq (∑ r, T l (r, b2) r) +
      ∑ b1, Complex.normSq (∑ r, T l (b1, r) r)) ≤
      ∑ l, 3 * ∑ r, ∑ b1, ∑ b2, Complex.normSq (T l (b1, b2) r) :=
    Finset.sum_le_sum (fun l _ => three_halves (T l))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQ1r, hQ2r, hQ3r] at hVI
  linarith

/-! ### Eq. (49) -/

/-- The identity channel on a qubit. -/
def idCh2 : QChannel (Fin 2) (Fin 2) where
  ι := Unit
  K _ := 1
  complete := by simp

lemma idCh2_apply (X : Matrix (Fin 2) (Fin 2) ℂ) : idCh2.apply X = X := by
  show ∑ _i : Unit, (1 : Matrix (Fin 2) (Fin 2) ℂ) * X * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = X
  simp

lemma beta_depol (p : ℝ) (h0 : 0 ≤ p) : beta (depolVec p) = 4 * p := by
  have hs : Real.sqrt (p / 3) ^ 2 = p / 3 := Real.sq_sqrt (by linarith)
  simp only [beta, depolVec, Matrix.cons_val_one, Matrix.head_cons]
  change (Real.sqrt (p / 3) + Real.sqrt (p / 3)) ^ 2 + (Real.sqrt (p / 3) + Real.sqrt (p / 3)) ^ 2 +
    (Real.sqrt (p / 3) + Real.sqrt (p / 3)) ^ 2 = 4 * p
  nlinarith [hs]

lemma depol_decomp (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (depolarizing p h0 h1).apply X =
      ((4 * p : ℝ) : ℂ) • (depolarizing (1 / 4) (by norm_num) (by norm_num)).apply X +
        ((1 - 4 * p : ℝ) : ℂ) • idCh2.apply X := by
  rw [idCh2_apply]
  show (pauliChannel (depolVec p) (depolVec_nonneg p h0 h1) (depolVec_sum p)).apply X =
    ((4 * p : ℝ) : ℂ) • (pauliChannel (depolVec (1 / 4)) (depolVec_nonneg (1 / 4) (by norm_num)
      (by norm_num)) (depolVec_sum (1 / 4))).apply X + ((1 - 4 * p : ℝ) : ℂ) • X
  rw [pauli_apply_eq, pauli_apply_eq]
  have hp0 : pauli 0 = 1 := by simp [pauli, Matrix.one_fin_two]
  have hX : X = pauli 0 * X * (pauli 0)ᴴ := by rw [hp0]; simp
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  set M0 := pauli 0 * X * (pauli 0)ᴴ with hM0
  set M1 := pauli 1 * X * (pauli 1)ᴴ with hM1
  set M2 := pauli 2 * X * (pauli 2)ᴴ with hM2
  set M3 := pauli 3 * X * (pauli 3)ᴴ with hM3
  rw [hX]
  simp only [depolVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have e2 : (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) 2 = p / 3 := rfl
  have e3 : (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) 3 = p / 3 := rfl
  have f2 : (![1 - 1 / 4, (1 / 4 : ℝ) / 3, (1 / 4 : ℝ) / 3, (1 / 4 : ℝ) / 3] : Fin 4 → ℝ) 2 =
    (1 / 4 : ℝ) / 3 := rfl
  have f3 : (![1 - 1 / 4, (1 / 4 : ℝ) / 3, (1 / 4 : ℝ) / 3, (1 / 4 : ℝ) / 3] : Fin 4 → ℝ) 3 =
    (1 / 4 : ℝ) / 3 := rfl
  rw [e2, e3, f2, f3]
  push_cast
  module

theorem main (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 3 / 4) :
    Qexp (depolarizing p hp0 (by linarith)) ≤ ((max (1 - 4 * p) 0 : ℝ) : EReal) ∧
    (IsAntidegradable (depolarizing p hp0 (by linarith)) ↔ 1 / 4 ≤ p) ∧
    UP (depolVec p) (depolVec_nonneg p hp0 (by linarith)) (depolVec_sum p) =
      max (1 - 4 * p) 0 := by
  have h1 : p ≤ 1 := by linarith
  have hiff : IsAntidegradable (depolarizing p hp0 h1) ↔ 1 / 4 ≤ p := by
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      exact not_antideg_of_lt p hp0 h1 hlt h
    · intro h
      exact antideg_of_ge p hp0 h1 h hp1
  refine ⟨?_, hiff, ?_⟩
  · by_cases hp : 1 / 4 ≤ p
    · have hAD := hiff.mpr hp
      have hq := (theorem_1 (depolarizing p hp0 h1) hAD).2
      rw [hq, max_eq_right (by linarith)]
      simp
    · push_neg at hp
      have h8 := theorem_8 (depolarizing p hp0 h1)
      -- `4p` is a feasible antidegradable weight
      have hmem : 4 * p ∈ adWeightSet (depolarizing p hp0 h1) :=
        ⟨by linarith, by linarith, depolarizing (1 / 4) (by norm_num) (by norm_num), idCh2,
          antideg_of_ge (1 / 4) (by norm_num) (by norm_num) le_rfl (by norm_num),
          fun X => depol_decomp p hp0 h1 X⟩
      have hw : 4 * p ≤ wAD (depolarizing p hp0 h1) :=
        (eq_41 (depolarizing p hp0 h1)).2.2 hmem
      have hU : UAD (depolarizing p hp0 h1) ≤ 1 - 4 * p := by
        unfold UAD
        have hmin : min ((Fintype.card (Fin 2) : ℝ)) (Fintype.card (Fin 2)) = 2 := by simp
        rw [hmin, Real.logb_self_eq_one (by norm_num)]
        linarith
      rw [max_eq_left (by linarith)]
      exact h8.trans (EReal.coe_le_coe_iff.mpr hU)
  · unfold UP
    split_ifs with h
    · have : 1 / 4 ≤ p := hiff.mp h
      rw [max_eq_right (by linarith)]
    · have hlt : ¬ (1 / 4 ≤ p) := fun hh => h (hiff.mpr hh)
      push_neg at hlt
      rw [beta_depol p hp0, max_eq_left (by linarith)]

end E49
end SharpQCap

open SharpQCap

/-- **Eq. (49)** (depolarizing channel): `Q_exp(†)(P_p) ≤ max{1 − 4p, 0}` for `p ∈ [0, 3/4]`;
`P_p` is antidegradable iff `p ≥ 1/4`; and `U_P(1 − p, p/3, p/3, p/3) = max{1 − 4p, 0}`. -/
theorem solution (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 3 / 4) :
    Qexp (depolarizing p hp0 (by linarith)) ≤ ((max (1 - 4 * p) 0 : ℝ) : EReal) ∧
    (IsAntidegradable (depolarizing p hp0 (by linarith)) ↔ 1 / 4 ≤ p) ∧
    UP (depolVec p) (depolVec_nonneg p hp0 (by linarith)) (depolVec_sum p) =
      max (1 - 4 * p) 0 :=
  E49.main p hp0 hp1

-- Prove2me | solution 1 for GL2QFT.Circuits.bruhatFieldCoordinates_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T00:21:41.840926+00:00
-- url     : https://prove2.me/submissions/80849078-bad2-4210-b1f7-6725ef84a215

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

-- Adapted from Prove2Me contributor dmitry, submission
-- b21c5de7-7614-4c40-845e-0dfba8fad98f, Apache-2.0.
-- This file verifies the reversible field-arithmetic stage separately.
set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

open Classical

namespace GL2QFT_MackeyEnc_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

/-! ### Section 1: Field, `dlogLab`, Bruhat map, and quantum framing helpers -/

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [ZMod.card, hdim] at hc
  exact hc

lemma card_Fq_units (D : FieldData) : Fintype.card D.Fqˣ = D.q - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma fq_pow_q_sub_two_eq_inv (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    x ^ (D.q - 2) = x⁻¹ := by
  have hq : 2 ≤ D.q := D.one_lt_q
  let u : D.Fqˣ := Units.mk0 x hx
  have hu : u ^ (D.q - 1) = 1 := by
    rw [← card_Fq_units D]
    exact pow_card_eq_one
  have hxpow : x ^ (D.q - 1) = 1 := by
    have := congrArg Units.val hu
    simpa [u, Units.val_pow_eq_pow_val] using this
  have hmul : x ^ (D.q - 2) * x = 1 := by
    calc x ^ (D.q - 2) * x = x ^ (D.q - 2 + 1) := (pow_succ x (D.q - 2)).symm
      _ = x ^ (D.q - 1) := by congr 1; omega
      _ = 1 := hxpow
  exact (inv_eq_of_mul_eq_one_left hmul).symm

def encClassMap (D : FieldData) (g : D.G) : CosetT D × ((D.Fq × D.Fq) × D.Fq) :=
  let M : Matrix (Fin 2) (Fin 2) D.Fq := g
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  if c = 0 then
    (.inl (), ((a, d), b * d⁻¹))
  else
    let x := a * c⁻¹
    let d' := b - x * d
    (.inr x, ((c, d'), d * d'⁻¹))

lemma g_det_ne_zero (D : FieldData) (g : D.G) : (g : Matrix (Fin 2) (Fin 2) D.Fq).det ≠ 0 := by
  intro hd
  have h1 : ((g : Matrix (Fin 2) (Fin 2) D.Fq) * ((g⁻¹ : D.G) : Matrix (Fin 2) (Fin 2) D.Fq)).det =
      (1 : Matrix (Fin 2) (Fin 2) D.Fq).det := by
    have hm : (g : Matrix (Fin 2) (Fin 2) D.Fq) * ((g⁻¹ : D.G) : Matrix (Fin 2) (Fin 2) D.Fq) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hm]
  rw [Matrix.det_mul, hd, zero_mul, Matrix.det_one] at h1
  exact one_ne_zero h1.symm

lemma encClassMap_d_ne_zero (D : FieldData) (g : D.G) : (encClassMap D g).2.1.2 ≠ 0 := by
  dsimp only [encClassMap]
  split_ifs with hc
  · have hd := g_det_ne_zero D g
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
    exact right_ne_zero_of_mul hd
  · intro hd'
    dsimp only at hd'
    have hmul : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 *
        ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
          (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹ *
            (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1) = 0 := by
      rw [hd', mul_zero]
    have hrew : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 *
        ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
          (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹ *
            (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1) =
        -((g : Matrix (Fin 2) (Fin 2) D.Fq).det) := by
      rw [Matrix.det_fin_two]
      calc (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 *
            ((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
              (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹ *
                (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1)
          = (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
              ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹) *
                (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1 := by ring
        _ = (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 -
              1 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1 := by
            rw [mul_inv_cancel₀ hc]
        _ = -((g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 1 -
              (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 1 * (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0) := by ring
    rw [hrew, neg_eq_zero] at hmul
    exact g_det_ne_zero D g hmul

abbrev PreMid (D : FieldData) : Type := CosetT D × ((D.Fq × D.Fq) × D.Fq)

def preMidInnerCode (D : FieldData) (y : (D.Fq × D.Fq) × D.Fq) :
    Qubits (((D.r + 1) * D.labW + (D.r + 1) * D.labW) + (D.r + 1) * D.labW) :=
  appendCode (appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun a : D.Fq => D.tagCode (.inl a)))
    (fun b : D.Fq => D.tagCode (.inl b)) y

def preMidCode (D : FieldData) :
    PreMid D → Qubits ((1 + (D.r + 1) * D.labW) +
      (((D.r + 1) * D.labW + (D.r + 1) * D.labW) + (D.r + 1) * D.labW)) :=
  appendCode (cosetCode D) (preMidInnerCode D)

lemma inCode_bit (D : FieldData) (g : D.G) (e : Fin 4) (j : ℕ) (hj : j < D.r)
    (d : ℕ) (hd : d < D.digitW) :
    D.inCode g ⟨(e.val * D.r + j) * D.digitW + d, by
      have h1 : e.val * D.r + j < 4 * D.r := by
        calc e.val * D.r + j < e.val * D.r + D.r := Nat.add_lt_add_left hj _
          _ = (e.val + 1) * D.r := by ring
          _ ≤ 4 * D.r := Nat.mul_le_mul_right _ e.isLt
      calc (e.val * D.r + j) * D.digitW + d
          < (e.val * D.r + j) * D.digitW + D.digitW := Nat.add_lt_add_left hd _
        _ = (e.val * D.r + j + 1) * D.digitW := by ring
        _ ≤ (4 * D.r) * D.digitW := Nat.mul_le_mul_right _ h1⟩ =
      (D.digit ((g : Matrix (Fin 2) (Fin 2) D.Fq)
        ⟨e.val / 2, Nat.div_lt_of_lt_mul e.isLt⟩ ⟨e.val % 2, Nat.mod_lt _ (by decide)⟩) j).testBit d := by
  have hL : 0 < D.digitW := by
    have hp : 2 ≤ D.p := D.hp.two_le
    exact Nat.clog_pos (by decide) hp
  have hr : 0 < D.r := D.hr
  dsimp only [FieldData.inCode, packNat]
  have hdivW : ((e.val * D.r + j) * D.digitW + d) / D.digitW = e.val * D.r + j := by
    rw [Nat.add_comm _ d, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hd, Nat.zero_add]
  have hmodW : ((e.val * D.r + j) * D.digitW + d) % D.digitW = d := by
    rw [Nat.add_comm _ d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  have hdivr : (e.val * D.r + j) / D.r = e.val := by
    rw [Nat.add_comm _ j, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmodr : (e.val * D.r + j) % D.r = j := by
    rw [Nat.add_comm _ j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hdiv2 : e.val / 2 % 2 = e.val / 2 := Nat.mod_eq_of_lt (by omega)
  simp only [hdivW, hmodW, hdivr, hmodr, hdiv2]

lemma tagCode_inl_bit (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < (D.r + 1) * D.labW) :
    D.tagCode (.inl x) ⟨k, hk⟩ =
      (if k < D.labW then false else (D.digit x (k / D.labW - 1)).testBit (k % D.labW)) := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hL : 0 < D.labW := by
    have : 4 ≤ D.q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    exact Nat.clog_pos (by decide) (by omega)
  dsimp only [FieldData.tagCode, packNat]
  by_cases h1 : k < D.labW
  · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt h1
    simp [h1, hdiv0]
  · have hdiv_pos : 1 ≤ k / D.labW := Nat.div_pos (not_lt.mp h1) hL
    have hdiv_ne : k / D.labW ≠ 0 := by omega
    simp [h1, hdiv_pos, hdiv_ne]

lemma cosetCode_bit (D : FieldData) (t : CosetT D) (k : ℕ) (hk : k < 1 + (D.r + 1) * D.labW) :
    cosetCode D t ⟨k, hk⟩ =
      if k = 0 then (match t with | .inl () => false | .inr _ => true)
      else let x : D.Fq := match t with | .inl () => 0 | .inr x => x
        if k - 1 < D.labW then false else (D.digit x ((k - 1) / D.labW - 1)).testBit ((k - 1) % D.labW) := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (⟨0, hk⟩ : Fin (1 + (D.r + 1) * D.labW)) = Fin.castAdd _ ⟨0, by decide⟩ := rfl
    rcases t with ⟨⟩ | x <;> simp [cosetCode, boolAppCode, h0, Fin.append_left]
  · have hge : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hR : (⟨k, hk⟩ : Fin (1 + (D.r + 1) * D.labW)) = Fin.natAdd 1 ⟨k - 1, by omega⟩ := by
      ext; simp [hge]
    rw [if_neg hk0]
    rcases t with ⟨⟩ | x
    · simp only [cosetCode, boolAppCode, hR, Fin.append_right]
      exact tagCode_inl_bit D 0 (k - 1) (by omega)
    · simp only [cosetCode, boolAppCode, hR, Fin.append_right]
      exact tagCode_inl_bit D x (k - 1) (by omega)

/-! ### Section 2: Gate-level and `Op`-level classical reversible engine -/

lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ i : ι, act A (ket i) = act B (ket i)) : A = B := by
  ext j i
  have hj := congrFun (congrArg WithLp.ofLp (h i)) j
  simpa [act_ket] using hj

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (i : ι) :
    act (permMat f) (ket i) = ket (f i) := by
  apply WithLp.ofLp_injective; funext j; simp [act_ket, permMat, ket_apply, eq_comm]

lemma permMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (g f : ι → ι) :
    permMat g * permMat f = permMat (g ∘ f) := by
  apply matrix_eq_of_act_ket; intro i; rw [act_mul, act_permMat, act_permMat, act_permMat]; rfl

lemma embedOp_one {k n : ℕ} (e : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) e = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · rw [if_pos h1]
    by_cases hcomp : y ∘ e = z ∘ e
    · have hyz : y = z := by
        funext a
        by_cases ha : a ∈ Set.range e
        · rcases ha with ⟨i, rfl⟩; exact congrFun hcomp i
        · exact h1 a ha
      subst hyz; simp
    · have hyz : y ≠ z := fun h => hcomp (by subst h; rfl)
      simp [hcomp, hyz]
  · have hyz : y ≠ z := fun h => h1 fun a _ => by subst h; rfl
    rw [if_neg h1, if_neg hyz]

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl

lemma wire2_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl

lemma wire2_1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Fin n) (hij : i ≠ j) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
        (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) ↔ (a ≠ i ∧ a ≠ j) := by
    intro a
    constructor
    · intro h; exact ⟨fun heq => h ⟨0, by rw [wire2_0, heq]⟩, fun heq => h ⟨1, by rw [wire2_1, heq]⟩⟩
    · rintro ⟨hi, hj⟩ ⟨b, hb⟩
      fin_cases b
      · change wire2 i j hij 0 = a at hb; rw [wire2_0] at hb; exact hi hb.symm
      · change wire2 i j hij 1 = a at hb; rw [wire2_1] at hb; exact hj hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire2_0, wire2_1]
  change (if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a then
      M (y i, y j) (z i, z j) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (fun a ha => let h := (hrange a).mp ha; h1 a h.1 h.2), if_pos h1]
  · rw [if_neg (fun h => h1 fun a hi hj => h a ((hrange a).mpr ⟨hi, hj⟩)), if_neg h1]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z = _
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z i (!z i)
    · subst hy; simp
    · rw [if_neg hy]
      have hne : y i = z i := by
        by_contra h; apply hy; funext a
        by_cases ha : a = i
        · subst ha; cases hyi : y a <;> cases hzi : z a <;> simp_all
        · simp [ha, hother a ha]
      simp [hne]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z i (!z i) := fun h => hother fun a ha => by simp [h, ha]
    rw [if_neg hy]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
    (wire2 i j hij) y z = _
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z j (xor (z j) (z i))
    · subst hy; rw [if_pos rfl, if_pos ⟨by simp [hij], by simp⟩]
    · rw [if_neg hy]
      have hnot : ¬ (y i = z i ∧ y j = xor (z j) (z i)) := by
        rintro ⟨hi, hj⟩; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simp [hj]
        · by_cases hai : a = i
          · subst hai; simp [hi, haj]
          · simp [haj, hother a hai haj]
      rw [if_neg hnot]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z j (xor (z j) (z i)) := fun h => hother fun a _ haj => by simp [h, haj]
    rw [if_neg hy]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (phaseS.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [phaseS]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [phaseS, Matrix.diagonal, hne]
    · rfl

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [gateT]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [gateT, Matrix.diagonal, hne]
    · rfl

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_f : Function.update q i false = y ↔ y i = false := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    have hy_t : Function.update q i true = y ↔ y i = true := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    cases hyi : y i
    · have hf : Function.update q i false = y := hy_f.mpr hyi
      have ht : Function.update q i true ≠ y := fun h => by have := hy_t.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : Function.update q i false ≠ y := fun h => by have := hy_f.mp h; simp_all
      have ht : Function.update q i true = y := hy_t.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hf : Function.update q i false ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    have ht : Function.update q i true ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    rw [if_neg hf, if_neg ht]; simp

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  have h : tdg i = ([.s i] ++ [.s i]) ++ ([.s i] ++ [.t i]) := rfl
  rw [h, circUnitary_append, circUnitary_append, circUnitary_append, act_mul, act_mul, act_mul]
  simp only [act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]
    congr 1
    rw [Complex.I_mul_I]
    ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using (congrArg (fun r : ℝ => (r : ℂ)) hr)

def q3 (a b c : Bool) : Qubits 3
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl

@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl

@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  ext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c x : Bool) : Function.update (q3 a b c) 2 x = q3 a b x := by
  ext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c x : Bool) : Function.update (q3 a b c) 1 x = q3 a x c := by
  ext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, smul_add, smul_smul]
  rw [add_add_add_comm]; congr 1
  · rw [← add_smul]; congr 1; ring
  · rw [← add_smul]; congr 1; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

def ccx3Mid : List (Instr 3) :=
  [.h 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .h 2]

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ [.t 1, .cnot 0 1 (by decide), .t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)]

lemma ccx3_length_eq : ccx3.length = 24 := rfl

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z; rw [← mul_assoc, omega_sq]
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  have hsplit : ccx3Mid =
      [.h 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.h 2] := by simp [ccx3Mid, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]
  simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02,
        if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 true false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_pos rfl, ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false true (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
      have h1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * β₀) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have h2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * α₀) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true (s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))))
        (s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))) = _
      rw [h1, h2]; cases c <;> simp [ket3, α₀, β₀]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  rw [q3_eq_iff q]
  change act (circUnitary ccx3) (ket (q3 (q 0) (q 1) (q 2))) =
      ket (Function.update (q3 (q 0) (q 1) (q 2)) 2 (xor (q 2) (q 0 && q 1)))
  rw [update_q3_2]
  have hsplit : ccx3 =
      ccx3Mid ++ [.t 1] ++ [.cnot 0 1 (by decide)] ++ [.t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)] := by
    simp [ccx3, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket]
  change act (circUnitary [.cnot 0 1 (by decide)]) (act (circUnitary (tdg 1))
    (act (circUnitary [.t 0]) (act (circUnitary [.cnot 0 1 (by decide)])
      (act (circUnitary [.t 1]) ((if q 0 && q 1 then -Complex.I else 1) •
        ket (q3 (q 0) (q 1) (xor (q 2) (q 0 && q 1)))))))) = _
  have hω1 : Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
    calc Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4))
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  have hω2 : (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4)
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  cases h0 : q 0 <;> cases h1 : q 1
  · simp only [act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, smul_smul, hω2, one_smul]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  apply matrix_eq_of_act_ket; intro q; rw [act_ccx3_ket, act_permMat]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i; have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]; congr 1; exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha; have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu; funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _; have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]; symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff : ((∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin m, b ∉ Set.range w → y (e b) = z (e b))) ↔
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) := by
    constructor
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · rcases hae with ⟨b, rfl⟩; exact h2 b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
      · exact h1 a hae
    · intro h
      refine ⟨fun a ha => h a fun ⟨i, hi⟩ => ha ⟨w i, by simpa using hi⟩, ?_⟩
      intro b hb; apply h (e b); rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
  have hc1 : (y ∘ e) ∘ w = y ∘ ⇑(w.trans e) := rfl
  have hc2 : (z ∘ e) ∘ w = z ∘ ⇑(w.trans e) := rfl
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · by_cases h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b
    · have h3 : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, hc1, hc2]
    · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
  · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (ins : Instr m) :
    embedOp (instrApp (mapInstr e ins)).gate.mat (instrApp (mapInstr e ins)).wires =
      embedOp (instrApp ins).gate.mat ((instrApp ins).wires.trans e) := by
  cases ins with
  | h i | s i | t i | x i => simp only [mapInstr, instrApp]; congr 1
  | cnot i j hij => simp only [mapInstr, instrApp]; congr 1; ext a; fin_cases a <;> rfl

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g c ih =>
    have hc1 : mapCirc e (g :: c) = [mapInstr e g] ++ mapCirc e c := rfl
    have hc2 : g :: c = [g] ++ c := rfl
    rw [hc1, hc2, circUnitary_append, circUnitary_append, ih, embedOp_mul]
    congr 1
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    rw [instrApp_mapInstr, ← embedOp_trans]

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] lemma wire3_0 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := rfl

@[simp] lemma wire3_1 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := rfl

@[simp] lemma wire3_2 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := rfl

lemma embedOp_wire3_ccx {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 i j k hij hik hjk) =
      permMat (fun q : Qubits n => Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z k (xor (z k) (z i && z j))
  · subst hy; rw [if_pos rfl, if_pos]
    · rw [if_pos]; funext a
      match a with
      | ⟨0, _⟩ => change Function.update z k (xor (z k) (z i && z j)) i = z i; exact Function.update_of_ne hik _ _
      | ⟨1, _⟩ => change Function.update z k (xor (z k) (z i && z j)) j = z j; exact Function.update_of_ne hjk _ _
      | ⟨2, _⟩ => change Function.update z k (xor (z k) (z i && z j)) k = xor (z k) (z i && z j); exact Function.update_self _ _ _
    · intro a ha; have hak : a ≠ k := fun heq => ha ⟨2, by rw [wire3_2, heq]⟩; simp [hak]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ e = Function.update (z ∘ e) 2 (xor ((z ∘ e) 2) ((z ∘ e) 0 && (z ∘ e) 1))
      · exfalso; apply hy; funext a
        by_cases hak : a = k
        · rw [hak]; simpa [e] using congrFun h2 2
        · by_cases hai : a = i
          · rw [hai, Function.update_of_ne hik]; simpa [e] using congrFun h2 0
          · by_cases haj : a = j
            · rw [haj, Function.update_of_ne hjk]; simpa [e] using congrFun h2 1
            · have ha_range : a ∉ Set.range e := by
                rintro ⟨⟨b, hb_lt⟩, hb⟩
                rcases b with _ | _ | _ | _
                · change wire3 i j k hij hik hjk 0 = a at hb; rw [wire3_0] at hb; exact hai hb.symm
                · change wire3 i j k hij hik hjk 1 = a at hb; rw [wire3_1] at hb; exact haj hb.symm
                · change wire3 i j k hij hik hjk 2 = a at hb; rw [wire3_2] at hb; exact hak hb.symm
                · omega
              simpa [hak] using h1 a ha_range
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

/-! ### Reversible `Op` engine on `ℕ → Bool` -/

abbrev Op := ℕ × ℕ × ℕ × ℕ

@[reducible] def opX (i : ℕ) : Op := (0, i, 0, 0)

@[reducible] def opCnot (c t : ℕ) : Op := (1, c, t, 0)

@[reducible] def opCcx (a b c : ℕ) : Op := (2, a, b, c)

def evalOp (op : Op) (s : ℕ → Bool) : ℕ → Bool :=
  if op.1 = 0 then Function.update s op.2.1 (!s op.2.1)
  else if op.1 = 1 then Function.update s op.2.2.1 (xor (s op.2.2.1) (s op.2.1))
  else if op.1 = 2 then Function.update s op.2.2.2 (xor (s op.2.2.2) (s op.2.1 && s op.2.2.1))
  else s

def evalOps (ops : List Op) (s : ℕ → Bool) : ℕ → Bool :=
  ops.foldl (fun st op => evalOp op st) s

def ValidOp (W : ℕ) (op : Op) : Prop :=
  (op.1 = 0 ∧ op.2.1 < W) ∨
  (op.1 = 1 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1) ∨
  (op.1 = 2 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
    op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2)

def opTarget (op : Op) : ℕ :=
  if op.1 = 0 then op.2.1 else if op.1 = 1 then op.2.2.1 else op.2.2.2

def opAllWires (P : ℕ → Prop) (op : Op) : Prop :=
  (op.1 = 0 ∧ P op.2.1) ∨
  (op.1 = 1 ∧ P op.2.1 ∧ P op.2.2.1) ∨
  (op.1 = 2 ∧ P op.2.1 ∧ P op.2.2.1 ∧ P op.2.2.2)

@[simp] lemma evalOps_nil (s : ℕ → Bool) : evalOps [] s = s := rfl

@[simp] lemma evalOps_cons (op : Op) (ops : List Op) (s : ℕ → Bool) :
    evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl

@[simp] lemma evalOps_append (l₁ l₂ : List Op) (s : ℕ → Bool) :
    evalOps (l₁ ++ l₂) s = evalOps l₂ (evalOps l₁ s) := List.foldl_append

lemma evalOp_involutive {W : ℕ} {op : Op} (hv : ValidOp W op) (s : ℕ → Bool) :
    evalOp op (evalOp op s) = s := by
  funext k
  rcases hv with ⟨h0, _⟩ | ⟨h1, _, _, hne⟩ | ⟨h2, _, _, _, _, h13, h23⟩
  · simp only [evalOp, h0, ↓reduceIte]; by_cases hk : k = op.2.1 <;> simp [hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hk : k = op.2.2.1
    · subst hk; simp only [Function.update_self, Function.update_of_ne hne]
      cases s op.2.1 <;> cases s op.2.2.1 <;> rfl
    · simp [hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases hk : k = op.2.2.2
    · subst hk; simp only [Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23]
      cases s op.2.1 <;> cases s op.2.2.1 <;> cases s op.2.2.2 <;> rfl
    · simp [hk]

lemma evalOps_reverse {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) (s : ℕ → Bool) :
    evalOps ops.reverse (evalOps ops s) = s := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.reverse_cons, evalOps_append]
    have hs1 : evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl
    rw [hs1, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)) (evalOp op s), evalOps_cons, evalOps_nil]
    exact evalOp_involutive (hv op List.mem_cons_self) s

lemma evalOp_outside (op : Op) (s : ℕ → Bool) {k : ℕ} (hk : opTarget op ≠ k) :
    evalOp op s k = s k := by
  unfold evalOp
  split_ifs with h0 h1 h2
  · have hne : k ≠ op.2.1 := fun h => hk (by simp [opTarget, h0, h]); simp [hne]
  · have hne : k ≠ op.2.2.1 := fun h => hk (by simp [opTarget, h1, h]); simp [hne]
  · have hne : k ≠ op.2.2.2 := fun h => hk (by simp [opTarget, h2, h]); simp [hne]
  · rfl

lemma evalOps_unchanged (ops : List Op) (s : ℕ → Bool) {k : ℕ} (hk : ∀ op ∈ ops, opTarget op ≠ k) :
    evalOps ops s k = s k := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [evalOps_cons, ih (evalOp op s) (fun g hg => hk g (List.mem_cons_of_mem op hg))]
    exact evalOp_outside op s (hk op List.mem_cons_self)

lemma opAllWires_target {P : ℕ → Prop} {op : Op} (h : opAllWires P op) : P (opTarget op) := by
  rcases h with ⟨h0, h1⟩ | ⟨h1, _, h2⟩ | ⟨h2, _, _, h3⟩
  · simpa [opTarget, h0] using h1
  · simpa [opTarget, h1] using h2
  · simpa [opTarget, h2] using h3

lemma evalOp_congr_on (P : ℕ → Prop) {op : Op} (hp : opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOp op s₁ k = evalOp op s₂ k := by
  intro k hk
  rcases hp with ⟨h0, h1⟩ | ⟨h1, ha, hb⟩ | ⟨h2, ha, hb, hc⟩
  · simp only [evalOp, h0, ↓reduceIte]
    by_cases heq : k = op.2.1
    · subst heq; simp [hs _ hk]
    · simp [heq, hs k hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases heq : k = op.2.2.1
    · subst heq; simp [hs _ ha, hs _ hb]
    · simp [heq, hs k hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases heq : k = op.2.2.2
    · subst heq; simp [hs _ ha, hs _ hb, hs _ hc]
    · simp [heq, hs k hk]

lemma evalOps_congr_on (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hp g (List.mem_cons_of_mem op hg))
      (evalOp_congr_on P (hp op List.mem_cons_self) hs) k hk

lemma evalOps_preserves_not (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    (s : ℕ → Bool) : ∀ k, ¬ P k → evalOps ops s k = s k := by
  intro k hnk
  exact evalOps_unchanged ops s fun op hop heq => hnk (heq ▸ opAllWires_target (hp op hop))

lemma evalOps_bennett_at {W : ℕ} (outP : ℕ → Prop) (compOps copyOps : List Op) (s : ℕ → Bool)
    (hcompV : ∀ op ∈ compOps, ValidOp W op)
    (hcompW : ∀ op ∈ compOps, opAllWires (fun k => ¬ outP k) op)
    (hcopy_out : ∀ k, ¬ outP k → evalOps copyOps (evalOps compOps s) k = evalOps compOps s k) :
    (∀ k, ¬ outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k = s k) ∧
    (∀ k, outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k =
      evalOps copyOps (evalOps compOps s) k) := by
  have hrevW : ∀ op ∈ compOps.reverse, opAllWires (fun k => ¬ outP k) op := fun op hop =>
    hcompW op (List.mem_reverse.mp hop)
  rw [evalOps_append, evalOps_append]
  constructor
  · intro k hk
    have hcongr := evalOps_congr_on (fun j => ¬ outP j) compOps.reverse hrevW hcopy_out k hk
    rw [hcongr, evalOps_reverse compOps hcompV s]
  · intro k hk
    exact evalOps_preserves_not (fun j => ¬ outP j) compOps.reverse hrevW _ k (not_not.mpr hk)

def expandOp (W : ℕ) (op : Op) : List (Instr W) :=
  if op.1 = 0 then
    if hi : op.2.1 < W then [.x ⟨op.2.1, hi⟩] else []
  else if op.1 = 1 then
    if hct : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1 then
      [.cnot ⟨op.2.1, hct.1⟩ ⟨op.2.2.1, hct.2.1⟩ (fun h => hct.2.2 (congrArg Fin.val h))]
    else []
  else if op.1 = 2 then
    if habc : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
        op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2 then
      mapCirc (wire3 ⟨op.2.1, habc.1⟩ ⟨op.2.2.1, habc.2.1⟩ ⟨op.2.2.2, habc.2.2.1⟩
        (fun h => habc.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileOps (W : ℕ) (ops : List Op) : List (Instr W) :=
  ops.flatMap (expandOp W)

lemma expandOp_length_le (W : ℕ) (op : Op) : (expandOp W op).length ≤ 24 := by
  unfold expandOp; split_ifs; all_goals simp [mapCirc, ccx3_length_eq]

lemma compileOps_length_le (W : ℕ) (ops : List Op) :
    (compileOps W ops).length ≤ 24 * ops.length := by
  induction ops with
  | nil => simp [compileOps]
  | cons op ops ih =>
    simp only [compileOps, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := expandOp_length_le W op
    have h2 : (ops.flatMap (expandOp W)).length ≤ 24 * ops.length := ih
    omega

def toInf {W : ℕ} (q : Qubits W) : ℕ → Bool := fun k => if hk : k < W then q ⟨k, hk⟩ else false

def ofInf {W : ℕ} (s : ℕ → Bool) : Qubits W := fun i => s i.val

@[simp] lemma ofInf_toInf {W : ℕ} (q : Qubits W) : ofInf (toInf q) = q := by
  funext i; simp [ofInf, toInf, i.isLt]

lemma toInf_ofInf_agree {W : ℕ} (s : ℕ → Bool) : ∀ k < W, toInf (ofInf s : Qubits W) k = s k := by
  intro k hk; simp [toInf, ofInf, hk]

lemma evalOp_agree {W : ℕ} {op : Op} (hv : ValidOp W op) {s₁ s₂ : ℕ → Bool}
    (hs : ∀ k < W, s₁ k = s₂ k) : ∀ k < W, evalOp op s₁ k = evalOp op s₂ k := by
  have hop : opAllWires (fun k => k < W) op := by
    rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, _⟩ | ⟨h2, ha, hb, hc, _, _, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h1, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨h2, ha, hb, hc⟩)
  exact evalOp_congr_on (fun k => k < W) hop hs

lemma evalOps_agree {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k < W, s₁ k = s₂ k) :
    ∀ k < W, evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (evalOp_agree (hv op List.mem_cons_self) hs) k hk

lemma circUnitary_expandOp {W : ℕ} {op : Op} (hv : ValidOp W op) :
    circUnitary (expandOp W op) = permMat (fun q : Qubits W => ofInf (evalOp op (toInf q))) := by
  rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, hne⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
  · simp only [expandOp, h0, ↓reduceIte, ↓reduceDIte, h1, instr_x_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h0, ↓reduceIte, Function.update_apply]
    by_cases ha' : a.val = op.2.1
    · have : a = ⟨op.2.1, h1⟩ := Fin.ext ha'; subst this; simp [h1]
    · have : a ≠ ⟨op.2.1, h1⟩ := fun h => ha' (congrArg Fin.val h); simp [ha', this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_pos h1, dif_pos ⟨ha, hb, hne⟩, instr_cnot_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.1
    · have : a = ⟨op.2.2.1, hb⟩ := Fin.ext h; subst this; simp [ha, hb]
    · have : a ≠ ⟨op.2.2.1, hb⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_neg (by omega), if_pos h2,
      dif_pos ⟨ha, hb, hc, h12, h13, h23⟩, circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.2
    · have : a = ⟨op.2.2.2, hc⟩ := Fin.ext h; subst this; simp [ha, hb, hc]
    · have : a ≠ ⟨op.2.2.2, hc⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]

lemma circUnitary_compileOps {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    circUnitary (compileOps W ops) = permMat (fun q : Qubits W => ofInf (evalOps ops (toInf q))) := by
  induction ops with
  | nil =>
    simp only [compileOps, List.flatMap_nil, circUnitary_nil, evalOps_nil, ofInf_toInf]
    ext y z; simp [permMat, Matrix.one_apply]
  | cons op ops ih =>
    have hc : compileOps W (op :: ops) = expandOp W op ++ compileOps W ops := rfl
    rw [hc, circUnitary_append, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)),
      circUnitary_expandOp (hv op List.mem_cons_self), permMat_mul]
    congr 1; funext q i; simp only [Function.comp_apply, ofInf]
    exact evalOps_agree ops (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (toInf_ofInf_agree (evalOp op (toInf q))) i.val i.isLt

lemma natBits_getElem?_getD (n i : ℕ) : n.bits[i]?.getD false = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    cases i with
    | zero =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp
    | succ i =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp [ih i, Nat.testBit_bit_succ]

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega

def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ :=
  fuel.filter (fun i => decide (i < n))

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

lemma rangeFuel_eq_range {N n : ℕ} (hn : n ≤ N) :
    rangeFuel (List.range N) n = List.range n := filter_range_lt_eq hn

def cnotCopyOps (fuel : List ℕ) (src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCnot (src + i) (dst + i))

def ctrlCopyOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCcx ctrl (src + i) (dst + i))

def ctrlCopyInvOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  [opX ctrl] ++ ctrlCopyOps fuel ctrl src dst len ++ [opX ctrl]

def swapRangeOps (fuel : List ℕ) (a b len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])

def initConstOps (fuel : List ℕ) (dst val len : ℕ) : List Op :=
  ((rangeFuel fuel len).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))

def flipRangeOps (fuel : List ℕ) (dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opX (dst + i))

def rippleAddOps (fuel : List ℕ) (a b d c len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i =>
    [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
     opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
     opCnot (c + i) (d + i)])

lemma cnotCopyOps_valid {W N src dst len : ℕ} (hN : len ≤ N) (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, ValidOp W op := by
  intro op hop
  simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opCnot]
  exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma ctrlCopyOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N) (hc : ctrl < W)
    (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opCcx]
  exact Or.inr (Or.inr ⟨rfl, hc, by omega, by omega, by omega, by omega, by omega⟩)

lemma ctrlCopyInvOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N) (hc : ctrl < W)
    (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h1) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_valid hN hc hs hd hc1 hc2 hdisj op h1
  · exact Or.inl ⟨rfl, hc⟩

lemma swapRangeOps_valid {W N a b len : ℕ} (hN : len ≤ N) (ha : a + len ≤ W) (hb : b + len ≤ W)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) :
    ∀ op ∈ swapRangeOps (List.range N) a b len, ValidOp W op := by
  intro op hop
  simp only [swapRangeOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl⟩ <;> dsimp only [ValidOp, opCnot]
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma initConstOps_valid {W N dst val len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ initConstOps (List.range N) dst val len, ValidOp W op := by
  intro op hop
  simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter, List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩
  dsimp only [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma flipRangeOps_valid {W N dst len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, ValidOp W op := by
  intro op hop
  simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma rippleAddOps_valid {W N a b d c len : ℕ} (hN : len ≤ N)
    (ha : a + len ≤ W) (hb : b + len ≤ W) (hd : d + len ≤ W) (hc : c + len + 1 ≤ W)
    (hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, ValidOp W op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩ <;> dsimp only [ValidOp, opCnot, opCcx]
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma cnotCopyOps_eval {N src dst len : ℕ} (hN : len ≤ N)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (cnotCopyOps (List.range N) src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCnot (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hsrc, if_neg (fun h => hlt h.2), show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [cnotCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (_hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCcx ctrl (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hctrl : ¬ (dst ≤ ctrl ∧ ctrl < dst + m) := by omega
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hctrl, if_neg hsrc, if_neg (fun h => hlt h.2), show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [ctrlCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyInvOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyInvOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (!(s ctrl) && s (src + (k - dst))) else s k := by
  intro k
  simp only [ctrlCopyInvOps, evalOps_append, evalOps_cons, evalOps_nil]
  have hmid := ctrlCopyOps_eval hN hc1 hc2 hdisj (evalOp (opX ctrl) s)
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply] at hmid ⊢
  by_cases hk : k = ctrl
  · rw [hk, if_pos rfl, hmid]
    have hnc : ¬ (dst ≤ ctrl ∧ ctrl < dst + len) := by omega
    rw [if_neg hnc, if_neg hnc, if_pos rfl]; cases s ctrl <;> rfl
  · rw [if_neg hk, hmid]
    have hcc : ∀ i, i < len → src + i ≠ ctrl := by intro i hi; omega
    by_cases hrange : dst ≤ k ∧ k < dst + len
    · have hcneq : src + (k - dst) ≠ ctrl := hcc (k - dst) (by omega)
      rw [if_pos hrange, if_pos hrange, if_neg hk, if_neg hcneq]
    · rw [if_neg hrange, if_neg hrange, if_neg hk]

lemma swapRangeOps_eval {N a b len : ℕ} (hN : len ≤ N)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) (s : ℕ → Bool) :
    ∀ k, evalOps (swapRangeOps (List.range N) a b len) s k =
      if a ≤ k ∧ k < a + len then s (b + (k - a))
      else if b ≤ k ∧ k < b + len then s (a + (k - b))
      else s k := by
  have hstep : ∀ (i : ℕ) (_hi : i < len) (st : ℕ → Bool) k,
      evalOps [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)] st k =
        if k = a + i then st (b + i) else if k = b + i then st (a + i) else st k := by
    intro i hi st k
    have hne : a + i ≠ b + i := by omega
    simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      Function.update_apply]
    by_cases ha : k = a + i
    · rw [ha]; simp only [↓reduceIte, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
    · by_cases hb : k = b + i
      · rw [hb]; have hba : b + i ≠ a + i := hne.symm
        simp only [↓reduceIte, hba, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
      · simp only [if_neg ha, if_neg hb]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])) s k =
        if a ≤ k ∧ k < a + m then s (b + (k - a))
        else if b ≤ k ∧ k < b + m then s (a + (k - b))
        else s k := by
    intro m hm; induction m with
    | zero => intro k; simp; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      rw [hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)]
      have hst := ih (Nat.le_of_lt hm); rw [hst, hst, hst]
      by_cases hka : k = a + m
      · rw [hka]
        have h1 : a ≤ a + m ∧ a + m < a + (m + 1) := by omega
        have h2 : ¬ (a ≤ b + m ∧ b + m < a + m) := by omega
        have h3 : ¬ (b ≤ b + m ∧ b + m < b + m) := by omega
        rw [if_pos rfl, if_pos h1, if_neg h2, if_neg h3]; congr 1; omega
      · by_cases hkb : k = b + m
        · rw [hkb]; have hna0 : b + m ≠ a + m := by omega
          have h1 : ¬ (a ≤ b + m ∧ b + m < a + (m + 1)) := by omega
          have h2 : b ≤ b + m ∧ b + m < b + (m + 1) := by omega
          have h3 : ¬ (a ≤ a + m ∧ a + m < a + m) := by omega
          have h4 : ¬ (b ≤ a + m ∧ a + m < b + m) := by omega
          rw [if_neg hna0, if_pos rfl, if_neg h1, if_pos h2, if_neg h3, if_neg h4]; congr 1; omega
        · rw [if_neg hka, if_neg hkb]; split_ifs <;> first | (congr 1; omega) | rfl
  intro k; simpa [swapRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma initConstOps_eval {N dst val len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (initConstOps (List.range N) dst val len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (val.testBit (k - dst)) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps (((List.range m).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (val.testBit (k - dst)) else s k := by
    intro m hm; induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      have hst := ih (Nat.le_of_lt hm)
      cases hbit : val.bits[m]?.getD false
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; rw [hst]
        by_cases hkm : k = dst + m
        · rw [hkm]; have htb : val.testBit m = false := by rw [← natBits_getElem?_getD, hbit]
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          have h2 : ¬ (dst ≤ dst + m ∧ dst + m < dst + m) := by omega
          rw [if_neg h2, if_pos h1, show dst + m - dst = m by omega, htb, Bool.xor_false]
        · split_ifs <;> first | rfl | omega
      · simp only [↓reduceIte, List.map_append, List.map_singleton, evalOps_append, evalOps_cons,
          evalOps_nil, evalOp, opX, Function.update_apply]
        by_cases hkm : k = dst + m
        · rw [hkm, if_pos rfl, hst]; have htb : val.testBit m = true := by rw [← natBits_getElem?_getD, hbit]
          have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          rw [if_neg (fun h => hlt h.2), if_pos h1, show dst + m - dst = m by omega, htb, Bool.xor_true]
        · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [initConstOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma flipRangeOps_eval {N dst len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (flipRangeOps (List.range N) dst len) s k =
      if dst ≤ k ∧ k < dst + len then !s k else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then !s k else s k := by
    intro m hm; induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst]; have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_neg (fun h => hlt h.2), if_pos h1]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [flipRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma rippleAdd_bit_carry (x y : ℕ) (cin : Bool) (i : ℕ) :
    let tot := x + y + cin.toNat
    let c := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
    tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) ∧
    c (i + 1) = xor (x.testBit i && y.testBit i) (xor (x.testBit i) (y.testBit i) && c i) := by
  intro tot c
  set r := x % 2 ^ i + y % 2 ^ i + cin.toNat
  have hx : x % 2 ^ (i + 1) = x % 2 ^ i + (x.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  have hy : y % 2 ^ (i + 1) = y % 2 ^ i + (y.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with h | h <;> simp [h]
  have hdiv : tot / 2 ^ i = x / 2 ^ i + y / 2 ^ i + (r / 2 ^ i) := by
    have hxt := Nat.div_add_mod x (2 ^ i)
    have hyt := Nat.div_add_mod y (2 ^ i)
    have hsum : tot = r + (x / 2 ^ i + y / 2 ^ i) * 2 ^ i := by dsimp [tot, r]; linarith
    rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
  have htb : ∀ n : ℕ, n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
    intro n; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]
  have hrbnd : r < 2 * 2 ^ i := by
    have h1 := Nat.mod_lt x (Nat.two_pow_pos i)
    have h2 := Nat.mod_lt y (Nat.two_pow_pos i)
    dsimp [r]; cases cin <;> simp <;> omega
  have hci : c i = decide (r / 2 ^ i = 1) := by
    dsimp [c]; change decide (2 ^ i ≤ r) = decide (r / 2 ^ i = 1)
    by_cases hle : 2 ^ i ≤ r
    · have hdiv1 : r / 2 ^ i = 1 := Nat.div_eq_of_lt_le (by omega) (by simpa [two_mul] using hrbnd)
      rw [decide_eq_true hle, decide_eq_true hdiv1]
    · have hdiv0 : r / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [decide_eq_false hle, decide_eq_false (by omega)]
  have htot_bit : tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) := by
    rw [htb tot, htb x, htb y, hci, hdiv]
    have hrl : r / 2 ^ i < 2 := Nat.div_lt_of_lt_mul (mul_comm 2 (2 ^ i) ▸ hrbnd)
    have hrl01 : r / 2 ^ i = 0 ∨ r / 2 ^ i = 1 := by
      rcases h : r / 2 ^ i with _ | _ | n <;> simp_all
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with hx0 | hx0 <;>
      rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hy0 | hy0 <;>
      rcases hrl01 with hrl_eq | hrl_eq <;>
      (rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0, hrl_eq]; simp)
  refine ⟨htot_bit, ?_⟩
  dsimp [c]
  have hr2 : x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + cin.toNat =
      r + ((x.testBit i).toNat + (y.testBit i).toNat) * 2 ^ i := by rw [hx, hy]; dsimp [r]; ring
  rw [hr2, Nat.pow_succ']; have hr_def : x % 2 ^ i + y % 2 ^ i + cin.toNat = r := rfl; rw [hr_def]
  by_cases hci_b : 2 ^ i ≤ r <;> cases hbx : x.testBit i <;> cases hby : y.testBit i
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]; rw [decide_eq_false (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true]; rw [decide_eq_true (by omega), decide_eq_false hci_b]; rfl

lemma rippleAddOps_eval {N a b d c len : ℕ} (hN : len ≤ N)
    (_hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d)
    (x y : ℕ) (cin : Bool) (s : ℕ → Bool)
    (ha_val : ∀ i < len, s (a + i) = x.testBit i)
    (hb_val : ∀ i < len, s (b + i) = y.testBit i)
    (hd_zero : ∀ i < len, s (d + i) = false)
    (hc_zero : s c = cin ∧ ∀ i < len, s (c + i + 1) = false) :
    ∀ k, evalOps (rippleAddOps (List.range N) a b d c len) s k =
      if d ≤ k ∧ k < d + len then (x + y + cin.toNat).testBit (k - d)
      else if c + 1 ≤ k ∧ k < c + len + 1 then
        decide (2 ^ (k - c) ≤ x % 2 ^ (k - c) + y % 2 ^ (k - c) + cin.toNat)
      else s k := by
  let carry := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
  have hcarry0 : carry 0 = cin := by cases cin <;> simp [carry, Nat.mod_one]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s k =
        if d ≤ k ∧ k < d + m then (x + y + cin.toNat).testBit (k - d)
        else if c + 1 ≤ k ∧ k < c + m + 1 then carry (k - c)
        else s k := by
    intro m hm; induction m with
    | zero => intro k; simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      obtain ⟨st, hst_def⟩ : ∃ st', evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s = st' := ⟨_, rfl⟩
      rw [hst_def]
      have hst : ∀ j, st j =
          if d ≤ j ∧ j < d + m then (x + y + cin.toNat).testBit (j - d)
          else if c + 1 ≤ j ∧ j < c + m + 1 then carry (j - c)
          else s j := by rw [← hst_def]; exact ih (Nat.le_of_lt hm)
      have hm_lt : m < len := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have h_am : st (a + m) = x.testBit m := by rw [hst]; split_ifs <;> first | omega | exact ha_val m hm_lt
      have h_bm : st (b + m) = y.testBit m := by rw [hst]; split_ifs <;> first | omega | exact hb_val m hm_lt
      have h_dm : st (d + m) = false := by rw [hst]; split_ifs <;> first | omega | exact hd_zero m hm_lt
      have h_cm : st (c + m) = carry m := by
        rw [hst]; cases m with
        | zero => rw [if_neg (by omega), if_neg (by omega), Nat.add_zero, hc_zero.1, hcarry0]
        | succ m' => rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      have h_cm1 : st (c + m + 1) = false := by rw [hst]; split_ifs <;> first | omega | exact hc_zero.2 m hm_lt
      have hbc_step := rippleAdd_bit_carry x y cin m
      have hne_ad : a + m ≠ d + m := by omega
      have hne_bd : b + m ≠ d + m := by omega
      have hne_cd : c + m ≠ d + m := by omega
      have hne_ac : a + m ≠ c + m + 1 := by omega
      have hne_bc : b + m ≠ c + m + 1 := by omega
      have hne_dc : d + m ≠ c + m + 1 := by omega
      have hne_cc : c + m ≠ c + m + 1 := by omega
      simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, opCcx, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkd : k = d + m
      · rw [hkd]; simp only [↓reduceIte, hne_bd, hne_cd, hne_dc, hne_cc, h_dm, h_am, h_bm, h_cm]
        have h1 : d ≤ d + m ∧ d + m < d + (m + 1) := by omega
        rw [if_pos h1, show d + m - d = m by omega, hbc_step.1]
        change (false ^^ x.testBit m ^^ y.testBit m ^^ carry m) = (x.testBit m ^^ y.testBit m ^^ carry m)
        cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
      · by_cases hkc1 : k = c + m + 1
        · rw [hkc1]; simp only [↓reduceIte, hne_ad, hne_bd, hne_cd, hne_dc, hne_dc.symm, hne_cc,
            h_dm, h_am, h_bm, h_cm, h_cm1]
          have h1 : ¬ (d ≤ c + m + 1 ∧ c + m + 1 < d + (m + 1)) := by omega
          have h2 : c + 1 ≤ c + m + 1 ∧ c + m + 1 < c + (m + 1) + 1 := by omega
          rw [if_neg h1, if_pos h2, show c + m + 1 - c = m + 1 by omega]
          change _ = (fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)) (m + 1)
          rw [hbc_step.2]
          change (false ^^ x.testBit m && y.testBit m ^^ (false ^^ x.testBit m ^^ y.testBit m) && carry m) =
            (x.testBit m && y.testBit m ^^ (x.testBit m ^^ y.testBit m) && carry m)
          cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
        · simp only [hkd, hkc1, ↓reduceIte]; rw [hst]; split_ifs <;> first | (congr 1; omega) | rfl
  intro k; simpa [rippleAddOps, rangeFuel_eq_range hN, carry] using haux len le_rfl k

lemma cnotCopyOps_wires {P : ℕ → Prop} {N src dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, opAllWires P op := by
  intro op hop; simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2⟩)

lemma ctrlCopyOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop; simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inr (Or.inr ⟨rfl, hc, (h i hi).1, (h i hi).2⟩)

lemma ctrlCopyInvOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop; simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h1) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_wires hN hc h op h1
  · exact Or.inl ⟨rfl, hc⟩

lemma initConstOps_wires {P : ℕ → Prop} {N dst val len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ initConstOps (List.range N) dst val len, opAllWires P op := by
  intro op hop; simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter, List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩; exact Or.inl ⟨rfl, h i hi⟩

lemma flipRangeOps_wires {P : ℕ → Prop} {N dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, opAllWires P op := by
  intro op hop; simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inl ⟨rfl, h i hi⟩

lemma rippleAddOps_wires {P : ℕ → Prop} {N a b d c len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (a + i) ∧ P (b + i) ∧ P (d + i) ∧ P (c + i) ∧ P (c + i + 1)) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, opAllWires P op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).1, (h i hi).2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.2.2.1, (h i hi).2.2.1⟩)

lemma testBit_two_pow_add (u L i : ℕ) (hi : i < L) :
    (2 ^ L + u).testBit i = u.testBit i := by
  have h1 : ((2 ^ L + u) % 2 ^ L).testBit i = (decide (i < L) && (2 ^ L + u).testBit i) :=
    Nat.testBit_mod_two_pow (2 ^ L + u) L i
  have h2 : (u % 2 ^ L).testBit i = (decide (i < L) && u.testBit i) :=
    Nat.testBit_mod_two_pow u L i
  rw [Nat.add_mod_left] at h1
  rw [h1, decide_eq_true hi, Bool.true_and] at h2
  exact h2

lemma testBit_two_pow_sub_one_sub (L y i : ℕ) (hy : y < 2 ^ L) (hi : i < L) :
    (2 ^ L - 1 - y).testBit i = !y.testBit i := by
  induction L generalizing y i with
  | zero => omega
  | succ L ih =>
    have hy_div : y / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hy; omega)
    have hsub_eq : 2 ^ (L + 1) - 1 - y = 2 * (2 ^ L - 1 - y / 2) + (1 - y % 2) := by
      have hpow1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow; rw [Nat.pow_succ']; omega
    rw [hsub_eq]; cases i with
    | zero => rw [Nat.testBit_zero, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;> simp_all
    | succ i =>
      have hi' : i < L := Nat.lt_of_succ_lt_succ hi
      have hdiv_sub : (2 * (2 ^ L - 1 - y / 2) + (1 - y % 2)) / 2 = 2 ^ L - 1 - y / 2 := by
        rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
        · simp [hy0]; omega
        · simp [hy1]
      rw [Nat.testBit_succ, hdiv_sub, Nat.testBit_succ]; exact ih (y / 2) i hy_div hi'

def modReduceComp (fuel : List ℕ) (sOff scr K L : ℕ) : List Op :=
  initConstOps fuel scr K L ++ rippleAddOps fuel sOff scr (scr + L) (scr + 2 * L) L

def modReduceCopy (fuel : List ℕ) (xDst sOff scr L : ℕ) : List Op :=
  ctrlCopyOps fuel (scr + 3 * L) (scr + L) xDst L ++ ctrlCopyInvOps fuel (scr + 3 * L) sOff xDst L

def modReduceOps (fuel : List ℕ) (xDst sOff scr K L : ℕ) : List Op :=
  modReduceComp fuel sOff scr K L ++ modReduceCopy fuel xDst sOff scr L ++ (modReduceComp fuel sOff scr K L).reverse

lemma modReduceComp_valid {W N sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W) (hdisj : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op := by
  intro op hop; rw [modReduceComp, List.mem_append] at hop
  rcases hop with h1 | h2
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2

lemma modReduceOps_valid {W N xDst sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst) (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, ValidOp W op := by
  intro op hop; simp only [modReduceOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modReduceComp_valid hN hL hs hscr hsscr op h1
  · rw [modReduceCopy, List.mem_append] at h2; rcases h2 with h2a | h2b
    · exact ctrlCopyOps_valid hN (by omega) (by omega) hx (by omega) (by omega) (by omega) op h2a
    · exact ctrlCopyInvOps_valid hN (by omega) hs hx (by omega) (by omega) hxs.symm op h2b
  · exact modReduceComp_valid hN hL hs hscr hsscr op h3

lemma modReduceOps_eval {W N xDst sOff scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (_hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst) (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (v : ℕ) (hv : v < 2 * M)
    (s : ℕ → Bool) (hs_val : ∀ i < L, s (sOff + i) = v.testBit i) (hscr_zero : ∀ j < 3 * L + 1, s (scr + j) = false) :
    (∀ k, ¬ (xDst ≤ k ∧ k < xDst + L) → evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k = s k) ∧
    (∀ k, xDst ≤ k ∧ k < xDst + L → evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k = xor (s k) ((v % M).testBit (k - xDst))) := by
  let outP := fun k => xDst ≤ k ∧ k < xDst + L
  have hcompV : ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op := modReduceComp_valid hN hL hs hscr hsscr
  have hcompW : ∀ op ∈ modReduceComp (List.range N) sOff scr K L, opAllWires (fun k => ¬ outP k) op := by
    intro op hop; rw [modReduceComp, List.mem_append] at hop; rcases hop with h1 | h2
    · exact initConstOps_wires hN (fun i hi => by dsimp [outP]; omega) op h1
    · exact rippleAddOps_wires hN (fun i hi => by dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) op h2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (initConstOps (List.range N) scr K L) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (K.testBit (k - scr)) else s k := by
    rw [← hs1_def]; exact initConstOps_eval hN s
  have hs1_sOff : ∀ i < L, s1 (sOff + i) = v.testBit i := fun i hi => by rw [hs1, if_neg (by omega)]; exact hs_val i hi
  have hs1_K : ∀ i < L, s1 (scr + i) = K.testBit i := fun i hi => by
    rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
  have hs1_diff : ∀ i < L, s1 (scr + L + i) = false := fun i hi => by
    rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
  have hs1_c : s1 (scr + 2 * L) = false ∧ ∀ i < L, s1 (scr + 2 * L + i + 1) = false :=
    ⟨by rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega),
     fun i hi => by rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)⟩
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (modReduceComp (List.range N) sOff scr K L) s = s2 := ⟨_, rfl⟩
  have hs2_eval : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (v + K + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ v % 2 ^ (k - (scr + 2 * L)) + K % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    rw [← hs2_def, modReduceComp, evalOps_append, hs1_def]
    exact rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v K false s1 hs1_sOff hs1_K hs1_diff hs1_c
  have hcopy_eval : ∀ k, evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k =
      if xDst ≤ k ∧ k < xDst + L then xor (s k) ((v % M).testBit (k - xDst)) else s2 k := by
    intro k; rw [modReduceCopy, evalOps_append]
    obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (ctrlCopyOps (List.range N) (scr + 3 * L) (scr + L) xDst L) s2 = s3 := ⟨_, rfl⟩
    rw [hs3_def]
    have hs3 : ∀ j, s3 j = if xDst ≤ j ∧ j < xDst + L then xor (s2 j) (s2 (scr + 3 * L) && s2 (scr + L + (j - xDst))) else s2 j := by
      rw [← hs3_def]; exact ctrlCopyOps_eval hN (by omega) (by omega) (by omega) s2
    rw [ctrlCopyInvOps_eval hN (by omega) (by omega) hxs.symm s3 k]
    by_cases hk : xDst ≤ k ∧ k < xDst + L
    · simp only [hk]
      have hs2_k : s2 k = s k := by rw [hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      have hs3_k : s3 k = xor (s k) (s2 (scr + 3 * L) && s2 (scr + L + (k - xDst))) := by rw [hs3, if_pos hk, hs2_k]
      have hs3_ctrl : s3 (scr + 3 * L) = s2 (scr + 3 * L) := by rw [hs3, if_neg (by omega)]
      have hs3_sOff : s3 (sOff + (k - xDst)) = v.testBit (k - xDst) := by
        rw [hs3, if_neg (by omega), hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
        exact hs_val (k - xDst) (by omega)
      have hv_bnd : v < 2 ^ L := by omega
      have hK_bnd : K < 2 ^ L := by rw [hK]; omega
      have hctrl_val : s2 (scr + 3 * L) = decide (M ≤ v) := by
        rw [hs2_eval, if_neg (by omega), if_pos (by omega), show scr + 3 * L - (scr + 2 * L) = L by omega,
          Nat.mod_eq_of_lt hv_bnd, Nat.mod_eq_of_lt hK_bnd, Bool.toNat_false, Nat.add_zero]
        by_cases hmv : M ≤ v
        · rw [decide_eq_true (by omega), decide_eq_true hmv]
        · rw [decide_eq_false (by omega), decide_eq_false hmv]
      rw [hs3_k, hs3_ctrl, hs3_sOff, hctrl_val]
      by_cases hmv : M ≤ v
      · have hmod : v % M = v - M := Nat.mod_eq_sub_mod hmv |>.trans (Nat.mod_eq_of_lt (by omega))
        have hdiff_val : s2 (scr + L + (k - xDst)) = (v - M).testBit (k - xDst) := by
          rw [hs2_eval, if_pos (by omega), show scr + L + (k - xDst) - (scr + L) = k - xDst by omega,
            Bool.toNat_false, Nat.add_zero, hK, show v + (2 ^ L - M) = 2 ^ L + (v - M) by omega]
          exact testBit_two_pow_add (v - M) L (k - xDst) (by omega)
        simp [hmv, hmod, hdiff_val]
      · have hmod : v % M = v := Nat.mod_eq_of_lt (by omega); simp [hmv, hmod]
    · simp only [hk, ↓reduceIte, hs3]
  have hcopy_out : ∀ k, ¬ outP k → evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k = s2 k := fun k hk => by
    rw [hcopy_eval k, if_neg hk]
  have hb := evalOps_bennett_at outP (modReduceComp (List.range N) sOff scr K L)
    (modReduceCopy (List.range N) xDst sOff scr L) s hcompV hcompW (fun k hk => by rw [hs2_def]; exact hcopy_out k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modReduceOps]; exact hb.1 k hk
  · dsimp only [modReduceOps]; rw [hb.2 k hk, hs2_def, hcopy_eval k, if_pos hk]

lemma modReduceOps_wires {P : ℕ → Prop} {N xDst sOff scr K L : ℕ} (hN : L ≤ N)
    (hx : ∀ i < L, P (xDst + i)) (hs : ∀ i < L, P (sOff + i)) (hscr : ∀ j < 3 * L + 1, P (scr + j)) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, opAllWires P op := by
  intro op hop; simp only [modReduceOps, modReduceCopy, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | (h2a | h2b)) | h3
  · simp only [modReduceComp, List.mem_append] at h1; rcases h1 with h1a | h1b
    · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1a
    · exact rippleAddOps_wires hN (fun i hi => ⟨hs i hi, hscr i (by omega),
        by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
        by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
        by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h1b
  · exact ctrlCopyOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => ⟨by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega), hx i hi⟩) op h2a
  · exact ctrlCopyInvOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => ⟨hs i hi, hx i hi⟩) op h2b
  · simp only [modReduceComp, List.mem_append] at h3; rcases h3 with h3a | h3b
    · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h3a
    · exact rippleAddOps_wires hN (fun i hi => ⟨hs i hi, hscr i (by omega),
        by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
        by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
        by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h3b

def modAddOps (fuel : List ℕ) (aOff bOff dst scr K L : ℕ) : List Op :=
  let comp := rippleAddOps fuel aOff bOff scr (scr + L) L
  let copy := modReduceOps fuel dst scr (scr + 2 * L + 1) K L
  comp ++ copy ++ comp.reverse

lemma modAddOps_valid {W N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff) (_had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff) (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff) (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, ValidOp W op := by
  intro op hop; simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega) op h3

lemma modAddOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff) (had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff) (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff) (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool) (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i) (hscr_zero : ∀ j < 5 * L + 2, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k = xor (s k) (((x + y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  let comp := rippleAddOps (List.range N) aOff bOff scr (scr + L) L
  let copy := modReduceOps (List.range N) dst scr (scr + 2 * L + 1) K L
  have hcompV : ∀ op ∈ comp, ValidOp W op := rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ comp, opAllWires (fun k => ¬ outP k) op := rippleAddOps_wires hN fun i hi => by
    dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps comp s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k =
      if scr ≤ k ∧ k < scr + L then (x + y + (false : Bool).toNat).testBit (k - scr)
      else if scr + L + 1 ≤ k ∧ k < scr + L + L + 1 then
        decide (2 ^ (k - (scr + L)) ≤ x % 2 ^ (k - (scr + L)) + y % 2 ^ (k - (scr + L)) + (false : Bool).toNat)
      else s k := by
    rw [← hs1_def]; exact rippleAddOps_eval hN hab (by omega) (by omega) (by omega) (by omega) (by omega)
      x y false s ha_val hb_val (fun i hi => hscr_zero i (by omega))
      ⟨hscr_zero L (by omega), fun i hi => by simpa [Nat.add_assoc] using hscr_zero (L + i + 1) (by omega)⟩
  have hs1_sum : ∀ i < L, s1 (scr + i) = (x + y).testBit i := fun i hi => by
    rw [hs1, if_pos (by omega), show scr + i - scr = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs1_scr2 : ∀ j < 3 * L + 1, s1 (scr + 2 * L + 1 + j) = false := fun j hj => by
    rw [hs1, if_neg (by omega), if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + 1 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (x + y) (by omega) s1 hs1_sum hs1_scr2
  have hb := evalOps_bennett_at outP comp copy s hcompV hcompW (fun k hk => by rw [hs1_def]; exact hred.1 k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modAddOps]; exact hb.1 k hk
  · dsimp only [modAddOps]; rw [hb.2 k hk, hs1_def, hred.2 k hk]
    have hs1_k : s1 k = s k := by rw [hs1, if_neg (by omega), if_neg (by omega)]
    rw [hs1_k]

lemma modAddOps_wires {P : ℕ → Prop} {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 5 * L + 2, P (scr + j)) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, opAllWires P op := by
  intro op hop; simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_wires hN (fun i hi => ⟨ha i hi, hb i hi, hscr i (by omega),
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)⟩) op h1
  · exact modReduceOps_wires hN hd (fun i hi => hscr i (by omega)) (fun j hj => by
      rw [show scr + 2 * L + 1 + j = scr + (2 * L + 1 + j) by omega]; exact hscr (2 * L + 1 + j) (by omega)) op h2
  · exact rippleAddOps_wires hN (fun i hi => ⟨ha i hi, hb i hi, hscr i (by omega),
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)⟩) op h3

def modSubComp (fuel : List ℕ) (aOff bOff scr M L : ℕ) : List Op :=
  initConstOps fuel scr M L ++ rippleAddOps fuel scr aOff (scr + L) (scr + 2 * L) L ++
  cnotCopyOps fuel bOff (scr + 3 * L + 1) L ++ flipRangeOps fuel (scr + 3 * L + 1) L ++
  [opX (scr + 5 * L + 1)] ++ rippleAddOps fuel (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L

def modSubOps (fuel : List ℕ) (aOff bOff dst scr M K L : ℕ) : List Op :=
  modSubComp fuel aOff bOff scr M L ++ modReduceOps fuel dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L ++
  (modSubComp fuel aOff bOff scr M L).reverse

lemma modSubComp_valid {W N aOff bOff scr M L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hscr : scr + 6 * L + 2 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ aOff) (hbs : bOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ bOff) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op := by
  intro op hop; simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN (by omega) ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact cnotCopyOps_valid hN hb (by omega) (by omega) op h3
  · exact flipRangeOps_valid hN (by omega) op h4
  · dsimp only [ValidOp, opX]; exact Or.inl ⟨rfl, by omega⟩
  · exact rippleAddOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h6

lemma modSubOps_valid {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff) (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, ValidOp W op := by
  intro op hop; simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h3

lemma modSubComp_wires {P : ℕ → Prop} {N aOff bOff scr M L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i)) (hscr : ∀ j < 6 * L + 2, P (scr + j)) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, opAllWires P op := by
  intro op hop; simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1
  · exact rippleAddOps_wires hN (fun i hi => ⟨hscr i (by omega), ha i hi,
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
      by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h2
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hb i hi, by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)⟩) op h3
  · exact flipRangeOps_wires hN (fun i hi => by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)) op h4
  · exact Or.inl ⟨rfl, hscr (5 * L + 1) (by omega)⟩
  · exact rippleAddOps_wires hN (fun i hi => ⟨
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega),
      by rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega),
      by rw [show scr + 5 * L + 1 + i = scr + (5 * L + 1 + i) by omega]; exact hscr (5 * L + 1 + i) (by omega),
      by rw [show scr + 5 * L + 1 + i + 1 = scr + (5 * L + 1 + i + 1) by omega]; exact hscr (5 * L + 1 + i + 1) (by omega)⟩) op h6

lemma modSubOps_wires {P : ℕ → Prop} {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 9 * L + 3, P (scr + j)) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, opAllWires P op := by
  intro op hop; simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h1
  · exact modReduceOps_wires hN hd (fun i hi => by rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega))
      (fun j hj => by rw [show scr + 6 * L + 2 + j = scr + (6 * L + 2 + j) by omega]; exact hscr (6 * L + 2 + j) (by omega)) op h2
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h3

lemma modSubOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff) (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff) (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool) (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i) (hscr_zero : ∀ j < 9 * L + 3, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k = xor (s k) (((M + x - y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  have hcompV : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op :=
    modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, opAllWires (fun k => ¬ outP k) op :=
    modSubComp_wires hN (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega) (fun j hj => by dsimp [outP]; omega)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (initConstOps (List.range N) scr M L) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (M.testBit (k - scr)) else s k := by
    rw [← hs1_def]; exact initConstOps_eval hN s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (rippleAddOps (List.range N) scr aOff (scr + L) (scr + 2 * L) L) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (M + x + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ M % 2 ^ (k - (scr + 2 * L)) + x % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    rw [← hs2_def]; apply rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) M x false s1
    · intro i hi; rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
    · intro i hi; rw [hs1, if_neg (by omega)]; exact ha_val i hi
    · intro i hi; rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
    · refine ⟨by rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega),
        fun i hi => by rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)⟩
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) bOff (scr + 3 * L + 1) L) s2 = s3 := ⟨_, rfl⟩
  have hs3 : ∀ k, s3 k = if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then xor (s2 k) (s2 (bOff + (k - (scr + 3 * L + 1)))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hN (by omega) s2
  obtain ⟨s4, hs4_def⟩ : ∃ s4, evalOps (flipRangeOps (List.range N) (scr + 3 * L + 1) L) s3 = s4 := ⟨_, rfl⟩
  have hs4 : ∀ k, s4 k = if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then !s3 k else s3 k := by
    rw [← hs4_def]; exact flipRangeOps_eval hN s3
  obtain ⟨s5, hs5_def⟩ : ∃ s5, evalOp (opX (scr + 5 * L + 1)) s4 = s5 := ⟨_, rfl⟩
  have hs5 : ∀ k, s5 k = if k = scr + 5 * L + 1 then !s4 (scr + 5 * L + 1) else s4 k := by
    intro k; simp [← hs5_def, evalOp, Function.update_apply]
  obtain ⟨s6, hs6_def⟩ : ∃ s6, evalOps (modSubComp (List.range N) aOff bOff scr M L) s = s6 := ⟨_, rfl⟩
  have hs_comp_eq : s6 = evalOps (rippleAddOps (List.range N) (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L) s5 := by
    rw [← hs6_def, modSubComp]; simp only [evalOps_append, evalOps_cons, evalOps_nil, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
  have hs5_unchanged : ∀ k, ¬ (scr ≤ k ∧ k < scr + 6 * L + 2) → s5 k = s k := fun k hk => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
  have hs5_Mx : ∀ i < L, s5 (scr + L + i) = (M + x).testBit i := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_pos (by omega),
      show scr + L + i - (scr + L) = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs5_notY : ∀ i < L, s5 (scr + 3 * L + 1 + i) = (2 ^ L - 1 - y).testBit i := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_pos (by omega), hs3, if_pos (by omega)]
    have hs2_zero : s2 (scr + 3 * L + 1 + i) = false := by
      rw [hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (3 * L + 1 + i) (by omega)
    have hs2_b : s2 (bOff + (scr + 3 * L + 1 + i - (scr + 3 * L + 1))) = y.testBit i := by
      rw [show scr + 3 * L + 1 + i - (scr + 3 * L + 1) = i by omega, hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      exact hb_val i hi
    rw [hs2_zero, hs2_b, Bool.false_xor]; exact (testBit_two_pow_sub_one_sub L y i (by omega) hi).symm
  have hs5_diff0 : ∀ i < L, s5 (scr + 4 * L + 1 + i) = false := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (4 * L + 1 + i) (by omega)
  have hs5_c0 : s5 (scr + 5 * L + 1) = true ∧ ∀ i < L, s5 (scr + 5 * L + 1 + i + 1) = false := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hs5, if_pos rfl, hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      rw [show scr + 5 * L + 1 = scr + (5 * L + 1) by omega, hscr_zero (5 * L + 1) (by omega)]; rfl
    · rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (5 * L + 1 + i + 1) (by omega)
  clear hs1_def hs2_def hs3_def hs4_def hs5_def
  have hs6_eval : ∀ k, s6 k =
      if scr + 4 * L + 1 ≤ k ∧ k < scr + 4 * L + 1 + L then
        (M + x + (2 ^ L - 1 - y) + (true : Bool).toNat).testBit (k - (scr + 4 * L + 1))
      else if scr + 5 * L + 2 ≤ k ∧ k < scr + 5 * L + 2 + L then
        decide (2 ^ (k - (scr + 5 * L + 1)) ≤ (M + x) % 2 ^ (k - (scr + 5 * L + 1)) +
          (2 ^ L - 1 - y) % 2 ^ (k - (scr + 5 * L + 1)) + (true : Bool).toNat)
      else s5 k := by
    rw [hs_comp_eq]
    have hrip := rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (M + x) (2 ^ L - 1 - y) true s5 hs5_Mx hs5_notY hs5_diff0 hs5_c0
    intro k
    have hk := hrip k
    rw [show scr + 5 * L + 1 + 1 = scr + 5 * L + 2 by omega,
      show scr + 5 * L + 1 + L + 1 = scr + 5 * L + 2 + L by omega] at hk
    by_cases ha : scr + 4 * L + 1 ≤ k ∧ k < scr + 4 * L + 1 + L
    · rw [if_pos ha] at hk ⊢; exact hk
    · rw [if_neg ha] at hk ⊢
      by_cases hb : scr + 5 * L + 2 ≤ k ∧ k < scr + 5 * L + 2 + L
      · rw [if_pos hb] at hk ⊢; exact hk
      · rw [if_neg hb] at hk ⊢; exact hk
  have hs6_sum : ∀ i < L, s6 (scr + 4 * L + 1 + i) = (M + x - y).testBit i := fun i hi => by
    rw [hs6_eval, if_pos (by omega), show scr + 4 * L + 1 + i - (scr + 4 * L + 1) = i by omega,
      Bool.toNat_true, show M + x + (2 ^ L - 1 - y) + 1 = 2 ^ L + (M + x - y) by omega]
    exact testBit_two_pow_add (M + x - y) L i hi
  have hs6_scr2 : ∀ j < 3 * L + 1, s6 (scr + 6 * L + 2 + j) = false := fun j hj => by
    rw [hs6_eval, if_neg (by omega), if_neg (by omega), hs5_unchanged _ (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (6 * L + 2 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (M + x - y) (by omega) s6 hs6_sum hs6_scr2
  have hb := evalOps_bennett_at outP (modSubComp (List.range N) aOff bOff scr M L)
    (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L) s hcompV hcompW
    (fun k hk => by rw [hs6_def]; exact hred.1 k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modSubOps]; exact hb.1 k hk
  · dsimp only [modSubOps]; rw [hb.2 k hk, hs6_def, hred.2 k hk]
    have hs6_k : s6 k = s k := by rw [hs6_eval, if_neg (by omega), if_neg (by omega)]; exact hs5_unchanged k (by omega)
    rw [hs6_k]

/-! ### `allZeroFlagOps`, `muxCopyOps`, `polyEvalFq`, and polynomial-basis arithmetic -/

def allZeroLoop (accStart idx : ℕ) : List ℕ → List Op
  | [] => []
  | w :: ws => opCcx (accStart + idx) w (accStart + idx + 1) :: allZeroLoop accStart (idx + 1) ws

def allZeroInner (ws : List ℕ) (accStart : ℕ) : List Op :=
  match ws with
  | [] => []
  | w :: rest => ws.map opX ++ [opCnot w accStart] ++ allZeroLoop accStart 0 rest

def allZeroFlagOps (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  match ws with
  | [] => [opX flag]
  | w :: rest =>
    let comp := allZeroInner (w :: rest) accStart
    comp ++ [opCnot (accStart + rest.length) flag] ++ comp.reverse

lemma map_opX_valid {W : ℕ} (ws : List ℕ) (hw : ∀ w ∈ ws, w < W) :
    ∀ op ∈ ws.map opX, ValidOp W op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_wires {P : ℕ → Prop} (ws : List ℕ) (hw : ∀ w ∈ ws, P w) :
    ∀ op ∈ ws.map opX, opAllWires P op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_eval (ws : List ℕ) (hnodup : ws.Nodup) (s : ℕ → Bool) :
    ∀ k, evalOps (ws.map opX) s k = if k ∈ ws then !(s k) else s k := by
  induction ws generalizing s with
  | nil => intro k; simp
  | cons w ws ih =>
    intro k
    have hnd := List.nodup_cons.mp hnodup
    rw [List.map_cons, evalOps_cons, ih hnd.2]
    simp only [evalOp, opX, ↓reduceIte, Function.update_apply, List.mem_cons]
    by_cases hkw : k = w
    · subst hkw; simp [hnd.1]
    · simp [hkw]

lemma allZeroLoop_valid {W accStart : ℕ} :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, w < W) → accStart + idx + ws.length < W →
      (∀ w ∈ ws, w < accStart + idx ∨ accStart + idx + ws.length + 1 ≤ w) →
      ∀ op ∈ allZeroLoop accStart idx ws, ValidOp W op
  | [], _, _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, hdisj, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    simp only [List.length_cons] at hacc hdisj
    have hw_lt : w < W := hw w List.mem_cons_self
    have hwd : w < accStart + idx ∨ accStart + idx + (ws.length + 1) + 1 ≤ w := hdisj w List.mem_cons_self
    rcases hop with rfl | hop'
    · dsimp only [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, hw_lt, by omega, by omega, by omega, by omega⟩)
    · refine allZeroLoop_valid ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) (by omega) ?_ op hop'
      intro u hu
      have hud := hdisj u (List.mem_cons_of_mem w hu)
      omega

lemma allZeroLoop_wires {P : ℕ → Prop} (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, P w) → (∀ j ≤ ws.length, P (accStart + idx + j)) →
      ∀ op ∈ allZeroLoop accStart idx ws, opAllWires P op
  | [], _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    rcases hop with rfl | hop'
    · exact Or.inr (Or.inr ⟨rfl, hacc 0 (Nat.zero_le _), hw w List.mem_cons_self,
        by rw [Nat.add_assoc]; exact hacc 1 (by simp)⟩)
    · refine allZeroLoop_wires accStart ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) ?_ op hop'
      intro j hj
      have := hacc (j + 1) (by simp at hj ⊢; omega)
      rwa [show accStart + idx + (j + 1) = accStart + (idx + 1) + j by omega] at this

lemma allZeroLoop_eval (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ) (s : ℕ → Bool),
      (∀ w ∈ ws, w < accStart + idx + 1 ∨ accStart + idx + ws.length + 1 ≤ w) →
      (∀ j < ws.length, s (accStart + idx + j + 1) = false) →
      (∀ k, ¬ (accStart + idx + 1 ≤ k ∧ k < accStart + idx + ws.length + 1) →
        evalOps (allZeroLoop accStart idx ws) s k = s k) ∧
      evalOps (allZeroLoop accStart idx ws) s (accStart + idx + ws.length) =
        (s (accStart + idx) && ws.all s)
  | [], idx, s, _, _ => ⟨fun k _ => rfl, by simp [allZeroLoop]⟩
  | w :: ws, idx, s, hdisj, hzero => by
    have hst1 : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s (accStart + idx + 1) =
        (s (accStart + idx) && s w) := by
      have hne1 : accStart + idx + 1 ≠ accStart + idx := by omega
      have hwd := hdisj w List.mem_cons_self
      have hne2 : accStart + idx + 1 ≠ w := by simp at hwd; omega
      simp [evalOp, Function.update_apply, hzero 0 (by simp)]
    have ih := allZeroLoop_eval accStart ws (idx + 1) (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s)
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + (idx + 1) + j + 1 ≠ accStart + idx + 1 := by omega
        simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          Function.update_of_ne hne]
        have hz := hzero (j + 1) (by simp at hj ⊢; omega)
        rwa [show accStart + idx + (j + 1) + 1 = accStart + (idx + 1) + j + 1 by omega] at hz)
    constructor
    · intro k hk
      rw [allZeroLoop, evalOps_cons, ih.1 k (by simp at hk ⊢; omega)]
      have hne : k ≠ accStart + idx + 1 := by simp at hk; omega
      simp [evalOp, opCcx, Function.update_of_ne hne]
    · have heq : accStart + idx + (w :: ws).length = accStart + (idx + 1) + ws.length := by simp; omega
      rw [allZeroLoop, evalOps_cons, heq, ih.2]
      rw [show accStart + (idx + 1) = accStart + idx + 1 by omega, hst1]
      have hnw : ∀ u ∈ w :: ws, u ≠ accStart + idx + 1 := fun u hu => by
        have := hdisj u hu; simp at this; omega
      have hws : ws.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = ws.all s := by
        have hind : ∀ l : List ℕ, (∀ u ∈ l, u ≠ accStart + idx + 1) →
            l.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = l.all s := fun l hl => by
          induction l with
          | nil => rfl
          | cons u us ihu =>
            simp only [List.all_cons]
            have hueq : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s u = s u := by
              simp [evalOp, opCcx, Function.update_of_ne (hl u List.mem_cons_self)]
            rw [hueq, ihu (fun v hv => hl v (List.mem_cons_of_mem u hv))]
        exact hind ws (fun u hu => hnw u (List.mem_cons_of_mem w hu))
      rw [List.all_cons, hws, Bool.and_assoc]

lemma allZeroFlagOps_valid {W : ℕ} (ws : List ℕ) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag) :
    ∀ op ∈ allZeroFlagOps ws accStart flag, ValidOp W op := by
  cases ws with
  | nil => intro op hop; simp only [allZeroFlagOps, List.mem_singleton] at hop; subst hop; exact Or.inl ⟨rfl, hflag⟩
  | cons w rest =>
    intro op hop
    simp only [allZeroFlagOps, allZeroInner, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
    have hacc_lt : accStart + rest.length < W := by simp at hacc; omega
    rcases hop with (((h1 | rfl) | h3) | rfl) | ((h4 | rfl) | h6)
    · exact map_opX_valid (w :: rest) hw op h1
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h3
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hacc_lt, hflag, by simp at hfa; omega⟩)
    · exact map_opX_valid (w :: rest) hw op h4
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h6

lemma allZeroFlagOps_wires {P : ℕ → Prop} (ws : List ℕ) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, P w) (hacc : ∀ j < ws.length, P (accStart + j)) (hflag : P flag) :
    ∀ op ∈ allZeroFlagOps ws accStart flag, opAllWires P op := by
  cases ws with
  | nil => intro op hop; simp only [allZeroFlagOps, List.mem_singleton] at hop; subst hop; exact Or.inl ⟨rfl, hflag⟩
  | cons w rest =>
    intro op hop
    simp only [allZeroFlagOps, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
    have hcomp : ∀ o ∈ allZeroInner (w :: rest) accStart, opAllWires P o := by
      intro o ho; simp only [allZeroInner, List.mem_append, List.mem_singleton] at ho
      rcases ho with (ho1 | rfl) | ho3
      · exact map_opX_wires (w :: rest) hw o ho1
      · exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, hacc 0 (by simp)⟩)
      · exact allZeroLoop_wires accStart rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
          (fun j hj => by simpa using hacc j (by simp at hj ⊢; omega)) o ho3
    rcases hop with (h1 | rfl) | h2
    · exact hcomp op h1
    · exact Or.inr (Or.inl ⟨rfl, hacc rest.length (by simp), hflag⟩)
    · exact hcomp op h2

lemma allZeroFlagOps_eval {W : ℕ} (ws : List ℕ) (hnodup : ws.Nodup) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag)
    (s : ℕ → Bool) (hzero : ∀ j < ws.length, s (accStart + j) = false) :
    (∀ k, k ≠ flag → evalOps (allZeroFlagOps ws accStart flag) s k = s k) ∧
    evalOps (allZeroFlagOps ws accStart flag) s flag = xor (s flag) (ws.all fun w => !(s w)) := by
  cases ws with
  | nil =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp [allZeroFlagOps, evalOp, hk]
    · simp [allZeroFlagOps, evalOp]
  | cons w rest =>
    let comp := allZeroInner (w :: rest) accStart
    have hcompV : ∀ op ∈ comp, ValidOp W op := by
      intro op hop
      have := allZeroFlagOps_valid (w :: rest) accStart flag hw hacc hflag hdisj hfw hfa op
      exact this (by simp [allZeroFlagOps, comp, hop])
    have hcompW : ∀ op ∈ comp, opAllWires (fun k => k ≠ flag) op := by
      intro op hop
      simp only [comp, allZeroInner, List.mem_append, List.mem_singleton] at hop
      rcases hop with (h1 | rfl) | h3
      · exact map_opX_wires (w :: rest) (fun u hu => by intro heq; rw [heq] at hu; exact hfw hu) op h1
      · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
        · dsimp only [opCnot]; intro heq; rw [heq] at hfw; exact hfw List.mem_cons_self
        · dsimp only [opCnot]; intro heq; rw [← heq] at hfa; simp at hfa
      · exact allZeroLoop_wires accStart rest 0 (fun u hu => by intro heq; rw [heq] at hu; exact hfw (List.mem_cons_of_mem w hu))
          (fun j hj => by intro heq; rw [← heq] at hfa; simp at hfa; omega) op h3
    obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps ((w :: rest).map opX) s = s1 := ⟨_, rfl⟩
    have hs1 : ∀ k, s1 k = if k ∈ w :: rest then !(s k) else s k := fun k => by
      rw [← hs1_def]; exact map_opX_eval (w :: rest) hnodup s k
    obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opCnot w accStart) s1 = s2 := ⟨_, rfl⟩
    have hwa : w ≠ accStart := by have := hdisj w List.mem_cons_self; simp at this; omega
    have hs2 : ∀ k, s2 k = if k = accStart then !(s w) else s1 k := fun k => by
      rw [← hs2_def]
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hk : k = accStart
      · rw [if_pos hk, if_pos hk]
        have hw0 : s1 accStart = false := by
          rw [hs1, if_neg (fun hm => by have := hdisj accStart hm; simp at this)]
          exact hzero 0 (by simp)
        have hsw : s1 w = !(s w) := by rw [hs1, if_pos List.mem_cons_self]
        rw [hw0, hsw, Bool.false_xor]
      · rw [if_neg hk, if_neg hk]
    have hloop := allZeroLoop_eval accStart rest 0 s2
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + 0 + j + 1 ≠ accStart := by omega
        rw [hs2, if_neg hne, hs1, if_neg (fun hm => by have := hdisj _ hm; simp at this; omega)]
        exact hzero (j + 1) (by simp at hj ⊢; omega))
    have hcomp_eval : evalOps comp s (accStart + rest.length) = (w :: rest).all (fun u => !(s u)) := by
      dsimp only [comp, allZeroInner]
      rw [evalOps_append, evalOps_append, hs1_def, evalOps_cons, evalOps_nil, hs2_def,
        show accStart + rest.length = accStart + 0 + rest.length by omega, hloop.2,
        show accStart + 0 = accStart by omega, hs2, if_pos rfl]
      have hrest_eq : rest.all s2 = rest.all (fun u => !(s u)) := by
        have hpt : ∀ u ∈ rest, s2 u = !(s u) := fun u hu => by
          have hu_a : u ≠ accStart := by have := hdisj u (List.mem_cons_of_mem w hu); simp at this; omega
          rw [hs2, if_neg hu_a, hs1, if_pos (List.mem_cons_of_mem w hu)]
        cases h1 : rest.all s2 <;> cases h2 : rest.all (fun u => !(s u))
        · rfl
        · rw [List.all_eq_true] at h2
          have : rest.all s2 = true := List.all_eq_true.mpr fun u hu => (hpt u hu).trans (h2 u hu)
          rw [this] at h1; cases h1
        · rw [List.all_eq_true] at h1
          have : rest.all (fun u => !(s u)) = true := List.all_eq_true.mpr fun u hu => (hpt u hu).symm.trans (h1 u hu)
          rw [this] at h2; cases h2
        · rfl
      rw [hrest_eq]; simp
    have hcomp_flag : evalOps comp s flag = s flag := evalOps_preserves_not (fun k => k ≠ flag) comp hcompW s flag (by simp)
    have hne_fl : accStart + rest.length ≠ flag := by simp at hfa; omega
    have hcopy_out : ∀ k, k ≠ flag → evalOps [opCnot (accStart + rest.length) flag] (evalOps comp s) k = evalOps comp s k := fun k hk => by
      simp [evalOp, Function.update_of_ne hk]
    have hb := evalOps_bennett_at (fun k => k = flag) comp [opCnot (accStart + rest.length) flag] s hcompV
      (fun op hop => by simpa using hcompW op hop) hcopy_out
    refine ⟨fun k hk => hb.1 k hk, ?_⟩
    rw [allZeroFlagOps, hb.2 flag rfl, evalOps_cons, evalOps_nil]
    simp [evalOp, Function.update_apply, hcomp_flag, hcomp_eval]

lemma allZeroFlagOps_length (ws : List ℕ) (accStart flag : ℕ) :
    (allZeroFlagOps ws accStart flag).length ≤ 4 * ws.length + 1 := by
  cases ws with
  | nil => simp [allZeroFlagOps]
  | cons w rest =>
    have hloop : ∀ idx (l : List ℕ), (allZeroLoop accStart idx l).length = l.length := fun idx l => by
      induction l generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [allZeroLoop, ih]
    simp [allZeroFlagOps, allZeroInner, hloop]
    omega

def muxCopyOps (fuel : List ℕ) (ctrl aOff bOff dst len : ℕ) : List Op :=
  ctrlCopyOps fuel ctrl aOff dst len ++ [opX ctrl] ++ ctrlCopyOps fuel ctrl bOff dst len ++ [opX ctrl]

lemma muxCopyOps_valid {W N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hc : ctrl < W) (ha : aOff + len ≤ W) (hb : bOff + len ≤ W) (hd : dst + len ≤ W)
    (hca : ctrl < aOff ∨ aOff + len ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + len ≤ ctrl)
    (hcd : ctrl < dst ∨ dst + len ≤ ctrl) (had : aOff + len ≤ dst ∨ dst + len ≤ aOff)
    (hbd : bOff + len ≤ dst ∨ dst + len ≤ bOff) :
    ∀ op ∈ muxCopyOps (List.range N) ctrl aOff bOff dst len, ValidOp W op := by
  intro op hop; simp only [muxCopyOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | rfl) | h3) | rfl
  · exact ctrlCopyOps_valid hN hc ha hd hca hcd had op h1
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_valid hN hc hb hd hcb hcd hbd op h3
  · exact Or.inl ⟨rfl, hc⟩

lemma muxCopyOps_wires {P : ℕ → Prop} {N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (ha : ∀ i < len, P (aOff + i)) (hb : ∀ i < len, P (bOff + i))
    (hd : ∀ i < len, P (dst + i)) :
    ∀ op ∈ muxCopyOps (List.range N) ctrl aOff bOff dst len, opAllWires P op := by
  intro op hop; simp only [muxCopyOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | rfl) | h3) | rfl
  · exact ctrlCopyOps_wires hN hc (fun i hi => ⟨ha i hi, hd i hi⟩) op h1
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_wires hN hc (fun i hi => ⟨hb i hi, hd i hi⟩) op h3
  · exact Or.inl ⟨rfl, hc⟩

lemma muxCopyOps_eval {N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hca : ctrl < aOff ∨ aOff + len ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + len ≤ ctrl)
    (hcd : ctrl < dst ∨ dst + len ≤ ctrl) (had : aOff + len ≤ dst ∨ dst + len ≤ aOff)
    (hbd : bOff + len ≤ dst ∨ dst + len ≤ bOff) (s : ℕ → Bool) :
    ∀ k, evalOps (muxCopyOps (List.range N) ctrl aOff bOff dst len) s k =
      if dst ≤ k ∧ k < dst + len then
        xor (s k) (if s ctrl then s (aOff + (k - dst)) else s (bOff + (k - dst)))
      else s k := by
  intro k
  simp only [muxCopyOps, evalOps_append, evalOps_cons, evalOps_nil]
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (ctrlCopyOps (List.range N) ctrl aOff dst len) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ j, s1 j = if dst ≤ j ∧ j < dst + len then xor (s j) (s ctrl && s (aOff + (j - dst))) else s j := by
    rw [← hs1_def]; exact ctrlCopyOps_eval hN hca hcd had s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opX ctrl) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ j, s2 j = if j = ctrl then !(s ctrl) else s1 j := fun j => by
    rw [← hs2_def]; simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
    by_cases hj : j = ctrl
    · rw [hj, if_pos rfl, hs1, if_neg (by omega), if_pos rfl]
    · rw [if_neg hj, if_neg hj]
  rw [hs1_def, hs2_def]
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
  simp_rw [ctrlCopyOps_eval hN hcb hcd hbd s2]
  by_cases hkc : k = ctrl
  · have hnotd : ¬ (dst ≤ ctrl ∧ ctrl < dst + len) := by omega
    simp only [hkc, hnotd, ↓reduceIte, hs2]
    cases s ctrl <;> rfl
  · by_cases hkd : dst ≤ k ∧ k < dst + len
    · have ha_ne : aOff + (k - dst) ≠ ctrl := by omega
      have hb_ne : bOff + (k - dst) ≠ ctrl := by omega
      have hb_not_dst : ¬ (dst ≤ bOff + (k - dst) ∧ bOff + (k - dst) < dst + len) := by omega
      simp only [hkc, hkd, ↓reduceIte, hs2, hs1, hb_ne, hb_not_dst]
      cases s ctrl <;> simp
    · simp only [hkc, hkd, ↓reduceIte, hs2, hs1]

lemma muxCopyOps_length (N ctrl aOff bOff dst len : ℕ) :
    (muxCopyOps (List.range N) ctrl aOff bOff dst len).length ≤ 2 * len + 2 := by
  simp [muxCopyOps, ctrlCopyOps, rangeFuel, List.length_map]
  have : ((List.range N).filter fun i => decide (i < len)).length ≤ len := by
    by_cases h : len ≤ N
    · rw [filter_range_lt_eq h, List.length_range]
    · have : (List.range N).filter (fun i => decide (i < len)) = List.range N :=
        List.filter_eq_self.mpr fun i hi => by rw [List.mem_range] at hi; exact decide_eq_true (by omega)
      rw [this, List.length_range]; omega
  omega

def polyEvalFq (D : FieldData) (v : ℕ → ℕ) : D.Fq :=
  ∑ j ∈ Finset.range D.r, ((v j : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ j

lemma polyEvalFq_congr (D : FieldData) {u v : ℕ → ℕ} (h : ∀ j < D.r, u j = v j) :
    polyEvalFq D u = polyEvalFq D v := by
  unfold polyEvalFq
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

lemma natCast_mod_p_eq (D : FieldData) (n : ℕ) :
    ((n % D.p : ℕ) : D.Fq) = ((n : ℕ) : D.Fq) := by
  have h0 : ((D.p : ℕ) : D.Fq) = 0 := by
    have : ((D.p : ℕ) : ZMod D.p) = 0 := ZMod.natCast_self D.p
    calc ((D.p : ℕ) : D.Fq) = AdjoinRoot.of D.f ((D.p : ℕ) : ZMod D.p) := (map_natCast (AdjoinRoot.of D.f) D.p).symm
      _ = AdjoinRoot.of D.f 0 := by rw [this]
      _ = 0 := map_zero _
  conv_rhs => rw [← Nat.div_add_mod n D.p]
  simp [Nat.cast_add, Nat.cast_mul, h0]

lemma polyEvalFq_digits (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => D.digit x j) = x := by
  let P := AdjoinRoot.modByMonicHom D.f_monic x
  have hmk : AdjoinRoot.mk D.f P = x := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hdiv := congrArg (AdjoinRoot.mk D.f) (Polynomial.modByMonic_add_div q D.f)
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hdiv
      simpa [P, AdjoinRoot.modByMonicHom_mk D.f_monic q] using hdiv
  have hP_deg : P = ∑ j ∈ Finset.range D.r, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hdeg_lt : P.degree < D.f.degree := by
        induction x using AdjoinRoot.induction_on with
        | ih q =>
          dsimp only [P]
          rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
          exact Polynomial.degree_modByMonic_lt q D.f_monic
      have hlt : P.natDegree < D.r := by
        rw [← D.f_deg]
        exact Polynomial.natDegree_lt_natDegree h0 hdeg_lt
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P D.r hlt
  have hev := congrArg (AdjoinRoot.mk D.f) hP_deg
  rw [hmk, map_sum] at hev
  have hdigit : ∀ j, ((D.digit x j : ℕ) : D.Fq) = AdjoinRoot.of D.f (P.coeff j) := fun j => by
    dsimp only [FieldData.digit, P]
    rw [← map_natCast (AdjoinRoot.of D.f), ZMod.natCast_zmod_val]
  unfold polyEvalFq
  conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hdigit]

lemma digit_polyEvalFq (D : FieldData) (u : ℕ → ℕ) (hu : ∀ j < D.r, u j < D.p)
    (j : ℕ) (hj : j < D.r) :
    D.digit (polyEvalFq D u) j = u j := by
  let P : Polynomial (ZMod D.p) := ∑ i ∈ Finset.range D.r, Polynomial.C (u i : ZMod D.p) * Polynomial.X ^ i
  have hmk : AdjoinRoot.mk D.f P = polyEvalFq D u := by
    simp only [P, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, polyEvalFq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_natCast]
  have hdeg : P.degree < D.f.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero D.f_monic), D.f_deg,
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
  have hmod : AdjoinRoot.modByMonicHom D.f_monic (AdjoinRoot.mk D.f P) = P := by
    change (P %ₘ D.f) = P
    exact Polynomial.modByMonic_eq_self_iff D.f_monic |>.mpr hdeg
  unfold FieldData.digit
  rw [← hmk, hmod]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hu j hj)]
  · intro i _ hne; simp [hne.symm]
  · intro hm; exact absurd (Finset.mem_range.mpr hj) hm

lemma polyEvalFq_add (D : FieldData) (u v : ℕ → ℕ) :
    polyEvalFq D u + polyEvalFq D v = polyEvalFq D (fun j => (u j + v j) % D.p) := by
  unfold polyEvalFq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mod_p_eq, Nat.cast_add, add_mul]

lemma polyEvalFq_sub (D : FieldData) (u v : ℕ → ℕ) (hu : ∀ j < D.r, u j < D.p) (hv : ∀ j < D.r, v j < D.p) :
    polyEvalFq D u - polyEvalFq D v = polyEvalFq D (fun j => (D.p + u j - v j) % D.p) := by
  unfold polyEvalFq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr := Finset.mem_range.mp hj
  rw [natCast_mod_p_eq, ← sub_mul]
  congr 1
  have hle : v j ≤ D.p + u j := by have := hv j hjr; omega
  have h0 : ((D.p : ℕ) : D.Fq) = 0 := by
    have := natCast_mod_p_eq D D.p; rw [Nat.mod_self, Nat.cast_zero] at this; exact this.symm
  zify [hle]
  rw [h0]; ring

lemma polyEvalFq_smul (D : FieldData) (c : ℕ) (u : ℕ → ℕ) :
    ((c : ℕ) : D.Fq) * polyEvalFq D u = polyEvalFq D (fun j => (c * u j) % D.p) := by
  unfold polyEvalFq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mod_p_eq, Nat.cast_mul, mul_assoc]

lemma polyEvalFq_one (D : FieldData) :
    polyEvalFq D (fun j => if j = 0 then 1 else 0) = 1 := by
  unfold polyEvalFq
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_range.mpr D.hr) hm

lemma polyEvalFq_zero (D : FieldData) : polyEvalFq D (fun _ => 0) = 0 := by
  simp [polyEvalFq]

lemma polyEvalFq_mulX (D : FieldData) (u : ℕ → ℕ) :
    polyEvalFq D u * AdjoinRoot.root D.f =
      polyEvalFq D (fun j => ((if j = 0 then 0 else u (j - 1)) +
        u (D.r - 1) * ((D.p - (D.f.coeff j).val) % D.p)) % D.p) := by
  let X : D.Fq := AdjoinRoot.root D.f
  have hroot : Polynomial.aeval X D.f = 0 := by
    rw [AdjoinRoot.aeval_eq D.f, AdjoinRoot.mk_self]
  have hf_sum : D.f = Polynomial.X ^ D.r + ∑ j ∈ Finset.range D.r, Polynomial.C (D.f.coeff j) * Polynomial.X ^ j := by
    have hsplit := Polynomial.as_sum_range' D.f (D.r + 1) (by rw [D.f_deg]; omega)
    rw [Finset.sum_range_succ] at hsplit
    simp only [← Polynomial.C_mul_X_pow_eq_monomial] at hsplit
    have hlead : Polynomial.C (D.f.coeff D.r) * Polynomial.X ^ D.r = Polynomial.X ^ D.r := by
      have hm : D.f.leadingCoeff = 1 := D.f_monic
      rw [Polynomial.leadingCoeff, D.f_deg] at hm
      simp [hm]
    rw [hlead, add_comm] at hsplit
    exact hsplit
  have hXr : X ^ D.r = ∑ j ∈ Finset.range D.r, (((D.p - (D.f.coeff j).val) % D.p : ℕ) : D.Fq) * X ^ j := by
    have h0 : Polynomial.aeval X (Polynomial.X ^ D.r + ∑ j ∈ Finset.range D.r, Polynomial.C (D.f.coeff j) * Polynomial.X ^ j) = 0 := by
      rw [← hf_sum]; exact hroot
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hneg : X ^ D.r = - ∑ j ∈ Finset.range D.r, algebraMap (ZMod D.p) D.Fq (D.f.coeff j) * X ^ j :=
      eq_neg_of_add_eq_zero_left h0
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_mul]; congr 1
    rw [natCast_mod_p_eq]
    have hval := ZMod.natCast_zmod_val (D.f.coeff j)
    have hle : (D.f.coeff j).val ≤ D.p := (ZMod.val_lt _).le
    have hp0 : ((D.p : ℕ) : D.Fq) = 0 := by
      have := natCast_mod_p_eq D D.p; rw [Nat.mod_self, Nat.cast_zero] at this; exact this.symm
    have hcast : ((D.p - (D.f.coeff j).val : ℕ) : D.Fq) = -(((D.f.coeff j).val : ℕ) : D.Fq) := by
      zify [hle]; rw [hp0]; ring
    rw [hcast, ← map_natCast (AdjoinRoot.of D.f), hval]
    rfl
  unfold polyEvalFq
  rw [Finset.sum_mul]
  have hr_pos : 0 < D.r := D.hr
  have hsplit_lhs : (∑ j ∈ Finset.range D.r, ((u j : ℕ) : D.Fq) * X ^ j * X) =
      (∑ j ∈ Finset.range (D.r - 1), ((u j : ℕ) : D.Fq) * X ^ (j + 1)) +
        ((u (D.r - 1) : ℕ) : D.Fq) * X ^ D.r := by
    conv_lhs => rw [show D.r = (D.r - 1) + 1 by omega, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc, ← pow_succ]
    · rw [mul_assoc, ← pow_succ, show D.r - 1 + 1 = D.r by omega]
  have hshift : (∑ j ∈ Finset.range (D.r - 1), ((u j : ℕ) : D.Fq) * X ^ (j + 1)) =
      ∑ j ∈ Finset.range D.r, (if j = 0 then (0 : D.Fq) else ((u (j - 1) : ℕ) : D.Fq)) * X ^ j := by
    have : D.r - 1 + 1 = D.r := by omega
    rw [show Finset.range D.r = Finset.range (D.r - 1 + 1) by rw [this], Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hsplit_lhs, hshift, hXr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [X]
  simp only [natCast_mod_p_eq, Nat.cast_add, Nat.cast_mul, mul_assoc, add_mul]
  cases j with
  | zero => simp
  | succ k => simp

/-! ### Section 3: `modMulP`, polynomial-basis `Fq` ops, and Bruhat encoder/decoder -/

def modMulScrW (L : ℕ) : ℕ := 3 * L * L + 8 * L + 2

def modMulStepOps (fuel : List ℕ) (aOff scr K L j : ℕ) : List Op :=
  let accBase := scr
  let dblBase := scr + (L + 1) * L
  let sumBase := scr + 2 * (L + 1) * L
  let tmp := scr + (3 * L + 2) * L
  let mScr := scr + (3 * L + 3) * L
  modAddOps fuel (accBase + j * L) (dblBase + j * L) (sumBase + j * L) mScr K L ++
  muxCopyOps fuel (aOff + j) (sumBase + j * L) (accBase + j * L) (accBase + (j + 1) * L) L ++
  cnotCopyOps fuel (dblBase + j * L) tmp L ++
  modAddOps fuel (dblBase + j * L) tmp (dblBase + (j + 1) * L) mScr K L ++
  cnotCopyOps fuel (dblBase + j * L) tmp L

def modMulPComp (fuel : List ℕ) (aOff bOff scr K L : ℕ) : List Op :=
  cnotCopyOps fuel bOff (scr + (L + 1) * L) L ++
  (rangeFuel fuel L).flatMap (modMulStepOps fuel aOff scr K L)

def modMulPOps (fuel : List ℕ) (aOff bOff dst scr K L : ℕ) : List Op :=
  modMulPComp fuel aOff bOff scr K L ++
  cnotCopyOps fuel (scr + L * L) dst L ++
  (modMulPComp fuel aOff bOff scr K L).reverse

lemma modMulStepOps_valid {W N aOff scr K L j : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hj : j < L)
    (ha : aOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff) :
    ∀ op ∈ modMulStepOps (List.range N) aOff scr K L j, ValidOp W op := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  rw [hscrW] at hscr has
  intro op hop
  simp only [modMulStepOps, List.mem_append] at hop
  rcases hop with (((h1 | h2) | h3) | h4) | h5
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h1
  · exact muxCopyOps_valid hN (by omega) (by omega) (by omega) (by omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (Or.inr (by omega)) (Or.inl (by omega)) op h2
  · exact cnotCopyOps_valid hN (by omega) (by omega) (Or.inl (by omega)) op h3
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4
  · exact cnotCopyOps_valid hN (by omega) (by omega) (Or.inl (by omega)) op h5

lemma modMulStepOps_wires {P : ℕ → Prop} {N aOff scr K L j : ℕ} (hN : L ≤ N) (hj : j < L)
    (ha : ∀ i < L, P (aOff + i)) (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulStepOps (List.range N) aOff scr K L j, opAllWires P op := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hmem : ∀ off len, off + len ≤ modMulScrW L → ∀ i < len, P (scr + off + i) := by
    intro off len hle i hi
    rw [show scr + off + i = scr + (off + i) by omega]
    exact hscr (off + i) (by omega)
  have hmem2 : ∀ a b len, a + b + len ≤ modMulScrW L → ∀ i < len, P (scr + a + b + i) := by
    intro a b len hle i hi
    rw [show scr + a + b + i = scr + (a + b + i) by omega]
    exact hscr (a + b + i) (by omega)
  have hscr_exp : (3 * L + 3) * L + (5 * L + 2) ≤ modMulScrW L := by omega
  intro op hop
  simp only [modMulStepOps, List.mem_append] at hop
  rcases hop with (((h1 | h2) | h3) | h4) | h5
  · exact modAddOps_wires hN (hmem (j * L) L (by omega))
      (hmem2 ((L + 1) * L) (j * L) L (by omega))
      (hmem2 (2 * (L + 1) * L) (j * L) L (by omega))
      (hmem ((3 * L + 3) * L) (5 * L + 2) hscr_exp) op h1
  · exact muxCopyOps_wires hN (ha j hj)
      (hmem2 (2 * (L + 1) * L) (j * L) L (by omega))
      (hmem (j * L) L (by omega))
      (hmem ((j + 1) * L) L (by omega)) op h2
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hmem2 ((L + 1) * L) (j * L) L (by omega) i hi,
      hmem ((3 * L + 2) * L) L (by omega) i hi⟩) op h3
  · exact modAddOps_wires hN (hmem2 ((L + 1) * L) (j * L) L (by omega))
      (hmem ((3 * L + 2) * L) L (by omega))
      (hmem2 ((L + 1) * L) ((j + 1) * L) L (by omega))
      (hmem ((3 * L + 3) * L) (5 * L + 2) hscr_exp) op h4
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hmem2 ((L + 1) * L) (j * L) L (by omega) i hi,
      hmem ((3 * L + 2) * L) L (by omega) i hi⟩) op h5

lemma modMulPComp_valid {W N aOff bOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff) :
    ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, ValidOp W op := by
  have hscr_dbl : scr + (L + 1) * L + L ≤ scr + modMulScrW L := by
    have h1 : (L + 1) * L = L * L + L := by ring
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop
  simp only [modMulPComp, rangeFuel_eq_range hN, List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with h1 | ⟨j, hj, h2⟩
  · exact cnotCopyOps_valid hN hb (by omega) (by rcases hbs with h | h <;> [left; right] <;> omega) op h1
  · exact modMulStepOps_valid hN hL hj ha hscr has op h2

lemma modMulPComp_wires {P : ℕ → Prop} {N aOff bOff scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, opAllWires P op := by
  have hscr_dbl : (L + 1) * L + L ≤ modMulScrW L := by
    have h1 : (L + 1) * L = L * L + L := by ring
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop
  simp only [modMulPComp, rangeFuel_eq_range hN, List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with h1 | ⟨j, hj, h2⟩
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hb i hi, by
      rw [show scr + (L + 1) * L + i = scr + ((L + 1) * L + i) by omega]
      exact hscr _ (by omega)⟩) op h1
  · exact modMulStepOps_wires hN hj ha hscr op h2

lemma modMulPOps_valid {W N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + modMulScrW L ≤ dst) :
    ∀ op ∈ modMulPOps (List.range N) aOff bOff dst scr K L, ValidOp W op := by
  have hscr_acc : scr + L * L + L ≤ scr + modMulScrW L := by
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop; simp only [modMulPOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modMulPComp_valid hN hL ha hb hscr has hbs op h1
  · exact cnotCopyOps_valid hN (by omega) hd (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact modMulPComp_valid hN hL ha hb hscr has hbs op h3

lemma modMulPOps_wires {P : ℕ → Prop} {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i)) (hd : ∀ i < L, P (dst + i))
    (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulPOps (List.range N) aOff bOff dst scr K L, opAllWires P op := by
  have hscr_acc : L * L + L ≤ modMulScrW L := by
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop; simp only [modMulPOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modMulPComp_wires hN ha hb hscr op h1
  · exact cnotCopyOps_wires hN (fun i hi => ⟨by
      rw [show scr + L * L + i = scr + (L * L + i) by omega]; exact hscr _ (by omega), hd i hi⟩) op h2
  · exact modMulPComp_wires hN ha hb hscr op h3

lemma sum_testBit_mul (a b L : ℕ) (ha : a < 2 ^ L) :
    (∑ i ∈ Finset.range L, if a.testBit i then 2 ^ i * b else 0) = a * b := by
  induction L generalizing a with
  | zero => simp at ha; subst ha; simp
  | succ L ih =>
    have ha2 : a / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at ha; omega)
    rw [Finset.sum_range_succ']
    have ih' := ih (a / 2) ha2
    have hshift : (∑ x ∈ Finset.range L, if a.testBit (x + 1) then 2 ^ (x + 1) * b else 0) =
        2 * (∑ x ∈ Finset.range L, if (a / 2).testBit x then 2 ^ x * b else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.testBit_succ, Nat.pow_succ']
      split_ifs <;> ring
    rw [hshift, ih', Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · rw [h0]; simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      conv_rhs => rw [show a = 2 * (a / 2) by omega]
      ring
    · rw [h1]; simp only [decide_true, ↓reduceIte, pow_zero, one_mul]
      conv_rhs => rw [show a = 2 * (a / 2) + 1 by omega]
      ring

lemma modMulStepOps_eval {W N aOff scr M K L j : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hj : j < L)
    (ha : aOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (x y acc dbl : ℕ) (hacc : acc < M) (hdbl : dbl < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hacc_val : ∀ i < L, s (scr + j * L + i) = acc.testBit i)
    (hdbl_val : ∀ i < L, s (scr + (L + 1) * L + j * L + i) = dbl.testBit i)
    (hacc1_zero : ∀ i < L, s (scr + (j + 1) * L + i) = false)
    (hdbl1_zero : ∀ i < L, s (scr + (L + 1) * L + (j + 1) * L + i) = false)
    (hsum_zero : ∀ i < L, s (scr + 2 * (L + 1) * L + j * L + i) = false)
    (htmp_zero : ∀ i < L, s (scr + (3 * L + 2) * L + i) = false)
    (hmScr_zero : ∀ t < 5 * L + 2, s (scr + (3 * L + 3) * L + t) = false) :
    let st := evalOps (modMulStepOps (List.range N) aOff scr K L j) s
    (∀ k, k < scr ∨ scr + modMulScrW L ≤ k → st k = s k) ∧
    (∀ i < L, st (scr + (j + 1) * L + i) = ((acc + (if x.testBit j then dbl else 0)) % M).testBit i) ∧
    (∀ i < L, st (scr + (L + 1) * L + (j + 1) * L + i) = ((2 * dbl) % M).testBit i) ∧
    (∀ i < L, st (scr + (3 * L + 2) * L + i) = false) ∧
    (∀ t < 5 * L + 2, st (scr + (3 * L + 3) * L + t) = false) ∧
    (∀ m ≤ j, ∀ i < L, st (scr + m * L + i) = s (scr + m * L + i)) ∧
    (∀ m ≤ j, ∀ i < L, st (scr + (L + 1) * L + m * L + i) = s (scr + (L + 1) * L + m * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + (L + 1) * L + (m + 1) * L + i) = s (scr + (L + 1) * L + (m + 1) * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + (m + 1) * L + i) = s (scr + (m + 1) * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + 2 * (L + 1) * L + m * L + i) = s (scr + 2 * (L + 1) * L + m * L + i)) := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hscr_exp : scr + (3 * L + 3) * L + (5 * L + 2) ≤ scr + modMulScrW L := by omega
  let accBase := scr
  let dblBase := scr + (L + 1) * L
  let sumBase := scr + 2 * (L + 1) * L
  let tmp := scr + (3 * L + 2) * L
  let mScr := scr + (3 * L + 3) * L
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (modAddOps (List.range N) (accBase + j * L) (dblBase + j * L) (sumBase + j * L) mScr K L) s = s1 := ⟨_, rfl⟩
  have hm1 := modAddOps_eval (W := W) (aOff := accBase + j * L) (bOff := dblBase + j * L) (dst := sumBase + j * L) (scr := mScr)
    hN hL (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK acc dbl hacc hdbl s hacc_val hdbl_val hmScr_zero
  have hs1_out : ∀ k, ¬ (sumBase + j * L ≤ k ∧ k < sumBase + j * L + L) → s1 k = s k := fun k hk => by
    rw [← hs1_def]; exact hm1.1 k hk
  have hs1_in : ∀ i < L, s1 (sumBase + j * L + i) = ((acc + dbl) % M).testBit i := fun i hi => by
    rw [← hs1_def, hm1.2 _ (by omega), show sumBase + j * L + i - (sumBase + j * L) = i by omega, hsum_zero i hi, Bool.false_xor]
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (muxCopyOps (List.range N) (aOff + j) (sumBase + j * L) (accBase + j * L) (accBase + (j + 1) * L) L) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k =
      if accBase + (j + 1) * L ≤ k ∧ k < accBase + (j + 1) * L + L then
        xor (s1 k) (if s1 (aOff + j) then s1 (sumBase + j * L + (k - (accBase + (j + 1) * L))) else s1 (accBase + j * L + (k - (accBase + (j + 1) * L))))
      else s1 k := by
    rw [← hs2_def]; exact muxCopyOps_eval hN (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (Or.inr (by omega)) (Or.inl (by omega)) s1
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) (dblBase + j * L) tmp L) s2 = s3 := ⟨_, rfl⟩
  have hs3 : ∀ k, s3 k = if tmp ≤ k ∧ k < tmp + L then xor (s2 k) (s2 (dblBase + j * L + (k - tmp))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hN (Or.inl (by omega)) s2
  obtain ⟨s4, hs4_def⟩ : ∃ s4, evalOps (modAddOps (List.range N) (dblBase + j * L) tmp (dblBase + (j + 1) * L) mScr K L) s3 = s4 := ⟨_, rfl⟩
  have hs3_dbl : ∀ i < L, s3 (dblBase + j * L + i) = dbl.testBit i := fun i hi => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
    exact hdbl_val i hi
  have hs3_tmp : ∀ i < L, s3 (tmp + i) = dbl.testBit i := fun i hi => by
    rw [hs3, if_pos (by omega), show tmp + i - tmp = i by omega, hs2, if_neg (by omega), hs1_out _ (by omega),
      hs2, if_neg (by omega), hs1_out _ (by omega), htmp_zero i hi, hdbl_val i hi, Bool.false_xor]
  have hs3_mScr : ∀ t < 5 * L + 2, s3 (mScr + t) = false := fun t ht => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
    exact hmScr_zero t ht
  have hm4 := modAddOps_eval (W := W) (aOff := dblBase + j * L) (bOff := tmp) (dst := dblBase + (j + 1) * L) (scr := mScr)
    hN hL (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK dbl dbl hdbl hdbl s3 hs3_dbl hs3_tmp hs3_mScr
  have hs4_out : ∀ k, ¬ (dblBase + (j + 1) * L ≤ k ∧ k < dblBase + (j + 1) * L + L) → s4 k = s3 k := fun k hk => by
    rw [← hs4_def]; exact hm4.1 k hk
  have hs4_in : ∀ i < L, s4 (dblBase + (j + 1) * L + i) = ((2 * dbl) % M).testBit i := fun i hi => by
    rw [← hs4_def, hm4.2 _ (by omega), show dblBase + (j + 1) * L + i - (dblBase + (j + 1) * L) = i by omega,
      hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega), hdbl1_zero i hi, Bool.false_xor, two_mul]
  obtain ⟨s5, hs5_def⟩ : ∃ s5, evalOps (cnotCopyOps (List.range N) (dblBase + j * L) tmp L) s4 = s5 := ⟨_, rfl⟩
  have hs5 : ∀ k, s5 k = if tmp ≤ k ∧ k < tmp + L then xor (s4 k) (s4 (dblBase + j * L + (k - tmp))) else s4 k := by
    rw [← hs5_def]; exact cnotCopyOps_eval hN (Or.inl (by omega)) s4
  have hst_eq : evalOps (modMulStepOps (List.range N) aOff scr K L j) s = s5 := by
    dsimp only [accBase, dblBase, sumBase, tmp, mScr] at hs1_def hs2_def hs3_def hs4_def hs5_def
    dsimp only [modMulStepOps]
    rw [evalOps_append, evalOps_append, evalOps_append, evalOps_append,
      hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
  dsimp only
  rw [hst_eq]
  have hs5_unchanged : ∀ k, k < scr + (j + 1) * L ∨ (scr + (j + 1) * L + L ≤ k ∧ k < dblBase + (j + 1) * L) ∨
      (dblBase + (j + 1) * L + L ≤ k ∧ k < sumBase + j * L) ∨
      (sumBase + j * L + L ≤ k ∧ k < tmp) ∨ tmp + L ≤ k → s5 k = s k := fun k hk => by
    rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
  clear hs1_def hs2_def hs3_def hs4_def hs5_def hm1 hm4
  refine ⟨fun k hk => hs5_unchanged k (by rcases hk with h | h; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun t ht => ?_,
    fun m hm i hi => ?_, fun m hm i hi => ?_, fun m hm1 hm2 i hi => ?_, fun m hm1 hm2 i hi => ?_, fun m hm1 hm2 i hi => ?_⟩
  · rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_pos (by omega),
      show accBase + (j + 1) * L + i - (accBase + (j + 1) * L) = i by omega,
      hs1_out _ (by omega), hacc1_zero i hi, Bool.false_xor,
      hs1_out (aOff + j) (by rcases has with h | h <;> omega), ha_val j hj]
    cases hx : x.testBit j
    · rw [hs1_out (accBase + j * L + i) (by omega)]
      dsimp only [accBase]
      rw [hacc_val i hi]
      simp [Nat.mod_eq_of_lt hacc]
    · simp [hs1_in i hi]
  · rw [hs5, if_neg (by omega), hs4_in i hi]
  · rw [hs5, if_pos (by omega), show tmp + i - tmp = i by omega, hs4_out _ (by omega), hs4_out _ (by omega),
      hs3_tmp i hi, hs3_dbl i hi, Bool.xor_self]
  · rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega),
      hs1_out _ (by omega), hmScr_zero t ht]
  · have hmj : m * L ≤ j * L := Nat.mul_le_mul_right L hm
    exact hs5_unchanged _ (by left; omega)
  · have hmj : m * L + L ≤ (j + 1) * L := by
      calc m * L + L = (m + 1) * L := by ring
        _ ≤ (j + 1) * L := Nat.mul_le_mul_right L (by omega)
    have hj2 : (j + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have hj2_eq : (j + 2) * L = (j + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; left; omega)
  · have h1 : (j + 2) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h1_eq : (j + 2) * L = (j + 1) * L + L := by ring
    have h2_eq : (m + 2) * L = (m + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; right; left; omega)
  · have h1 : (j + 2) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h1_eq : (j + 2) * L = (j + 1) * L + L := by ring
    have h2_eq : (m + 2) * L = (m + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; left; omega)
  · have h1 : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 1) * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    have h2_eq : (m + 1) * L = m * L + L := by ring
    exact hs5_unchanged _ (by right; right; right; left; omega)

lemma modMulPOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff) (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff) (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + modMulScrW L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i)
    (hscr_zero : ∀ j < modMulScrW L, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modMulPOps (List.range N) aOff bOff dst scr K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modMulPOps (List.range N) aOff bOff dst scr K L) s k = xor (s k) (((x * y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  have hLL : L ≤ L * L := Nat.le_mul_of_pos_left L hL
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hcompV : ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, ValidOp W op :=
    modMulPComp_valid hN hL ha hb hscr has hbs
  have hcompW : ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    modMulPComp_wires hN (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega)
      (fun j hj => by dsimp [outP]; omega)
  obtain ⟨s0, hs0_def⟩ : ∃ s0, evalOps (cnotCopyOps (List.range N) bOff (scr + (L + 1) * L) L) s = s0 := ⟨_, rfl⟩
  have hs0 : ∀ k, s0 k = if scr + (L + 1) * L ≤ k ∧ k < scr + (L + 1) * L + L then xor (s k) (s (bOff + (k - (scr + (L + 1) * L)))) else s k := by
    rw [← hs0_def]; exact cnotCopyOps_eval hN (by rcases hbs with h | h <;> [left; right] <;> omega) s
  have hs0_a : ∀ i < L, s0 (aOff + i) = x.testBit i := fun i hi => by
    rw [hs0, if_neg (by rcases has with h | h <;> omega)]
    exact ha_val i hi
  have hinv : ∀ m ≤ L,
      let st := evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0
      (∀ k, k < scr ∨ scr + modMulScrW L ≤ k → st k = s0 k) ∧
      (∀ i < L, st (scr + m * L + i) = ((∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M).testBit i) ∧
      (∀ i < L, st (scr + (L + 1) * L + m * L + i) = ((2 ^ m * y) % M).testBit i) ∧
      (∀ t, m * L + L ≤ t → t < (L + 1) * L → st (scr + t) = false) ∧
      (∀ t, (L + 1) * L + m * L + L ≤ t → t < 2 * (L + 1) * L → st (scr + t) = false) ∧
      (∀ t, 2 * (L + 1) * L + m * L ≤ t → t < (3 * L + 2) * L → st (scr + t) = false) ∧
      (∀ t, (3 * L + 2) * L ≤ t → t < modMulScrW L → st (scr + t) = false) := by
    intro m hm
    have hL2_dbl : (L + 1) * L + L ≤ 2 * (L + 1) * L := by omega
    have hsum_end : 2 * (L + 1) * L + L * L = (3 * L + 2) * L := by ring
    induction m with
    | zero =>
      refine ⟨fun k _ => rfl, fun i hi => ?_, fun i hi => ?_, fun t ht1 ht2 => ?_,
        fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero, Finset.range_zero,
          Finset.sum_empty, Nat.zero_mod, Nat.zero_testBit]
        rw [hs0, if_neg (by omega)]; exact hscr_zero i (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero, pow_zero, one_mul,
          Nat.mod_eq_of_lt hy]
        rw [hs0, if_pos (by omega), show scr + (L + 1) * L + i - (scr + (L + 1) * L) = i by omega,
          show scr + (L + 1) * L + i = scr + ((L + 1) * L + i) by omega,
          hscr_zero _ (by omega), hb_val i hi, Bool.false_xor]
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t ht2
    | succ m ih =>
      have hm_le : m ≤ L := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_acc, ih_dbl, ih_hi1, ih_hi2, ih_hi3, ih_hi4⟩ := ih hm_le
      have hm1L : (m + 1) * L + L ≤ (L + 1) * L := by
        calc (m + 1) * L + L = (m + 2) * L := by ring
          _ ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
      have hstep_pres_a : ∀ i < L, evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0 (aOff + i) = x.testBit i := fun i hi => by
        rw [ih_out _ (by rcases has with h | h <;> [left; right] <;> omega)]; exact hs0_a i hi
      have hacc_lt : (∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M < M := Nat.mod_lt _ (by omega)
      have hdbl_lt : (2 ^ m * y) % M < M := Nat.mod_lt _ (by omega)
      have hmL_eq : (m + 1) * L = m * L + L := by ring
      have hm1_le_LL : m * L + L ≤ L * L := by
        have := Nat.mul_le_mul_right L hm; rw [hmL_eq] at this; exact this
      obtain ⟨hstep_out, hstep_acc, hstep_dbl, hstep_tmp, hstep_mScr,
          hstep_acc_le, hstep_dbl_le, hstep_dbl_gt, hstep_acc_gt, hstep_sum_gt⟩ :=
        modMulStepOps_eval hN hL hm ha hscr has hM1 hML hK x y
          ((∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M) ((2 ^ m * y) % M) hacc_lt hdbl_lt
          (evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0)
          hstep_pres_a ih_acc ih_dbl
          (fun i hi => by rw [show scr + (m + 1) * L + i = scr + ((m + 1) * L + i) by ring]; exact ih_hi1 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + (L + 1) * L + (m + 1) * L + i = scr + ((L + 1) * L + (m + 1) * L + i) by ring]
            exact ih_hi2 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + 2 * (L + 1) * L + m * L + i = scr + (2 * (L + 1) * L + m * L + i) by ring]
            exact ih_hi3 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + (3 * L + 2) * L + i = scr + ((3 * L + 2) * L + i) by ring]
            exact ih_hi4 _ (by omega) (by omega))
          (fun t ht => by
            rw [show scr + (3 * L + 3) * L + t = scr + ((3 * L + 3) * L + t) by ring]
            exact ih_hi4 _ (by omega) (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => by rw [hstep_out k hk, ih_out k hk], fun i hi => ?_, fun i hi => ?_,
        fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · rw [hstep_acc i hi]; congr 1; rw [Finset.sum_range_succ]
        cases x.testBit m <;> simp [Nat.add_mod, Nat.mod_mod]
      · rw [hstep_dbl i hi, Nat.pow_succ', mul_assoc, Nat.mul_mod_mod]
      · have hq : t = ((m + (t - (m + 1) * L) / L) + 1) * L + (t - (m + 1) * L) % L := by
          have := Nat.div_add_mod (t - (m + 1) * L) L; rw [Nat.mul_comm L _] at this; ring_nf at *; omega
        set off := (t - (m + 1) * L) / L
        set rem := (t - (m + 1) * L) % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hoff_pos : 1 ≤ off := Nat.div_pos (by omega) hL
        have hoff_lt : m + off < L := by
          by_contra hge
          have : (L + 1) * L ≤ ((m + off) + 1) * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hq]
        have heq_scr : scr + (((m + off) + 1) * L + rem) = scr + ((m + off) + 1) * L + rem := by ring
        rw [heq_scr, hstep_acc_gt (m + off) (by omega) hoff_lt rem hrem]
        rw [← heq_scr, ← hq]
        exact ih_hi1 t (by
          have : (m + 1) * L = m * L + L := by ring
          omega) ht2
      · have hq : t = (L + 1) * L + ((m + (t - ((L + 1) * L + (m + 1) * L)) / L) + 1) * L +
            (t - ((L + 1) * L + (m + 1) * L)) % L := by
          have := Nat.div_add_mod (t - ((L + 1) * L + (m + 1) * L)) L; rw [Nat.mul_comm L _] at this; ring_nf at *; omega
        set off := (t - ((L + 1) * L + (m + 1) * L)) / L
        set rem := (t - ((L + 1) * L + (m + 1) * L)) % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hoff_pos : 1 ≤ off := Nat.div_pos (by omega) hL
        have hoff_lt : m + off < L := by
          by_contra hge
          have : (L + 1) * L ≤ ((m + off) + 1) * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hq]
        have heq_scr : scr + ((L + 1) * L + ((m + off) + 1) * L + rem) =
            scr + (L + 1) * L + ((m + off) + 1) * L + rem := by ring
        rw [heq_scr, hstep_dbl_gt (m + off) (by omega) hoff_lt rem hrem]
        rw [← heq_scr, ← hq]
        exact ih_hi2 t (by
          have : (m + 1) * L = m * L + L := by ring
          omega) ht2
      · set d := t - 2 * (L + 1) * L
        set q := d / L
        set rem := d % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hqm : m < q := by
          have : 1 ≤ d / L - m := by
            have := Nat.div_le_div_right (c := L) (show (m + 1) * L ≤ d by omega)
            rw [Nat.mul_div_left _ (by omega)] at this; omega
          omega
        have hq_lt : q < L := by
          have hLL : 2 * (L + 1) * L + L * L = (3 * L + 2) * L := by ring
          exact Nat.div_lt_of_lt_mul (by omega)
        have heq_scr : scr + t = scr + 2 * (L + 1) * L + q * L + rem := by
          have hdiv : q * L + rem = d := by
            dsimp [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod d L
          omega
        rw [heq_scr, hstep_sum_gt q hqm hq_lt rem hrem]
        rw [← heq_scr]
        exact ih_hi3 t (by have : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega); omega) ht2
      · by_cases htm : t < (3 * L + 3) * L
        · rw [show scr + t = scr + (3 * L + 2) * L + (t - (3 * L + 2) * L) by omega]
          exact hstep_tmp _ (by omega)
        · rw [show scr + t = scr + (3 * L + 3) * L + (t - (3 * L + 3) * L) by omega]
          exact hstep_mScr _ (by omega)
  have hcomp_eval := hinv L le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (modMulPComp (List.range N) aOff bOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range L).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0 := by
    rw [← hsc_def, modMulPComp, rangeFuel_eq_range hN, evalOps_append, hs0_def]
  have hsc_out : ∀ k, ¬ outP k → evalOps (cnotCopyOps (List.range N) (scr + L * L) dst L) sc k = sc k := fun k hk => by
    have hdisj_copy : (scr + L * L) + L ≤ dst ∨ dst + L ≤ scr + L * L := by
      rcases hds with h | h <;> [right; left] <;> omega
    rw [cnotCopyOps_eval hN hdisj_copy sc k, if_neg (by dsimp [outP] at hk; exact hk)]
  have hb := evalOps_bennett_at outP (modMulPComp (List.range N) aOff bOff scr K L)
    (cnotCopyOps (List.range N) (scr + L * L) dst L) s hcompV hcompW
    (fun k hk => by rw [hsc_def]; exact hsc_out k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modMulPOps]; exact hb.1 k hk
  · dsimp only [modMulPOps]
    have hdisj_copy : (scr + L * L) + L ≤ dst ∨ dst + L ≤ scr + L * L := by
      rcases hds with h | h <;> [right; left] <;> omega
    rw [hb.2 k hk, hsc_def, cnotCopyOps_eval hN hdisj_copy sc k, if_pos hk]
    have hsc_k : sc k = s k := by
      rw [hsc_eq, hcomp_eval.1 k (by rcases hds with h | h <;> [left; right] <;> omega),
        hs0, if_neg (by rcases hds with h | h <;> omega)]
    have hmod_sum : (∑ j ∈ Finset.range L, if x.testBit j then (2 ^ j * y) % M else 0) % M =
        (∑ j ∈ Finset.range L, if x.testBit j then 2 ^ j * y else 0) % M := by
      have hterm : ∀ j, (if x.testBit j then (2 ^ j * y) % M else 0) % M =
          (if x.testBit j then 2 ^ j * y else 0) % M := fun j => by
        cases x.testBit j <;> simp [Nat.mod_mod]
      rw [Finset.sum_nat_mod]; conv_rhs => rw [Finset.sum_nat_mod]
      simp_rw [hterm]
    have hsc_acc : sc (scr + L * L + (k - dst)) = ((x * y) % M).testBit (k - dst) := by
      rw [hsc_eq, hcomp_eval.2.1 (k - dst) (by omega), hmod_sum, sum_testBit_mul x y L (by omega)]
    rw [hsc_k, hsc_acc]

lemma list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma modAddOps_length_le {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) :
    (modAddOps (List.range N) aOff bOff dst scr K L).length ≤ 25 * L + 2 := by
  have h1 : (rippleAddOps (List.range N) aOff bOff scr (scr + L) L).length = 5 * L := by
    simp [rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
    ring
  have h2 : (modReduceOps (List.range N) dst scr (scr + 2 * L + 1) K L).length ≤ 15 * L + 2 := by
    have hc : (modReduceComp (List.range N) scr (scr + 2 * L + 1) K L).length ≤ 6 * L := by
      simp [modReduceComp, initConstOps, rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
      have : ((List.range L).filter fun i => K.bits[i]?.getD false).length ≤ L :=
        (List.length_filter_le _ _).trans (by simp)
      omega
    have hcp : (modReduceCopy (List.range N) dst scr (scr + 2 * L + 1) L).length = 2 * L + 2 := by
      simp [modReduceCopy, ctrlCopyInvOps, ctrlCopyOps, rangeFuel_eq_range hN]
      omega
    simp [modReduceOps]; omega
  simp [modAddOps]; omega

lemma modSubOps_length_le {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) :
    (modSubOps (List.range N) aOff bOff dst scr M K L).length ≤ 41 * L + 4 := by
  have hc : (modSubComp (List.range N) aOff bOff scr M L).length ≤ 13 * L + 1 := by
    simp [modSubComp, initConstOps, rippleAddOps, cnotCopyOps, flipRangeOps, rangeFuel_eq_range hN, List.length_flatMap]
    have : ((List.range L).filter fun i => M.bits[i]?.getD false).length ≤ L :=
      (List.length_filter_le _ _).trans (by simp)
    omega
  have hr : (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L).length ≤ 15 * L + 2 := by
    have hc1 : (modReduceComp (List.range N) (scr + 4 * L + 1) (scr + 6 * L + 2) K L).length ≤ 6 * L := by
      simp [modReduceComp, initConstOps, rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
      have : ((List.range L).filter fun i => K.bits[i]?.getD false).length ≤ L :=
        (List.length_filter_le _ _).trans (by simp)
      omega
    have hcp : (modReduceCopy (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) L).length = 2 * L + 2 := by
      simp [modReduceCopy, ctrlCopyInvOps, ctrlCopyOps, rangeFuel_eq_range hN]
      omega
    simp [modReduceOps]; omega
  simp [modSubOps]; omega

lemma modMulPOps_length_le {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) :
    (modMulPOps (List.range N) aOff bOff dst scr K L).length ≤ 112 * L * L + 15 * L := by
  have hstep : ∀ j, (modMulStepOps (List.range N) aOff scr K L j).length ≤ 56 * L + 6 := fun j => by
    have h1 := modAddOps_length_le (N := N) (aOff := scr + j * L) (bOff := scr + (L + 1) * L + j * L)
      (dst := scr + 2 * (L + 1) * L + j * L) (scr := scr + (3 * L + 3) * L) (K := K) hN
    have h2 := muxCopyOps_length N (aOff + j) (scr + 2 * (L + 1) * L + j * L) (scr + j * L) (scr + (j + 1) * L) L
    have h3 : (cnotCopyOps (List.range N) (scr + (L + 1) * L + j * L) (scr + (3 * L + 2) * L) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hN]
    have h4 := modAddOps_length_le (N := N) (aOff := scr + (L + 1) * L + j * L) (bOff := scr + (3 * L + 2) * L)
      (dst := scr + (L + 1) * L + (j + 1) * L) (scr := scr + (3 * L + 3) * L) (K := K) hN
    simp [modMulStepOps]; omega
  have hflat : ((List.range L).flatMap (modMulStepOps (List.range N) aOff scr K L)).length ≤ L * (56 * L + 6) := by
    rw [List.length_flatMap]
    calc (List.map (fun j => (modMulStepOps (List.range N) aOff scr K L j).length) (List.range L)).sum
        ≤ (List.map (fun _ => 56 * L + 6) (List.range L)).sum := by
          have hs : ∀ l : List ℕ, (l.map (fun j => (modMulStepOps (List.range N) aOff scr K L j).length)).sum ≤
              (l.map (fun _ => 56 * L + 6)).sum := fun l => by
            induction l with
            | nil => simp
            | cons j _ ih => simp only [List.map_cons, List.sum_cons]; have := hstep j; omega
          exact hs (List.range L)
      _ = L * (56 * L + 6) := by rw [list_sum_map_const, List.length_range]
  have hcomp : (modMulPComp (List.range N) aOff bOff scr K L).length ≤ L * (56 * L + 6) + L := by
    dsimp [modMulPComp]; rw [rangeFuel_eq_range hN, List.length_append]
    have hc : (cnotCopyOps (List.range N) bOff (scr + (L + 1) * L) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hN]
    omega
  have hcopy : (cnotCopyOps (List.range N) (scr + L * L) dst L).length = L := by
    simp [cnotCopyOps, rangeFuel_eq_range hN]
  simp only [modMulPOps, List.length_append, List.length_reverse]
  have : 2 * (L * (56 * L + 6) + L) + L = 112 * L * L + 15 * L := by ring
  omega

/-! ### `fqAddOps`, `fqSubOps`, `fqScalarMulOps`, `fqMulXOps`, `fqMulOps`, `fqPowOps` -/

def fqAddOps (fuel : List ℕ) (r aOff bOff dst scr K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modAddOps fuel (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)

def fqSubOps (fuel : List ℕ) (r aOff bOff dst scr M K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modSubOps fuel (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)

def fqScalarMulOps (fuel : List ℕ) (r cOff bOff dst scr K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modMulPOps fuel cOff (bOff + j * L) (dst + j * L) scr K L)

def fqMulXScrW (r L : ℕ) : ℕ := 3 * (r * L) + modMulScrW L

def fqMulXComp (fuel : List ℕ) (negF : List ℕ) (r xOff scr K L : ℕ) : List Op :=
  let R := r * L
  (rangeFuel fuel r).flatMap (fun j => initConstOps fuel (scr + j * L) (negF[j]?.getD 0) L) ++
  fqScalarMulOps fuel r (xOff + (r - 1) * L) scr (scr + R) (scr + 3 * R) K L ++
  cnotCopyOps fuel (scr + R) (scr + 2 * R) L ++
  (rangeFuel fuel (r - 1)).flatMap (fun j =>
    modAddOps fuel (xOff + j * L) (scr + R + (j + 1) * L) (scr + 2 * R + (j + 1) * L) (scr + 3 * R) K L)

def fqMulXOps (fuel : List ℕ) (negF : List ℕ) (r xOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  fqMulXComp fuel negF r xOff scr K L ++
  cnotCopyOps fuel (scr + 2 * R) dst R ++
  (fqMulXComp fuel negF r xOff scr K L).reverse

def fqMulScrW (r L : ℕ) : ℕ := (3 * r + 1) * (r * L) + fqMulXScrW r L

def fqMulComp (fuel : List ℕ) (negF : List ℕ) (r aOff bOff scr K L : ℕ) : List Op :=
  let R := r * L
  let accBase := scr
  let shiftBase := scr + (r + 1) * R
  let termBase := scr + (2 * r + 1) * R
  let subScr := scr + (3 * r + 1) * R
  (rangeFuel fuel r).flatMap fun k =>
    fqMulXOps fuel negF r (accBase + k * R) (shiftBase + k * R) subScr K L ++
    fqScalarMulOps fuel r (aOff + (r - 1 - k) * L) bOff (termBase + k * R) subScr K L ++
    fqAddOps fuel r (shiftBase + k * R) (termBase + k * R) (accBase + (k + 1) * R) subScr K L

def fqMulOps (fuel : List ℕ) (negF : List ℕ) (r aOff bOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  fqMulComp fuel negF r aOff bOff scr K L ++
  cnotCopyOps fuel (scr + r * R) dst R ++
  (fqMulComp fuel negF r aOff bOff scr K L).reverse

def fqPowScrW (E r L : ℕ) : ℕ := 2 * (E + 1) * (r * L) + fqMulScrW r L

def fqPowComp (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r xOff scr K L : ℕ) : List Op :=
  let R := r * L
  let E := expBits.length
  let sqBase := scr
  let resBase := scr + (E + 1) * R
  let subScr := scr + 2 * (E + 1) * R
  cnotCopyOps fuel xOff sqBase R ++
  [opX resBase] ++
  (rangeFuel fuel E).flatMap fun t =>
    fqMulOps fuel negF r (sqBase + t * R) (sqBase + t * R) (sqBase + (t + 1) * R) subScr K L ++
    (if expBits[t]?.getD false then
      fqMulOps fuel negF r (resBase + t * R) (sqBase + t * R) (resBase + (t + 1) * R) subScr K L
     else cnotCopyOps fuel (resBase + t * R) (resBase + (t + 1) * R) R)

def fqPowOps (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r xOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  let E := expBits.length
  fqPowComp fuel negF expBits r xOff scr K L ++
  cnotCopyOps fuel (scr + (E + 1 + E) * R) dst R ++
  (fqPowComp fuel negF expBits r xOff scr K L).reverse

lemma fqAddOps_valid {W N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + r * L ≤ bOff ∨ bOff + r * L ≤ aOff)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ dst) :
    ∀ op ∈ fqAddOps (List.range N) r aOff bOff dst scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop
  simp only [fqAddOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ r * L := Nat.mul_le_mul_right L hj
  exact modAddOps_valid hNL hL (by omega) (by omega) (by omega) hscr
    (by rcases hab with h | h <;> [left; right] <;> omega)
    (by rcases had with h | h <;> [left; right] <;> omega)
    (by rcases has with h | h <;> [left; right] <;> omega)
    (by rcases hbd with h | h <;> [left; right] <;> omega)
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqAddOps_wires {P : ℕ → Prop} {N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < 5 * L + 2, P (scr + k)) :
    ∀ op ∈ fqAddOps (List.range N) r aOff bOff dst scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop
  simp only [fqAddOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ r * L := Nat.mul_le_mul_right L hj
  exact modAddOps_wires hNL
    (fun i hi => by rw [show aOff + j * L + i = aOff + (j * L + i) by omega]; exact ha _ (by omega))
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqAddOps_eval {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + r * L ≤ bOff ∨ bOff + r * L ≤ aOff)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (u v : ℕ → ℕ)
    (hu : ∀ j < r, u j < M) (hv : ∀ j < r, v j < M) (s : ℕ → Bool)
    (ha_val : ∀ j < r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < 5 * L + 2, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqAddOps (List.range N) r aOff bOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqAddOps (List.range N) r aOff bOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((u j + v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((u j + v j) % M).testBit i)) := by
    intro m hm
    induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by
        calc m * L + L = (m + 1) * L := by ring
          _ ≤ r * L := Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)) s
      have hma : ∀ i < L, st (aOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases had with h | h <;> omega)]; exact ha_val m hm i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < 5 * L + 2, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modAddOps_eval (W := W) (aOff := aOff + m * L) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL (by omega) (by omega) (by omega) hscr
        (by rcases hab with h | h <;> [left; right] <;> omega)
        (by rcases had with h | h <;> [left; right] <;> omega)
        (by rcases has with h | h <;> [left; right] <;> omega)
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK (u m) (v m) (hu m hm) (hv m hm) st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
              _ = (j + 1) * L := by ring
              _ ≤ m * L := Nat.mul_le_mul_right L hjm
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje
          rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega,
            ih_out _ (by omega)]
  simpa [fqAddOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqSubOps_valid {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ dst) :
    ∀ op ∈ fqSubOps (List.range N) r aOff bOff dst scr M K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqSubOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modSubOps_valid hNL hL (by omega) (by omega) (by omega) hscr
    (by rcases has with h | h <;> [left; right] <;> omega)
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqSubOps_wires {P : ℕ → Prop} {N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < 9 * L + 3, P (scr + k)) :
    ∀ op ∈ fqSubOps (List.range N) r aOff bOff dst scr M K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqSubOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modSubOps_wires hNL
    (fun i hi => by rw [show aOff + j * L + i = aOff + (j * L + i) by omega]; exact ha _ (by omega))
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqSubOps_eval {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (u v : ℕ → ℕ)
    (hu : ∀ j < r, u j < M) (hv : ∀ j < r, v j < M) (s : ℕ → Bool)
    (ha_val : ∀ j < r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < 9 * L + 3, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqSubOps (List.range N) r aOff bOff dst scr M K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqSubOps (List.range N) r aOff bOff dst scr M K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((M + u j - v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((M + u j - v j) % M).testBit i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by rw [show m * L + L = (m + 1) * L by ring]; exact Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)) s
      have hma : ∀ i < L, st (aOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases had with h | h <;> omega)]; exact ha_val m hm i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < 9 * L + 3, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modSubOps_eval (W := W) (aOff := aOff + m * L) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL (by omega) (by omega) (by omega) hscr
        (by rcases had with h | h <;> [left; right] <;> omega)
        (by rcases has with h | h <;> [left; right] <;> omega)
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK (u m) (v m) (hu m hm) (hv m hm) st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega, ih_out _ (by omega)]
  simpa [fqSubOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqScalarMulOps_valid {W N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (hc : cOff + L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (hcs : cOff + L ≤ scr ∨ scr + modMulScrW L ≤ cOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + modMulScrW L ≤ dst) :
    ∀ op ∈ fqScalarMulOps (List.range N) r cOff bOff dst scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqScalarMulOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modMulPOps_valid hNL hL hc (by omega) (by omega) hscr hcs
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqScalarMulOps_wires {P : ℕ → Prop} {N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N)
    (hc : ∀ i < L, P (cOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ fqScalarMulOps (List.range N) r cOff bOff dst scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqScalarMulOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modMulPOps_wires hNL hc
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqScalarMulOps_eval {W N r cOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (hc : cOff + L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (hcd : cOff + L ≤ dst ∨ dst + r * L ≤ cOff) (hcs : cOff + L ≤ scr ∨ scr + modMulScrW L ≤ cOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff) (hbs : bOff + r * L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + modMulScrW L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (c : ℕ) (hc_lt : c < M) (v : ℕ → ℕ) (hv : ∀ j < r, v j < M)
    (s : ℕ → Bool) (hc_val : ∀ i < L, s (cOff + i) = c.testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < modMulScrW L, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqScalarMulOps (List.range N) r cOff bOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqScalarMulOps (List.range N) r cOff bOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((c * v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((c * v j) % M).testBit i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by rw [show m * L + L = (m + 1) * L by ring]; exact Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L)) s
      have hmc : ∀ i < L, st (cOff + i) = c.testBit i := fun i hi => by
        rw [ih_out _ (by rcases hcd with h | h <;> omega)]; exact hc_val i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < modMulScrW L, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modMulPOps_eval (W := W) (aOff := cOff) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL hc (by omega) (by omega) hscr
        (by rcases hcd with h | h <;> [left; right] <;> omega) hcs
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK c (v m) hc_lt (hv m hm) st hmc hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega, ih_out _ (by omega)]
  simpa [fqScalarMulOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqMulXComp_valid {W N : ℕ} (negF : List ℕ) {r xOff scr K L : ℕ}
    (hN : max r L ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff) :
    ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hxlast : (r - 1) * L + L ≤ r * L := by
    rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hL_mod : L ≤ modMulScrW L := by omega
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  rw [hXscrW] at hscr hxs
  intro op hop
  simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.mem_append,
    List.mem_flatMap, List.mem_range] at hop
  rcases hop with ((⟨j, hj, h1⟩ | h2) | h3) | ⟨j, hj, h4⟩
  · have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
    exact initConstOps_valid hNL (by omega) op h1
  · exact fqScalarMulOps_valid hN hL (by omega) (by omega)
      (by omega) (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) (Or.inl (by omega)) op h2
  · exact cnotCopyOps_valid hNL (by omega) (by omega) (Or.inl (by omega)) op h3
  · have hj1 : (j + 1) * L + L ≤ r * L := by
      rw [show (j + 1) * L + L = (j + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have hj0 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    exact modAddOps_valid hNL hL (by omega) (by omega)
      (by omega) (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4

lemma fqMulXComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r xOff scr K L : ℕ}
    (hN : max r L ≤ N) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hscr : ∀ k < fqMulXScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hL_mod : L ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hmem : ∀ off len, off + len ≤ fqMulXScrW r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hxlast : (r - 1) * L + L ≤ r * L := by rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  have hsub_mod : 3 * (r * L) + modMulScrW L ≤ fqMulXScrW r L := by rw [hXscrW]
  intro op hop
  simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.mem_append,
    List.mem_flatMap, List.mem_range] at hop
  rcases hop with ((⟨j, hj, h1⟩ | h2) | h3) | ⟨j, hj, h4⟩
  · have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
    exact initConstOps_wires hNL (hmem (j * L) L (by rw [hXscrW]; omega)) op h1
  · exact fqScalarMulOps_wires hN
      (fun i hi => by rw [show xOff + (r - 1) * L + i = xOff + ((r - 1) * L + i) by omega]; exact hx _ (by omega))
      (hmem 0 (r * L) (by rw [hXscrW]; omega) |> fun f i hi => by simpa using f i hi)
      (hmem (r * L) (r * L) (by rw [hXscrW]; omega))
      (hmem (3 * (r * L)) (modMulScrW L) hsub_mod) op h2
  · exact cnotCopyOps_wires hNL (fun i hi => ⟨hmem (r * L) L (by rw [hXscrW]; omega) i hi,
      hmem (2 * (r * L)) L (by rw [hXscrW]; omega) i hi⟩) op h3
  · have hj1 : (j + 1) * L + L ≤ r * L := by rw [show (j + 1) * L + L = (j + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have hj0 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    exact modAddOps_wires hNL
      (fun i hi => by rw [show xOff + j * L + i = xOff + (j * L + i) by omega]; exact hx _ (by omega))
      (fun i hi => by
        rw [show scr + r * L + (j + 1) * L + i = scr + (r * L + (j + 1) * L) + i by omega]
        exact hmem (r * L + (j + 1) * L) L (by rw [hXscrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + 2 * (r * L) + (j + 1) * L + i = scr + (2 * (r * L) + (j + 1) * L) + i by omega]
        exact hmem (2 * (r * L) + (j + 1) * L) L (by rw [hXscrW]; omega) i hi)
      (fun k hk => hmem (3 * (r * L)) (modMulScrW L) hsub_mod k (by dsimp [modMulScrW] at *; omega)) op h4

lemma fqMulXOps_valid {W N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ dst) :
    ∀ op ∈ fqMulXOps (List.range N) negF r xOff dst scr K L, ValidOp W op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have h2R : scr + 2 * (r * L) + r * L = scr + 3 * (r * L) := by ring
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hL_mod : L ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  intro op hop; simp only [fqMulXOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulXComp_valid negF hN1 hL hr hx hscr hxs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd
      (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact fqMulXComp_valid negF hN1 hL hr hx hscr hxs op h3

lemma fqMulXOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqMulXScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulXOps (List.range N) negF r xOff dst scr K L, opAllWires P op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have h2R : 2 * (r * L) + r * L = 3 * (r * L) := by ring
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  intro op hop; simp only [fqMulXOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulXComp_wires negF hN1 hr hx hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + 2 * (r * L) + i = scr + (2 * (r * L) + i) by omega]
      exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqMulXComp_wires negF hN1 hr hx hscr op h3

lemma fqMulXOps_eval {W N : ℕ} (negF : List ℕ) {r xOff dst scr M K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxd : xOff + r * L ≤ dst ∨ dst + r * L ≤ xOff)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (hnegF : ∀ j < r, negF[j]?.getD 0 < M) (u : ℕ → ℕ) (hu : ∀ j < r, u j < M)
    (s : ℕ → Bool)
    (hx_val : ∀ j < r, ∀ i < L, s (xOff + j * L + i) = (u j).testBit i)
    (hscr_zero : ∀ k < fqMulXScrW r L, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqMulXOps (List.range N) negF r xOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqMulXOps (List.range N) negF r xOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) ((((if j = 0 then 0 else u (j - 1)) + u (r - 1) * (negF[j]?.getD 0)) % M).testBit i)) := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN1
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hL_mod : L ≤ modMulScrW L := by omega
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  rw [hXscrW] at hscr hxs hds hscr_zero
  let outP := fun k => dst ≤ k ∧ k < dst + r * L
  have hcompV : ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, ValidOp W op :=
    fqMulXComp_valid negF hN1 hL hr hx hscr hxs
  have hcompW : ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    fqMulXComp_wires negF hN1 hr (fun i hi => by dsimp [outP]; omega) (fun k hk => by dsimp [outP]; omega)
  have hinit_inv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L)) s
      (∀ k, k < scr ∨ scr + m * L ≤ k → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (scr + j * L + i) = (negF[j]?.getD 0).testBit i) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      have hm_eq : (m + 1) * L = m * L + L := by ring
      have hm1 : m * L + L ≤ r * L := by rw [← hm_eq]; exact Nat.mul_le_mul_right L hm
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [initConstOps_eval hNL, if_neg (by omega), ih_out k (by rcases hk with h | h <;> [left; right] <;> omega)]
      · rw [initConstOps_eval hNL]
        by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have := Nat.mul_le_mul_right L (by omega : j + 1 ≤ m)
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [if_pos (by omega), ih_out _ (by omega),
            show scr + j * L + i = scr + (j * L + i) by omega, hscr_zero _ (by omega),
            Bool.false_xor, show scr + (j * L + i) - (scr + j * L) = i by omega]
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps ((List.range r).flatMap (fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L)) s = s1 := ⟨_, rfl⟩
  have hs1 := hinit_inv r le_rfl
  rw [hs1_def] at hs1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (fqScalarMulOps (List.range N) r (xOff + (r - 1) * L) scr (scr + r * L) (scr + 3 * (r * L)) K L) s1 = s2 := ⟨_, rfl⟩
  have hxlast : (r - 1) * L + L ≤ r * L := by rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hs2 := fqScalarMulOps_eval (W := W) (N := N) (r := r) (cOff := xOff + (r - 1) * L) (bOff := scr) (dst := scr + r * L) (scr := scr + 3 * (r * L))
    hN1 hL (by omega) (by omega) (by omega) (by omega)
    (by rcases hxs with h | h <;> [left; right] <;> omega)
    (by rcases hxs with h | h <;> [left; right] <;> omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK (u (r - 1)) (hu (r - 1) (by omega)) (fun j => negF[j]?.getD 0) hnegF s1
    (fun i hi => by rw [hs1.1 _ (by rcases hxs with h | h <;> [left; right] <;> omega)]; exact hx_val (r - 1) (by omega) i hi)
    hs1.2 (fun k hk => by
      rw [hs1.1 _ (by omega), show scr + 3 * (r * L) + k = scr + (3 * (r * L) + k) by omega]
      exact hscr_zero _ (by omega))
  rw [hs2_def] at hs2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) (scr + r * L) (scr + 2 * (r * L)) L) s2 = s3 := ⟨_, rfl⟩
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hs3 : ∀ k, s3 k = if scr + 2 * (r * L) ≤ k ∧ k < scr + 2 * (r * L) + L then xor (s2 k) (s2 (scr + r * L + (k - (scr + 2 * (r * L))))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hNL (Or.inl (by omega)) s2
  have hadd_inv : ∀ m ≤ r - 1,
      let st := evalOps ((List.range m).flatMap (fun j =>
        modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3
      (∀ k, ¬ (scr + 2 * (r * L) + L ≤ k ∧ k < scr + 2 * (r * L) + (m + 1) * L) → st k = s3 k) ∧
      (∀ j < m, ∀ i < L, st (scr + 2 * (r * L) + (j + 1) * L + i) = ((u j + u (r - 1) * (negF[j + 1]?.getD 0)) % M).testBit i) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k hk => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm_eq : (m + 1) * L = m * L + L := by ring
      have hm2_eq : (m + 1 + 1) * L = (m + 1) * L + L := by ring
      have hL_le_m1 : L ≤ (m + 1) * L := Nat.le_mul_of_pos_left L (by omega)
      have hm1 : (m + 1) * L + L ≤ r * L := by rw [show (m + 1) * L + L = (m + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
      have hm0 : m * L + L ≤ r * L := by rw [← hm_eq]; exact Nat.mul_le_mul_right L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j =>
        modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3
      have hma : ∀ i < L, st (xOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hxs with h | h <;> intro hbad <;> omega),
          hs3, if_neg (by rcases hxs with h | h <;> omega),
          hs2.1 _ (by rcases hxs with h | h <;> omega),
          hs1.1 _ (by rcases hxs with h | h <;> omega)]
        exact hx_val m (by omega) i hi
      have hmb : ∀ i < L, st (scr + r * L + (m + 1) * L + i) = ((u (r - 1) * (negF[m + 1]?.getD 0)) % M).testBit i := fun i hi => by
        rw [ih_out _ (by omega), hs3, if_neg (by omega), hs2.2 (m + 1) (by omega) i hi,
          hs1.1 _ (by omega), show scr + r * L + (m + 1) * L + i = scr + (r * L + (m + 1) * L + i) by omega,
          hscr_zero _ (by omega), Bool.false_xor]
      have hmscr : ∀ k < 5 * L + 2, st (scr + 3 * (r * L) + k) = false := fun k hk => by
        rw [ih_out _ (by omega), hs3, if_neg (by omega), hs2.1 _ (by omega), hs1.1 _ (by omega),
          show scr + 3 * (r * L) + k = scr + (3 * (r * L) + k) by omega]
        exact hscr_zero _ (by omega)
      have hstep := modAddOps_eval (W := W) (aOff := xOff + m * L) (bOff := scr + r * L + (m + 1) * L)
        (dst := scr + 2 * (r * L) + (m + 1) * L) (scr := scr + 3 * (r * L))
        hNL hL (by omega) (by omega) (by omega) (by omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK (u m) ((u (r - 1) * (negF[m + 1]?.getD 0)) % M) (hu m (by omega)) (Nat.mod_lt _ (by omega))
        st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (scr + 2 * (r * L) + (m + 1) * L ≤ k ∧ k < scr + 2 * (r * L) + (m + 1) * L + L) := by
          intro h; apply hk; constructor <;> omega
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : (j + 1) * L + i < (m + 1) * L := by
            have := Nat.mul_le_mul_right L (by omega : j + 2 ≤ m + 1)
            rw [show (j + 2) * L = (j + 1) * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje
          rw [hstep.2 _ (by omega), show scr + 2 * (r * L) + (j + 1) * L + i - (scr + 2 * (r * L) + (j + 1) * L) = i by omega,
            ih_out _ (by omega), hs3, if_neg (by omega), hs2.1 _ (by omega), hs1.1 _ (by omega),
            show scr + 2 * (r * L) + (j + 1) * L + i = scr + (2 * (r * L) + (j + 1) * L + i) by omega,
            hscr_zero _ (by omega), Bool.false_xor, Nat.add_mod_mod]
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqMulXComp (List.range N) negF r xOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range (r - 1)).flatMap (fun j =>
      modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3 := by
    rw [← hsc_def, fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, evalOps_append, evalOps_append,
      evalOps_append, hs1_def, hs2_def, hs3_def]
  have hadd := hadd_inv (r - 1) le_rfl
  rw [← hsc_eq] at hadd
  have hrm1 : (r - 1 + 1) * L = r * L := by rw [show r - 1 + 1 = r by omega]
  have hcopy_disj : scr + 2 * (r * L) + r * L ≤ dst ∨ dst + r * L ≤ scr + 2 * (r * L) := by
    rcases hds with h | h <;> [right; left] <;> omega
  have hb := evalOps_bennett_at outP (fqMulXComp (List.range N) negF r xOff scr K L)
    (cnotCopyOps (List.range N) (scr + 2 * (r * L)) dst (r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hcopy_disj sc k, if_neg hk])
  refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
  · dsimp only [fqMulXOps]; exact hb.1 k hk
  · have hj1 : j * L + i < r * L := by calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                                            _ = (j + 1) * L := by ring
                                            _ ≤ r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqMulXOps]
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hcopy_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega]
    have hsc_dst : sc (dst + j * L + i) = s (dst + j * L + i) := by
      rw [hadd.1 _ (by rcases hds with h | h <;> omega),
        hs3, if_neg (by rcases hds with h | h <;> omega),
        hs2.1 _ (by rcases hds with h | h <;> omega),
        hs1.1 _ (by rcases hds with h | h <;> omega)]
    rw [hsc_dst]; congr 1
    cases j with
    | zero =>
      have hs2_0 := hs2.2 0 hr i hi
      simp only [Nat.zero_mul, Nat.add_zero] at hs2_0
      simp only [Nat.zero_mul, ↓reduceIte, zero_add]
      rw [hadd.1 _ (by omega), hs3, if_pos (by omega), show scr + 2 * (r * L) + i - (scr + 2 * (r * L)) = i by omega,
        hs2.1 _ (by omega), hs1.1 _ (by omega), show scr + 2 * (r * L) + i = scr + (2 * (r * L) + i) by omega,
        hscr_zero _ (by omega), Bool.false_xor, hs2_0,
        hs1.1 _ (by omega), show scr + r * L + i = scr + (r * L + i) by omega,
        hscr_zero _ (by omega), Bool.false_xor]
    | succ j' =>
      have hj' : j' < r - 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      simpa [Nat.add_assoc] using hadd.2 j' hj' i hi

lemma fqMulComp_valid {W N : ℕ} (negF : List ℕ) {r aOff bOff scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hscr : scr + fqMulScrW r L ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ bOff) :
    ∀ op ∈ fqMulComp (List.range N) negF r aOff bOff scr K L, ValidOp W op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hScrW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  rw [hScrW, hXscrW] at hscr has hbs
  have h_r1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
  have h_2r1 : (2 * r + 1) * (r * L) = 2 * r * (r * L) + r * L := by ring
  have h_3r1 : (3 * r + 1) * (r * L) = 3 * r * (r * L) + r * L := by ring
  have hR_le : r * L ≤ r * (r * L) := Nat.le_mul_of_pos_left (r * L) hr
  have h1_le_3 : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  have h2_le_3 : (2 * r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  intro op hop
  simp only [fqMulComp, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range, List.mem_append] at hop
  rcases hop with ⟨k, hk, (h1 | h2) | h3⟩
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have hk1 : k * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show k * (r * L) + r * L = (k + 1) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk_ge : (r + 1) * (r * L) ≤ (r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulXOps_valid negF hN hL hr (by omega) (by omega) (by rw [hXscrW]; omega) (Or.inl (by omega)) (Or.inl (by omega)) op h1
  · have har : (r - 1 - k) * L + L ≤ r * L := by
      rw [show (r - 1 - k) * L + L = ((r - 1 - k) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk_ge : (2 * r + 1) * (r * L) ≤ (2 * r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqScalarMulOps_valid hN1 hL (by omega) hb (by omega) (by omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases hbs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) op h2
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have h_k1 : (k + 1) * (r * L) = k * (r * L) + r * L := by ring
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk_ge : (r + 1) * (r * L) ≤ (r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk_ge : (2 * r + 1) * (r * L) ≤ (2 * r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have hak1 : (k + 1) * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show (k + 1) * (r * L) + r * L = (k + 2) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqAddOps_valid hN1 hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h3

lemma fqMulComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r aOff bOff scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hscr : ∀ k < fqMulScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulComp (List.range N) negF r aOff bOff scr K L, opAllWires P op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hScrW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmem : ∀ off len, off + len ≤ fqMulScrW r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hsub_le : (3 * r + 1) * (r * L) + fqMulXScrW r L ≤ fqMulScrW r L := by rw [hScrW]
  have h_r1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
  have h_2r1 : (2 * r + 1) * (r * L) = 2 * r * (r * L) + r * L := by ring
  have h_3r1 : (3 * r + 1) * (r * L) = 3 * r * (r * L) + r * L := by ring
  have hR_le : r * L ≤ r * (r * L) := Nat.le_mul_of_pos_left (r * L) hr
  have h1_le_3 : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  have h2_le_3 : (2 * r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  intro op hop
  simp only [fqMulComp, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range, List.mem_append] at hop
  rcases hop with ⟨k, hk, (h1 | h2) | h3⟩
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have hk1 : k * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show k * (r * L) + r * L = (k + 1) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulXOps_wires (K := K) (L := L) negF hN hr
      (fun i hi => hmem (k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + (r + 1) * (r * L) + k * (r * L) + i = scr + ((r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le) op h1
  · have har : (r - 1 - k) * L + L ≤ r * L := by rw [show (r - 1 - k) * L + L = ((r - 1 - k) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqScalarMulOps_wires (K := K) (L := L) hN1
      (fun i hi => by rw [show aOff + (r - 1 - k) * L + i = aOff + ((r - 1 - k) * L + i) by omega]; exact ha _ (by omega))
      hb
      (fun i hi => by
        rw [show scr + (2 * r + 1) * (r * L) + k * (r * L) + i = scr + ((2 * r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((2 * r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun j hj => hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le j (by rw [hXscrW]; omega)) op h2
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have h_k1 : (k + 1) * (r * L) = k * (r * L) + r * L := by ring
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hak1 : (k + 1) * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show (k + 1) * (r * L) + r * L = (k + 2) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqAddOps_wires (K := K) (L := L) hN1
      (fun i hi => by
        rw [show scr + (r + 1) * (r * L) + k * (r * L) + i = scr + ((r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + (2 * r + 1) * (r * L) + k * (r * L) + i = scr + ((2 * r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((2 * r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => hmem ((k + 1) * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun j hj => hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le j (by rw [hXscrW]; dsimp [modMulScrW] at *; omega)) op h3

lemma fqMulOps_valid {W N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulScrW r L ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ dst) :
    ∀ op ∈ fqMulOps (List.range N) negF r aOff bOff dst scr K L, ValidOp W op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hacc : scr + r * (r * L) + r * L ≤ scr + fqMulScrW r L := by
    have : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
    have h1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
    dsimp [fqMulScrW]; omega
  intro op hop; simp only [fqMulOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulComp_valid negF hN hL hr ha hb hscr has hbs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact fqMulComp_valid negF hN hL hr ha hb hscr has hbs op h3

lemma fqMulOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqMulScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulOps (List.range N) negF r aOff bOff dst scr K L, opAllWires P op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hacc : r * (r * L) + r * L ≤ fqMulScrW r L := by
    have : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
    have h1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
    dsimp [fqMulScrW]; omega
  intro op hop; simp only [fqMulOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulComp_wires negF hN hr ha hb hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + r * (r * L) + i = scr + (r * (r * L) + i) by omega]; exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqMulComp_wires negF hN hr ha hb hscr op h3

def negFList (D : FieldData) : List ℕ :=
  (List.range D.r).map fun j => (D.p - (D.f.coeff j).val) % D.p

lemma negFList_lt (D : FieldData) (j : ℕ) (hj : j < D.r) :
    (negFList D)[j]?.getD 0 < D.p := by
  simp only [negFList, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ D.hp.pos

lemma negFList_val (D : FieldData) (j : ℕ) (hj : j < D.r) :
    (negFList D)[j]?.getD 0 = (D.p - (D.f.coeff j).val) % D.p := by
  simp [negFList, hj]

def hornerRec (D : FieldData) (u v : ℕ → ℕ) : ℕ → D.Fq
  | 0 => 0
  | k + 1 => hornerRec D u v k * AdjoinRoot.root D.f + ((u (D.r - 1 - k) : ℕ) : D.Fq) * polyEvalFq D v

lemma hornerRec_eq (D : FieldData) (u v : ℕ → ℕ) :
    ∀ k ≤ D.r, hornerRec D u v k =
      (∑ i ∈ Finset.range k, ((u (D.r - k + i) : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ i) * polyEvalFq D v := by
  intro k hk
  induction k with
  | zero => simp [hornerRec]
  | succ k ih =>
    have ih' := ih (Nat.le_of_lt hk)
    rw [hornerRec, ih', Finset.sum_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ', add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show D.r - (k + 1) + (i + 1) = D.r - k + i by omega, pow_succ']
      ring
    · simp [show D.r - (k + 1) = D.r - 1 - k by omega]

lemma hornerRec_full (D : FieldData) (u v : ℕ → ℕ) :
    hornerRec D u v D.r = polyEvalFq D u * polyEvalFq D v := by
  have := hornerRec_eq D u v D.r le_rfl
  simpa [polyEvalFq] using this

lemma fqMulOps_eval (D : FieldData) {W N aOff bOff dst scr K L : ℕ}
    (hN : max (D.r * L) (max D.r L) ≤ N) (hL : 1 ≤ L)
    (ha : aOff + D.r * L ≤ W) (hb : bOff + D.r * L ≤ W) (hd : dst + D.r * L ≤ W) (hscr : scr + fqMulScrW D.r L ≤ W)
    (had : aOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ aOff)
    (has : aOff + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ aOff)
    (hbd : bOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ bOff)
    (hbs : bOff + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ bOff)
    (hds : dst + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ dst)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) (u v : ℕ → ℕ)
    (hu : ∀ j < D.r, u j < D.p) (hv : ∀ j < D.r, v j < D.p)
    (s : ℕ → Bool)
    (ha_val : ∀ j < D.r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < D.r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < fqMulScrW D.r L, s (scr + k) = false) :
    let st := evalOps (fqMulOps (List.range N) (negFList D) D.r aOff bOff dst scr K L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + D.r * L) → st k = s k) ∧
    ∃ w : ℕ → ℕ, (∀ j < D.r, w j < D.p) ∧
      polyEvalFq D w = polyEvalFq D u * polyEvalFq D v ∧
      ∀ j < D.r, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) ((w j).testBit i) := by
  have hr : 1 ≤ D.r := D.hr
  have hM1 : 1 ≤ D.p := D.hp.pos
  have hN1 : max D.r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : D.r ≤ N := le_trans (le_max_left _ _) hN1
  have hNR : D.r * L ≤ N := le_trans (le_max_left _ _) hN
  let outP := fun k => dst ≤ k ∧ k < dst + D.r * L
  have hcompV : ∀ op ∈ fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L, ValidOp W op :=
    fqMulComp_valid (negFList D) hN hL hr ha hb hscr has hbs
  have hcompW : ∀ op ∈ fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    fqMulComp_wires (negFList D) hN hr (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega)
      (fun k hk => by dsimp [outP]; omega)
  let stepFn (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
    fun j => ((((if j = 0 then 0 else w (j - 1)) + w (D.r - 1) * (negFList D)[j]?.getD 0) % D.p +
      (u (D.r - 1 - k) * v j) % D.p) % D.p)
  let wSeq : ℕ → (ℕ → ℕ) := Nat.rec (fun _ => 0) stepFn
  have hw_lt : ∀ m, ∀ j < D.r, wSeq m j < D.p := fun m j hj => by
    cases m with
    | zero => exact hM1
    | succ m => exact Nat.mod_lt _ D.hp.pos
  have hw_poly : ∀ m ≤ D.r, polyEvalFq D (wSeq m) = hornerRec D u v m := fun m hm => by
    induction m with
    | zero => simp [wSeq, polyEvalFq_zero, hornerRec]
    | succ m ih =>
      rw [hornerRec, ← ih (Nat.le_of_lt hm)]
      change polyEvalFq D (stepFn m (wSeq m)) = _
      have heq1 : polyEvalFq D (stepFn m (wSeq m)) =
          polyEvalFq D (fun j => ((if j = 0 then 0 else wSeq m (j - 1)) + wSeq m (D.r - 1) * (negFList D)[j]?.getD 0) % D.p) +
          polyEvalFq D (fun j => (u (D.r - 1 - m) * v j) % D.p) := by
        rw [polyEvalFq_add]
      rw [heq1]
      congr 1
      · rw [polyEvalFq_mulX]; apply polyEvalFq_congr; intro j hj; rw [negFList_val D j hj]
      · rw [polyEvalFq_smul]
  have hScrW_eq : fqMulScrW D.r L = (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L := rfl
  have hXscrW_eq : fqMulXScrW D.r L = 3 * (D.r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have h1_le_3 : (D.r + 1) * (D.r * L) ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
  have h2_le_3 : (2 * D.r + 1) * (D.r * L) ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
  have hR1_eq : (D.r + 1) * (D.r * L) = D.r * (D.r * L) + D.r * L := by ring
  have hR_le : D.r * L ≤ D.r * (D.r * L) := Nat.le_mul_of_pos_left (D.r * L) hr
  have hinv : ∀ m ≤ D.r,
      let st := evalOps ((List.range m).flatMap fun k =>
        fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s
      (∀ k, k < scr ∨ scr + fqMulScrW D.r L ≤ k → st k = s k) ∧
      (∀ j < D.r, ∀ i < L, st (scr + m * (D.r * L) + j * L + i) = (wSeq m j).testBit i) ∧
      (∀ t, m * (D.r * L) + D.r * L ≤ t → t < (D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (D.r + 1) * (D.r * L) + m * (D.r * L) ≤ t → t < (2 * D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (2 * D.r + 1) * (D.r * L) + m * (D.r * L) ≤ t → t < (3 * D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (3 * D.r + 1) * (D.r * L) ≤ t → t < fqMulScrW D.r L → st (scr + t) = false) := by
    intro m hm; induction m with
    | zero =>
      refine ⟨fun k _ => rfl, fun j hj i hi => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp [wSeq]
        rw [show scr + j * L + i = scr + (j * L + i) by omega, hscr_zero]
        rw [hScrW_eq]; omega
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t ht2
    | succ m ih =>
      obtain ⟨ih_out, ih_acc, ih_a, ih_s, ih_t, ih_sub⟩ := ih (Nat.le_of_lt hm)
      obtain ⟨st0, hst0_def⟩ : ∃ st0, evalOps ((List.range m).flatMap fun k =>
        fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s = st0 := ⟨_, rfl⟩
      rw [hst0_def] at ih_out ih_acc ih_a ih_s ih_t ih_sub
      have hm1_eq : (m + 1) * (D.r * L) = m * (D.r * L) + D.r * L := by ring
      have hm_s1_eq : (D.r + 1) * (D.r * L) + (m + 1) * (D.r * L) =
          (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L := by ring
      have hm_t1_eq : (2 * D.r + 1) * (D.r * L) + (m + 1) * (D.r * L) =
          (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L := by ring
      have hm_mul : m * (D.r * L) + D.r * L ≤ (D.r + 1) * (D.r * L) := by
        calc m * (D.r * L) + D.r * L = (m + 1) * (D.r * L) := by ring
             _ ≤ (D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hm_s : (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L ≤ (2 * D.r + 1) * (D.r * L) := by
        calc (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L = (D.r + 1 + (m + 1)) * (D.r * L) := by ring
             _ ≤ (2 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hm_t : (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L ≤ (3 * D.r + 1) * (D.r * L) := by
        calc (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L = (2 * D.r + 1 + (m + 1)) * (D.r * L) := by ring
             _ ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hscr_le : scr + (3 * D.r + 1) * (D.r * L) ≤ W := by
        have hscr' := hscr; rw [hScrW_eq] at hscr'; omega
      have hsub_x_w : scr + (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L ≤ W := by
        have := hscr; rw [hScrW_eq] at this; omega
      have hsub_mul_w : scr + (3 * D.r + 1) * (D.r * L) + modMulScrW L ≤ W := by
        have := hscr; rw [hScrW_eq, hXscrW_eq] at this; omega
      have hsub_add_w : scr + (3 * D.r + 1) * (D.r * L) + (5 * L + 2) ≤ W := by
        have := hscr; rw [hScrW_eq, hXscrW_eq] at this; omega
      have hstep1 := fqMulXOps_eval (W := W) (negFList D)
        (xOff := scr + m * (D.r * L)) (dst := scr + (D.r + 1) * (D.r * L) + m * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN hL hr (by omega) (by omega) hsub_x_w
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK (fun j hj => negFList_lt D j hj) (wSeq m) (hw_lt m) st0
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_acc j hj i hi)
        (fun k hk => by rw [show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]; exact ih_sub _ (by omega) (by rw [hScrW_eq]; omega))
      obtain ⟨st1, hst1_def⟩ : ∃ st1, evalOps (fqMulXOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st0 = st1 := ⟨_, rfl⟩
      rw [hst1_def] at hstep1
      have ha_m : (D.r - 1 - m) * L + L ≤ D.r * L := by
        rw [show (D.r - 1 - m) * L + L = ((D.r - 1 - m) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
      have hstep2 := fqScalarMulOps_eval (W := W)
        (cOff := aOff + (D.r - 1 - m) * L) (bOff := bOff)
        (dst := scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN1 hL (by omega) hb (by omega) hsub_mul_w
        (by rcases has with h | h
            · left; omega
            · right; rw [hScrW_eq, hXscrW_eq] at h; omega)
        (by rcases has with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (Or.inl (by omega)) hM1 hML hK (u (D.r - 1 - m)) (hu _ (by omega)) v hv st1
        (fun i hi => by
          rw [hstep1.1 _ (by omega),
            ih_out _ (by rcases has with h | h <;> first | (left; omega) | (right; rw [hScrW_eq] at h; omega))]
          exact ha_val _ (by omega) i hi)
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep1.1 _ (by intro h1; rcases hbs with h | h; omega; rw [hScrW_eq, hXscrW_eq] at h; omega),
            ih_out _ (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq] at h; omega))]
          exact hb_val j hj i hi)
        (fun k hk => by
          rw [hstep1.1 _ (by omega), show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]
          exact ih_sub _ (by omega) (by rw [hScrW_eq, hXscrW_eq]; omega))
      obtain ⟨st2, hst2_def⟩ : ∃ st2, evalOps (fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - m) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st1 = st2 := ⟨_, rfl⟩
      rw [hst2_def] at hstep2
      have hm1_acc : (m + 1) * (D.r * L) + D.r * L ≤ (D.r + 1) * (D.r * L) := by
        rw [show (m + 1) * (D.r * L) + D.r * L = (m + 2) * (D.r * L) by ring]; exact Nat.mul_le_mul_right (D.r * L) (by omega)
      let dShift := fun j => ((if j = 0 then 0 else wSeq m (j - 1)) + wSeq m (D.r - 1) * (negFList D)[j]?.getD 0) % D.p
      let dTerm := fun j => (u (D.r - 1 - m) * v j) % D.p
      have hstep3 := fqAddOps_eval (W := W)
        (aOff := scr + (D.r + 1) * (D.r * L) + m * (D.r * L))
        (bOff := scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L))
        (dst := scr + (m + 1) * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN1 hL (by omega) (by omega) (by omega) hsub_add_w
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK dShift dTerm (fun j _ => Nat.mod_lt _ D.hp.pos) (fun j _ => Nat.mod_lt _ D.hp.pos) st2
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep2.1 _ (by omega), hstep1.2 j hj i hi,
            show scr + (D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i = scr + ((D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i) by omega,
            ih_s _ (by omega) (by omega), Bool.false_xor])
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep2.2 j hj i hi,
            show scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i = scr + ((2 * D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i) by omega,
            hstep1.1 _ (by omega), ih_t _ (by omega) (by omega), Bool.false_xor])
        (fun k hk => by
          rw [hstep2.1 _ (by omega), hstep1.1 _ (by omega),
            show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]
          exact ih_sub _ (by omega) (by rw [hScrW_eq, hXscrW_eq]; omega))
      obtain ⟨st3, hst3_def⟩ : ∃ st3, evalOps (fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st2 = st3 := ⟨_, rfl⟩
      rw [hst3_def] at hstep3
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append, hst0_def,
        evalOps_append, evalOps_append, hst1_def, hst2_def, hst3_def]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · rw [hstep3.1 k (by omega), hstep2.1 k (by omega), hstep1.1 k (by omega), ih_out k hk]
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
            _ = (j + 1) * L := by ring
            _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        rw [hstep3.2 j hj i hi, show scr + (m + 1) * (D.r * L) + j * L + i = scr + ((m + 1) * (D.r * L) + j * L + i) by omega,
          hstep2.1 _ (by omega), hstep1.1 _ (by omega), ih_a _ (by omega) (by omega), Bool.false_xor]
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_a t (by omega) ht2
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_s t (by omega) ht2
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_t t (by omega) ht2
      · rw [hScrW_eq, hXscrW_eq] at ht2
        rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_sub t ht1 ht2
  have hcomp_eval := hinv D.r le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range D.r).flatMap fun k =>
      fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
      fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
      fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s := by
    rw [← hsc_def, fqMulComp, rangeFuel_eq_range hNr]
  have hrl_le : D.r * (D.r * L) + D.r * L ≤ (3 * D.r + 1) * (D.r * L) := by
    calc D.r * (D.r * L) + D.r * L = (D.r + 1) * (D.r * L) := by ring
         _ ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right _ (by omega)
  have hcopy_disj : scr + D.r * (D.r * L) + D.r * L ≤ dst ∨ dst + D.r * L ≤ scr + D.r * (D.r * L) := by
    rcases hds with h | h
    · right; omega
    · left; rw [hScrW_eq] at h; omega
  have hb := evalOps_bennett_at outP (fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L)
    (cnotCopyOps (List.range N) (scr + D.r * (D.r * L)) dst (D.r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hcopy_disj sc k, if_neg hk])
  refine ⟨fun k hk => ?_, wSeq D.r, hw_lt D.r, ?_, fun j hj i hi => ?_⟩
  · dsimp only [fqMulOps]; exact hb.1 k hk
  · rw [hw_poly D.r le_rfl, hornerRec_full]
  · have hj1 : j * L + i < D.r * L := by
      calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
           _ = (j + 1) * L := by ring
           _ ≤ D.r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqMulOps]
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hcopy_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega, hsc_eq,
      hcomp_eval.1 _ (by rcases hds with h | h <;> [left; right] <;> omega)]
    simpa [Nat.add_assoc] using congrArg (xor (s (dst + j * L + i))) (hcomp_eval.2.1 j hj i hi)

lemma fqPowComp_valid {W N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hscr : scr + fqPowScrW expBits.length r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ xOff) :
    ∀ op ∈ fqPowComp (List.range N) negF expBits r xOff scr K L, ValidOp W op := by
  have hN1 : max (r * L) (max r L) ≤ N := max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hR_pos : 0 < r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (r * L) = (expBits.length + 1) * (r * L) + (expBits.length + 1) * (r * L) := by ring
  have he1 : (expBits.length + 1) * (r * L) ≤ 2 * (expBits.length + 1) * (r * L) := by rw [h2e_eq]; omega
  have he_pos : r * L ≤ (expBits.length + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  rw [hPowW] at hscr hxs
  intro op hop
  simp only [fqPowComp, rangeFuel_eq_range hNE, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_range] at hop
  rcases hop with ((h1 | rfl) | ⟨t, ht, h3 | h4⟩)
  · exact cnotCopyOps_valid hNR hx (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega) op h1
  · exact Or.inl ⟨rfl, by dsimp [opX]; omega⟩
  · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulOps_valid (K := K) (L := L) negF hN1 hL hr (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h3
  · split_ifs at h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have hm_mul : (t + 1) * (r * L) = t * (r * L) + r * L := by ring
      exact fqMulOps_valid (K := K) (L := L) negF hN1 hL hr (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have hm_mul : (t + 1) * (r * L) = t * (r * L) + r * L := by ring
      exact cnotCopyOps_valid hNR (by omega) (by omega) (Or.inl (by omega)) op h4

lemma fqPowComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hscr : ∀ k < fqPowScrW expBits.length r L, P (scr + k)) :
    ∀ op ∈ fqPowComp (List.range N) negF expBits r xOff scr K L, opAllWires P op := by
  have hN1 : max (r * L) (max r L) ≤ N := max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hmem : ∀ off len, off + len ≤ fqPowScrW expBits.length r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hR_pos : 0 < r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (r * L) = (expBits.length + 1) * (r * L) + (expBits.length + 1) * (r * L) := by ring
  have he1 : (expBits.length + 1) * (r * L) ≤ 2 * (expBits.length + 1) * (r * L) := by rw [h2e_eq]; omega
  have he_pos : r * L ≤ (expBits.length + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  have hsub_le : 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L ≤ fqPowScrW expBits.length r L := by rw [hPowW]
  intro op hop
  simp only [fqPowComp, rangeFuel_eq_range hNE, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_range] at hop
  rcases hop with ((h1 | rfl) | ⟨t, ht, h3 | h4⟩)
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨hx i hi, hmem 0 (r * L) (by rw [hPowW]; omega) i hi⟩) op h1
  · exact Or.inl ⟨rfl, hmem ((expBits.length + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) 0 hR_pos⟩
  · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulOps_wires (K := K) (L := L) negF hN1 hr (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega))
      (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega)) (hmem ((t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega))
      (hmem (2 * (expBits.length + 1) * (r * L)) (fqMulScrW r L) hsub_le) op h3
  · split_ifs at h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      exact fqMulOps_wires (K := K) (L := L) negF hN1 hr
        (fun i hi => by
          rw [show scr + (expBits.length + 1) * (r * L) + t * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + t * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + t * (r * L)) (r * L) (by rw [hPowW]; omega) i hi)
        (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega))
        (fun i hi => by
          rw [show scr + (expBits.length + 1) * (r * L) + (t + 1) * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) i hi)
        (hmem (2 * (expBits.length + 1) * (r * L)) (fqMulScrW r L) hsub_le) op h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      exact cnotCopyOps_wires hNR (fun i hi =>
        ⟨by
          rw [show scr + (expBits.length + 1) * (r * L) + t * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + t * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + t * (r * L)) (r * L) (by rw [hPowW]; omega) i hi,
        by
          rw [show scr + (expBits.length + 1) * (r * L) + (t + 1) * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) i hi⟩) op h4

lemma fqPowOps_valid {W N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqPowScrW expBits.length r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ dst) :
    ∀ op ∈ fqPowOps (List.range N) negF expBits r xOff dst scr K L, ValidOp W op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hres_eq : (expBits.length + 1 + expBits.length) * (r * L) + r * L = 2 * (expBits.length + 1) * (r * L) := by ring
  have hres : scr + (expBits.length + 1 + expBits.length) * (r * L) + r * L ≤ scr + fqPowScrW expBits.length r L := by
    rw [hPowW]; omega
  intro op hop; simp only [fqPowOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqPowComp_valid negF expBits hN hL hr hx hscr hxs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd (by rcases hds with h | h <;> [right; left] <;> rw [hPowW] at * <;> omega) op h2
  · exact fqPowComp_valid negF expBits hN hL hr hx hscr hxs op h3

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

lemma decodeBits_take_succ (bs : List Bool) (t : ℕ) (ht : t < bs.length) :
    decodeBits (bs.take (t + 1)) = decodeBits (bs.take t) + (if bs[t]?.getD false then 2 ^ t else 0) := by
  induction bs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => cases b <;> simp [decodeBits]
    | succ t =>
      simp only [List.take_succ_cons, decodeBits, List.length_cons, List.getElem?_cons_succ] at ht ⊢
      rw [ih t (by omega), Nat.pow_succ']
      by_cases hbt : bs[t]?.getD false = true <;> simp [hbt] <;> ring

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring

lemma fqPowOps_eval (D : FieldData) (expBits : List Bool) {W N xOff dst scr K L : ℕ}
    (hN : max (D.r * L) (max (max D.r L) expBits.length) ≤ N) (hL : 1 ≤ L)
    (hx : xOff + D.r * L ≤ W) (hd : dst + D.r * L ≤ W) (hscr : scr + fqPowScrW expBits.length D.r L ≤ W)
    (hxd : xOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ xOff)
    (hxs : xOff + D.r * L ≤ scr ∨ scr + fqPowScrW expBits.length D.r L ≤ xOff)
    (hds : dst + D.r * L ≤ scr ∨ scr + fqPowScrW expBits.length D.r L ≤ dst)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) (u : ℕ → ℕ)
    (hu : ∀ j < D.r, u j < D.p) (s : ℕ → Bool)
    (hx_val : ∀ j < D.r, ∀ i < L, s (xOff + j * L + i) = (u j).testBit i)
    (hscr_zero : ∀ k < fqPowScrW expBits.length D.r L, s (scr + k) = false) :
    let st := evalOps (fqPowOps (List.range N) (negFList D) expBits D.r xOff dst scr K L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + D.r * L) → st k = s k) ∧
    ∃ w : ℕ → ℕ, (∀ j < D.r, w j < D.p) ∧
      polyEvalFq D w = (polyEvalFq D u) ^ (decodeBits expBits) ∧
      ∀ j < D.r, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) ((w j).testBit i) := by
  have hr : 1 ≤ D.r := D.hr
  have hN1 : max (D.r * L) (max D.r L) ≤ N :=
    max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : D.r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  let outP := fun k => dst ≤ k ∧ k < dst + D.r * L
  have hR_pos : 0 < D.r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length D.r L = 2 * (expBits.length + 1) * (D.r * L) + fqMulScrW D.r L := rfl
  have hMulW : fqMulScrW D.r L = (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L := rfl
  have hMul_ge : D.r * L ≤ fqMulScrW D.r L := by
    rw [hMulW]
    have : D.r * L ≤ (3 * D.r + 1) * (D.r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (D.r * L) =
      (expBits.length + 1) * (D.r * L) + (expBits.length + 1) * (D.r * L) := by ring
  have he1 : (expBits.length + 1) * (D.r * L) ≤ 2 * (expBits.length + 1) * (D.r * L) := by rw [h2e_eq]; omega
  have he_pos : D.r * L ≤ (expBits.length + 1) * (D.r * L) := Nat.le_mul_of_pos_left _ (by omega)
  have hcompV : ∀ op ∈ fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L, ValidOp W op :=
    fqPowComp_valid (negFList D) expBits hN hL hr hx hscr hxs
  have hcompW : ∀ op ∈ fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L,
      opAllWires (fun k => ¬ outP k) op :=
    fqPowComp_wires (negFList D) expBits hN hL hr (fun i hi => by dsimp [outP]; omega)
      (fun k hk => by dsimp [outP]; omega)
  rw [hPowW] at hscr hxs hds hscr_zero
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (cnotCopyOps (List.range N) xOff scr (D.r * L)) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + D.r * L then xor (s k) (s (xOff + (k - scr))) else s k := by
    rw [← hs1_def]
    exact cnotCopyOps_eval hNR (by rcases hxs with h | h <;> [left; right] <;> omega) s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opX (scr + (expBits.length + 1) * (D.r * L))) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k = if k = scr + (expBits.length + 1) * (D.r * L) then !(s1 (scr + (expBits.length + 1) * (D.r * L))) else s1 k := fun k => by
    rw [← hs2_def]; simp [evalOp, Function.update_apply]
  have hinv : ∀ t ≤ expBits.length,
      let st := evalOps ((List.range t).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2
      (∀ k, k < scr ∨ scr + fqPowScrW expBits.length D.r L ≤ k → st k = s k) ∧
      (∃ sq : ℕ → ℕ, (∀ j < D.r, sq j < D.p) ∧ polyEvalFq D sq = (polyEvalFq D u) ^ (2 ^ t) ∧
        ∀ j < D.r, ∀ i < L, st (scr + t * (D.r * L) + j * L + i) = (sq j).testBit i) ∧
      (∃ rv : ℕ → ℕ, (∀ j < D.r, rv j < D.p) ∧ polyEvalFq D rv = (polyEvalFq D u) ^ (decodeBits (expBits.take t)) ∧
        ∀ j < D.r, ∀ i < L, st (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + j * L + i) = (rv j).testBit i) ∧
      (∀ k, t * (D.r * L) + D.r * L ≤ k → k < (expBits.length + 1) * (D.r * L) → st (scr + k) = false) ∧
      (∀ k, (expBits.length + 1) * (D.r * L) + t * (D.r * L) + D.r * L ≤ k → k < fqPowScrW expBits.length D.r L → st (scr + k) = false) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun k hk => ?_, ⟨u, hu, by simp, fun j hj i hi => ?_⟩,
        ⟨fun j => if j = 0 then 1 else 0, fun j hj => by by_cases hj0 : j = 0 <;> simp [hj0, D.hp.one_lt, D.hp.pos],
          by simp [decodeBits, polyEvalFq_one], fun j hj i hi => ?_⟩,
        fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hPowW] at hk
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero]
        rw [hs2, if_neg (by omega), hs1, if_pos (by omega),
          show scr + j * L + i - scr = j * L + i by omega,
          show scr + j * L + i = scr + (j * L + i) by omega,
          hscr_zero _ (by omega), Bool.false_xor]
        simpa [Nat.add_assoc] using hx_val j hj i hi
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero]
        by_cases hj0 : j = 0 ∧ i = 0
        · rcases hj0 with ⟨rfl, rfl⟩
          simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte, Nat.testBit_zero, Nat.one_mod, Nat.mod_self]
          rw [hs2, if_pos rfl, hs1, if_neg (by omega), hscr_zero _ (by omega)]
          rfl
        · have hji_pos : 0 < j * L + i := by
            by_cases hjz : j = 0
            · subst hjz; omega
            · have := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hjz); omega
          rw [hs2, if_neg (by omega), hs1, if_neg (by omega),
            show scr + (expBits.length + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + j * L + i) by omega,
            hscr_zero _ (by omega)]
          cases j with
          | zero =>
            simp only [↓reduceIte]
            have hi0 : i ≠ 0 := fun h => hj0 ⟨rfl, h⟩
            simp [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hi0)]
          | succ j' => simp
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact hscr_zero k (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hPowW] at hk2
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact hscr_zero k hk2
    | succ t ih =>
      obtain ⟨ih_out, ⟨sq, hsq_lt, hsq_poly, ih_sq⟩, ⟨rv, hrv_lt, hrv_poly, ih_rv⟩, ih_hi1, ih_hi2⟩ := ih (Nat.le_of_lt ht)
      obtain ⟨st0, hst0_def⟩ : ∃ st0, evalOps ((List.range t).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2 = st0 := ⟨_, rfl⟩
      rw [hst0_def] at ih_out ih_sq ih_rv ih_hi1 ih_hi2
      have hm_mul : (t + 1) * (D.r * L) = t * (D.r * L) + D.r * L := by ring
      have ht1 : t * (D.r * L) + D.r * L ≤ (expBits.length + 1) * (D.r * L) := by
        calc t * (D.r * L) + D.r * L = (t + 1) * (D.r * L) := by ring
             _ ≤ (expBits.length + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have ht2 : (t + 1) * (D.r * L) + D.r * L ≤ (expBits.length + 1) * (D.r * L) := by
        calc (t + 1) * (D.r * L) + D.r * L = (t + 2) * (D.r * L) := by ring
             _ ≤ (expBits.length + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hsub_le : scr + 2 * (expBits.length + 1) * (D.r * L) + fqMulScrW D.r L ≤ W := by omega
      have hmul1 := fqMulOps_eval D (W := W) (aOff := scr + t * (D.r * L)) (bOff := scr + t * (D.r * L))
        (dst := scr + (t + 1) * (D.r * L)) (scr := scr + 2 * (expBits.length + 1) * (D.r * L)) hN1 hL
        (by omega) (by omega) (by omega) hsub_le
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hML hK sq sq hsq_lt hsq_lt st0
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_sq j hj i hi)
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_sq j hj i hi)
        (fun k hk => by
          rw [show scr + 2 * (expBits.length + 1) * (D.r * L) + k = scr + (2 * (expBits.length + 1) * (D.r * L) + k) by omega]
          exact ih_hi2 _ (by omega) (by rw [hPowW]; omega))
      obtain ⟨st1, hst1_def⟩ : ∃ st1, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + t * (D.r * L)) (scr + t * (D.r * L)) (scr + (t + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L) st0 = st1 := ⟨_, rfl⟩
      rw [hst1_def] at hmul1
      rcases hmul1 with ⟨hst1_out, sq', hsq'_lt, hsq'_poly, hst1_in⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append, hst0_def,
        evalOps_append, hst1_def]
      by_cases hbit : expBits[t]?.getD false = true
      · rw [if_pos hbit]
        have hmul2 := fqMulOps_eval D (W := W)
          (aOff := scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L))
          (bOff := scr + t * (D.r * L))
          (dst := scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L))
          (scr := scr + 2 * (expBits.length + 1) * (D.r * L)) hN1 hL
          (by omega) (by omega) (by omega) hsub_le
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          hML hK rv sq hrv_lt hsq_lt st1
          (fun j hj i hi => by
            have hj1 : j * L + i < D.r * L := by
              calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                   _ = (j + 1) * L := by ring
                   _ ≤ D.r * L := Nat.mul_le_mul_right L hj
            rw [hst1_out _ (by omega)]; simpa [Nat.add_assoc] using ih_rv j hj i hi)
          (fun j hj i hi => by
            have hj1 : j * L + i < D.r * L := by
              calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                   _ = (j + 1) * L := by ring
                   _ ≤ D.r * L := Nat.mul_le_mul_right L hj
            rw [hst1_out _ (by omega)]; simpa [Nat.add_assoc] using ih_sq j hj i hi)
          (fun k hk => by
            rw [hst1_out _ (by omega), show scr + 2 * (expBits.length + 1) * (D.r * L) + k = scr + (2 * (expBits.length + 1) * (D.r * L) + k) by omega]
            exact ih_hi2 _ (by omega) (by rw [hPowW]; omega))
        obtain ⟨st2, hst2_def⟩ : ∃ st2, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L)) (scr + t * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L) st1 = st2 := ⟨_, rfl⟩
        rw [hst2_def] at hmul2
        rw [hst2_def]
        rcases hmul2 with ⟨hst2_out, rv', hrv'_lt, hrv'_poly, hst2_in⟩
        refine ⟨fun k hk => by rw [hPowW] at hk; rw [hst2_out k (by omega), hst1_out k (by omega), ih_out k (by rw [hPowW]; omega)],
          ⟨sq', hsq'_lt, by rw [hsq'_poly, hsq_poly, Nat.pow_succ', pow_mul]; ring, fun j hj i hi => ?_⟩,
          ⟨rv', hrv'_lt, by rw [hrv'_poly, hrv_poly, hsq_poly, decodeBits_take_succ expBits t ht, if_pos hbit, pow_add], fun j hj i hi => ?_⟩,
          fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hst2_out _ (by omega),
            hst1_in j hj i hi, show scr + (t + 1) * (D.r * L) + j * L + i = scr + ((t + 1) * (D.r * L) + j * L + i) by omega,
            ih_hi1 _ (by omega) (by omega), Bool.false_xor]
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hst2_in j hj i hi, show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) by omega,
            hst1_out _ (by omega), ih_hi2 _ (by omega) (by rw [hPowW]; omega), Bool.false_xor]
        · rw [hst2_out _ (by omega), hst1_out _ (by omega)]; exact ih_hi1 k (by omega) hk2
        · rw [hst2_out _ (by omega), hst1_out _ (by omega)]; exact ih_hi2 k (by omega) hk2
      · rw [if_neg hbit]
        have hdisj_c : scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + D.r * L ≤ scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) ∨
            scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + D.r * L ≤ scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) := Or.inl (by omega)
        have hc := cnotCopyOps_eval hNR hdisj_c st1
        refine ⟨fun k hk => by rw [hPowW] at hk; rw [hc k, if_neg (by omega), hst1_out k (by omega), ih_out k (by rw [hPowW]; omega)],
          ⟨sq', hsq'_lt, by rw [hsq'_poly, hsq_poly, Nat.pow_succ', pow_mul]; ring, fun j hj i hi => ?_⟩,
          ⟨rv, hrv_lt, by rw [hrv_poly, decodeBits_take_succ expBits t ht, if_neg hbit, add_zero], fun j hj i hi => ?_⟩,
          fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hc _, if_neg (by omega),
            hst1_in j hj i hi, show scr + (t + 1) * (D.r * L) + j * L + i = scr + ((t + 1) * (D.r * L) + j * L + i) by omega,
            ih_hi1 _ (by omega) (by omega), Bool.false_xor]
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hc _, if_pos (by omega),
            show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i - (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L)) = j * L + i by omega]
          have hzero : st1 (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) = false := by
            rw [hst1_out _ (by omega), show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) by omega]
            exact ih_hi2 _ (by omega) (by rw [hPowW]; omega)
          have hprev : st1 (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + (j * L + i)) = (rv j).testBit i := by
            rw [hst1_out _ (by omega)]
            simpa [Nat.add_assoc] using ih_rv j hj i hi
          rw [hzero, hprev, Bool.false_xor]
        · rw [hc _, if_neg (by omega), hst1_out _ (by omega)]; exact ih_hi1 k (by omega) hk2
        · rw [hc _, if_neg (by omega), hst1_out _ (by omega)]; exact ih_hi2 k (by omega) hk2
  have hcomp_eval := hinv expBits.length le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range expBits.length).flatMap fun m =>
      fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
      (if expBits[m]?.getD false then
        fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
       else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2 := by
    rw [← hsc_def, fqPowComp, rangeFuel_eq_range hNE, evalOps_append, evalOps_append, evalOps_cons, evalOps_nil,
      hs1_def, hs2_def]
  have hres_end : (expBits.length + 1 + expBits.length) * (D.r * L) + D.r * L = 2 * (expBits.length + 1) * (D.r * L) := by ring
  have hres_add : (expBits.length + 1 + expBits.length) * (D.r * L) = (expBits.length + 1) * (D.r * L) + expBits.length * (D.r * L) := by ring
  have hres_disj : scr + (expBits.length + 1 + expBits.length) * (D.r * L) + D.r * L ≤ dst ∨
      dst + D.r * L ≤ scr + (expBits.length + 1 + expBits.length) * (D.r * L) := by
    rcases hds with h | h <;> [right; left] <;> omega
  have hb := evalOps_bennett_at outP (fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L)
    (cnotCopyOps (List.range N) (scr + (expBits.length + 1 + expBits.length) * (D.r * L)) dst (D.r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hres_disj sc k, if_neg hk])
  rcases hcomp_eval with ⟨hcomp_out, _, ⟨rv, hrv_lt, hrv_poly, hcomp_rv⟩, _⟩
  rw [List.take_length] at hrv_poly
  refine ⟨fun k hk => ?_, rv, hrv_lt, hrv_poly, fun j hj i hi => ?_⟩
  · dsimp only [fqPowOps]; exact hb.1 k hk
  · have hj1 : j * L + i < D.r * L := by
      calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
           _ = (j + 1) * L := by ring
           _ ≤ D.r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqPowOps]
    have hdst_out : dst + j * L + i < scr ∨ scr + fqPowScrW expBits.length D.r L ≤ dst + j * L + i := by
      rw [hPowW]; rcases hds with h | h <;> [left; right] <;> omega
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hres_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega, hsc_eq, hcomp_out _ hdst_out]
    have hcomp_rv' : evalOps ((List.range expBits.length).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2
        (scr + (expBits.length + 1 + expBits.length) * (D.r * L) + (j * L + i)) = (rv j).testBit i := by
      rw [hres_add]
      simpa [Nat.add_assoc] using hcomp_rv j hj i hi
    exact congrArg (xor (s (dst + j * L + i))) hcomp_rv'

/-! ### Section 3B: `encClassOps` circuit and verification -/

def encInW (r dW : ℕ) : ℕ := 4 * r * dW

def encOutW (r labW : ℕ) : ℕ := 1 + 4 * ((r + 1) * labW)

def encOutStart (r dW labW : ℕ) : ℕ := max (encInW r dW) (encOutW r labW)

def encScrStart (r dW labW : ℕ) : ℕ := encOutStart r dW labW + encOutW r labW

def encTotalW (E r dW labW : ℕ) : ℕ :=
  encScrStart r dW labW + 15 * (r * (dW + 2)) + fqPowScrW E r (dW + 2) + 1

def allZeroWiresFuel (fuel : List ℕ) (cOff r dW L : ℕ) : List ℕ :=
  (rangeFuel fuel r).flatMap fun j => (rangeFuel fuel dW).map fun d => cOff + j * L + d

def copyInRegOps (fuel : List ℕ) (e r dW dst L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel ((e * r + j) * dW) (dst + j * L) dW

def copyOutInRegOps (fuel : List ℕ) (e r dW src L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel (src + j * L) ((e * r + j) * dW) dW

def copyOutTagOps (fuel : List ℕ) (r dW labW src dstTag : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel (src + j * (dW + 2)) (dstTag + (j + 1) * labW) dW

def copyFromOutTagOps (fuel : List ℕ) (r dW labW srcTag dst : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel (srcTag + (j + 1) * labW) (dst + j * (dW + 2)) dW

def fwdComp (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r dW labW M K : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let scr := encScrStart r dW labW
  let zFlag := scr + 14 * R
  let workScr := scr + 14 * R + 1
  copyInRegOps fuel 0 r dW scr L ++
  copyInRegOps fuel 1 r dW (scr + R) L ++
  copyInRegOps fuel 2 r dW (scr + 2 * R) L ++
  copyInRegOps fuel 3 r dW (scr + 3 * R) L ++
  allZeroFlagOps (allZeroWiresFuel fuel (scr + 2 * R) r dW L) workScr zFlag ++
  fqPowOps fuel negF expBits r (scr + 2 * R) (scr + 4 * R) workScr K L ++
  fqMulOps fuel negF r scr (scr + 4 * R) (scr + 6 * R) workScr K L ++
  ([opX zFlag] ++ ctrlCopyOps fuel zFlag (scr + 6 * R) (scr + 5 * R) R ++ [opX zFlag]) ++
  fqMulOps fuel negF r (scr + 5 * R) (scr + 3 * R) (scr + 7 * R) workScr K L ++
  fqSubOps fuel r (scr + R) (scr + 7 * R) (scr + 8 * R) workScr M K L ++
  muxCopyOps fuel zFlag scr (scr + 2 * R) (scr + 9 * R) R ++
  muxCopyOps fuel zFlag (scr + 3 * R) (scr + 8 * R) (scr + 10 * R) R ++
  muxCopyOps fuel zFlag (scr + R) (scr + 3 * R) (scr + 11 * R) R ++
  fqPowOps fuel negF expBits r (scr + 10 * R) (scr + 12 * R) workScr K L ++
  fqMulOps fuel negF r (scr + 11 * R) (scr + 12 * R) (scr + 13 * R) workScr K L

def fwdCopyOut (fuel : List ℕ) (r dW labW : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let out := encOutStart r dW labW
  let T := (r + 1) * labW
  let scr := encScrStart r dW labW
  let zFlag := scr + 14 * R
  [opX zFlag, opCnot zFlag out, opX zFlag] ++
  copyOutTagOps fuel r dW labW (scr + 5 * R) (out + 1) ++
  copyOutTagOps fuel r dW labW (scr + 9 * R) (out + 1 + T) ++
  copyOutTagOps fuel r dW labW (scr + 10 * R) (out + 1 + 2 * T) ++
  copyOutTagOps fuel r dW labW (scr + 13 * R) (out + 1 + 3 * T)

def fwdOps (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r dW labW M K : ℕ) : List Op :=
  fwdComp fuel negF expBits r dW labW M K ++
  fwdCopyOut fuel r dW labW ++
  (fwdComp fuel negF expBits r dW labW M K).reverse

def bwdComp (fuel : List ℕ) (negF : List ℕ) (r dW labW K : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let out := encOutStart r dW labW
  let T := (r + 1) * labW
  let scr := encScrStart r dW labW
  let wFlag := scr + 14 * R
  let workScr := scr + 14 * R + 1
  [opCnot out wFlag] ++
  copyFromOutTagOps fuel r dW labW (out + 1) scr ++
  copyFromOutTagOps fuel r dW labW (out + 1 + T) (scr + R) ++
  copyFromOutTagOps fuel r dW labW (out + 1 + 2 * T) (scr + 2 * R) ++
  copyFromOutTagOps fuel r dW labW (out + 1 + 3 * T) (scr + 3 * R) ++
  fqMulOps fuel negF r (scr + 3 * R) (scr + 2 * R) (scr + 4 * R) workScr K L ++
  fqMulOps fuel negF r scr (scr + R) (scr + 5 * R) workScr K L ++
  fqMulOps fuel negF r scr (scr + 4 * R) (scr + 6 * R) workScr K L ++
  fqAddOps fuel r (scr + 6 * R) (scr + 2 * R) (scr + 7 * R) workScr K L ++
  muxCopyOps fuel wFlag (scr + 5 * R) (scr + R) (scr + 8 * R) R ++
  muxCopyOps fuel wFlag (scr + 7 * R) (scr + 4 * R) (scr + 9 * R) R ++
  ctrlCopyOps fuel wFlag (scr + R) (scr + 10 * R) R ++
  muxCopyOps fuel wFlag (scr + 4 * R) (scr + 2 * R) (scr + 11 * R) R

def bwdCopyIn (fuel : List ℕ) (r dW labW : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let scr := encScrStart r dW labW
  copyOutInRegOps fuel 0 r dW (scr + 8 * R) L ++
  copyOutInRegOps fuel 1 r dW (scr + 9 * R) L ++
  copyOutInRegOps fuel 2 r dW (scr + 10 * R) L ++
  copyOutInRegOps fuel 3 r dW (scr + 11 * R) L

def bwdOps (fuel : List ℕ) (negF : List ℕ) (r dW labW K : ℕ) : List Op :=
  bwdComp fuel negF r dW labW K ++
  bwdCopyIn fuel r dW labW ++
  (bwdComp fuel negF r dW labW K).reverse

def encClassOps (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r dW labW M K : ℕ) : List Op :=
  fwdOps fuel negF expBits r dW labW M K ++
  (bwdOps fuel negF r dW labW K).reverse ++
  swapRangeOps fuel 0 (encOutStart r dW labW) (encOutW r labW)

lemma allZeroWiresFuel_eq {N cOff r dW L : ℕ} (hN : max r dW ≤ N) :
    allZeroWiresFuel (List.range N) cOff r dW L =
      (List.range r).flatMap fun j => (List.range dW).map fun d => cOff + j * L + d := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  simp only [allZeroWiresFuel, rangeFuel_eq_range hrN, rangeFuel_eq_range hdN]

lemma allZeroWiresFuel_nodup {N cOff r dW L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L) :
    (allZeroWiresFuel (List.range N) cOff r dW L).Nodup := by
  rw [allZeroWiresFuel_eq hN]
  have hf_inj : ∀ j₁ j₂ d₁ d₂, d₁ < dW → d₂ < dW → cOff + j₁ * L + d₁ = cOff + j₂ * L + d₂ → j₁ = j₂ ∧ d₁ = d₂ := by
    intro j₁ j₂ d₁ d₂ h1 h2 heq
    have hL : 0 < L := by omega
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso
        have : j₁ * L + L ≤ j₂ * L := by
          calc j₁ * L + L = (j₁ + 1) * L := by ring
               _ ≤ j₂ * L := Nat.mul_le_mul_right L hlt
        omega
      · rfl
      · exfalso
        have : j₂ * L + L ≤ j₁ * L := by
          calc j₂ * L + L = (j₂ + 1) * L := by ring
               _ ≤ j₁ * L := Nat.mul_le_mul_right L hgt
        omega
    subst hj; exact ⟨rfl, by omega⟩
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => List.Nodup.map (fun d₁ d₂ h => by omega) List.nodup_range, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i₁ i₂ h1 h2 hlt w hw1 hw2
  simp only [List.length_range] at h1 h2
  simp only [List.getElem_range, List.mem_map, List.mem_range] at hw1 hw2
  rcases hw1 with ⟨d₁, hd₁, rfl⟩
  rcases hw2 with ⟨d₂, hd₂, heq⟩
  have := hf_inj i₁ i₂ d₁ d₂ hd₁ hd₂ heq.symm
  omega

lemma allZeroWiresFuel_mem_iff {N cOff r dW L w : ℕ} (hN : max r dW ≤ N) :
    w ∈ allZeroWiresFuel (List.range N) cOff r dW L ↔ ∃ j < r, ∃ d < dW, w = cOff + j * L + d := by
  rw [allZeroWiresFuel_eq hN, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hw⟩; rw [List.mem_map] at hw; rcases hw with ⟨d, hd, rfl⟩
    exact ⟨j, List.mem_range.mp hj, d, List.mem_range.mp hd, rfl⟩
  · rintro ⟨j, hj, d, hd, rfl⟩
    exact ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩⟩

lemma allZeroWiresFuel_length {N cOff r dW L : ℕ} (hN : max r dW ≤ N) :
    (allZeroWiresFuel (List.range N) cOff r dW L).length = r * dW := by
  rw [allZeroWiresFuel_eq hN, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rw [list_sum_map_const, List.length_range]

lemma copyInRegOps_valid {W N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ dst) (hdst : dst + r * L ≤ W) :
    ∀ op ∈ copyInRegOps (List.range N) e r dW dst L, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have h1 : (e * r + j) * dW + dW ≤ (e + 1) * r * dW := by
    calc (e * r + j) * dW + dW = (e * r + (j + 1)) * dW := by ring
      _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
      _ = (e + 1) * r * dW := by ring
  have hj1 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (Or.inl (by omega)) op hop'

lemma copyInRegOps_wires {P : ℕ → Prop} {N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : ∀ k < r * dW, P (e * r * dW + k)) (hdst : ∀ k < r * L, P (dst + k)) :
    ∀ op ∈ copyInRegOps (List.range N) e r dW dst L, opAllWires P op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * dW + dW ≤ r * dW := by calc j * dW + dW = (j + 1) * dW := by ring
                                             _ ≤ r * dW := Nat.mul_le_mul_right dW hj
  have hj2 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_wires hdN (fun i hi => ⟨by
    rw [show (e * r + j) * dW + i = e * r * dW + (j * dW + i) by ring]; exact hin _ (by omega),
    by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hdst _ (by omega)⟩) op hop'

lemma copyInRegOps_eval {N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ dst) (s : ℕ → Bool) :
    let st := evalOps (copyInRegOps (List.range N) e r dW dst L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → st k = s k) ∧
    (∀ j < r, ∀ i < L, st (dst + j * L + i) =
      if i < dW then xor (s (dst + j * L + i)) (s ((e * r + j) * dW + i)) else s (dst + j * L + i)) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) ((e * r + j) * dW) (dst + j * L) dW) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) =
        if i < dW then xor (s (dst + j * L + i)) (s ((e * r + j) * dW + i)) else s (dst + j * L + i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : (e * r + m) * dW + dW ≤ (e + 1) * r * dW := by
        calc (e * r + m) * dW + dW = (e * r + (m + 1)) * dW := by ring
          _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
          _ = (e + 1) * r * dW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) ((e * r + j) * dW) (dst + j * L) dW) s
      have hc := cnotCopyOps_eval (src := (e * r + m) * dW) (dst := dst + m * L) hdN (Or.inl (by omega)) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ m)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + dW := h.2
              _ ≤ dst + m * L + L := by omega
              _ = dst + (m + 1) * L := by ring)]
        exact ih_out k (by intro h; apply hk; omega)
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
              _ = (j + 1) * L := by ring
              _ ≤ m * L := Nat.mul_le_mul_right L hjm
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _]
          by_cases hid : i < dW
          · rw [if_pos (by omega), if_pos hid, show dst + j * L + i - (dst + j * L) = i by omega,
              ih_out _ (by omega), ih_out _ (by omega)]
          · rw [if_neg (by omega), if_neg hid, ih_out _ (by omega)]
  simpa [copyInRegOps, rangeFuel_eq_range hrN] using hinv r le_rfl

lemma copyOutInRegOps_valid {W N e r dW src L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ src) (hsrc : src + r * L ≤ W) :
    ∀ op ∈ copyOutInRegOps (List.range N) e r dW src L, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyOutInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have h1 : (e * r + j) * dW + dW ≤ (e + 1) * r * dW := by
    calc (e * r + j) * dW + dW = (e * r + (j + 1)) * dW := by ring
      _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
      _ = (e + 1) * r * dW := by ring
  have hj1 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (Or.inr (by omega)) op hop'

lemma copyOutInRegOps_eval {N e r dW src L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ src) (s : ℕ → Bool) :
    let st := evalOps (copyOutInRegOps (List.range N) e r dW src L) s
    (∀ k, ¬ (e * r * dW ≤ k ∧ k < (e + 1) * r * dW) → st k = s k) ∧
    (∀ j < r, ∀ i < dW, st ((e * r + j) * dW + i) = xor (s ((e * r + j) * dW + i)) (s (src + j * L + i))) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * L) ((e * r + j) * dW) dW) s
      (∀ k, ¬ (e * r * dW ≤ k ∧ k < (e * r + m) * dW) → st k = s k) ∧
      (∀ j < m, ∀ i < dW, st ((e * r + j) * dW + i) = xor (s ((e * r + j) * dW + i)) (s (src + j * L + i))) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : (e * r + m) * dW + dW ≤ (e + 1) * r * dW := by
        calc (e * r + m) * dW + dW = (e * r + (m + 1)) * dW := by ring
          _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
          _ = (e + 1) * r * dW := by ring
      have heq_add : (e * r + m) * dW = e * r * dW + m * dW := by ring
      have heq_succ : (e * r + (m + 1)) * dW = (e * r + m) * dW + dW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * L) ((e * r + j) * dW) dW) s
      have hc := cnotCopyOps_eval (src := src + m * L) (dst := (e * r + m) * dW) hdN (Or.inr (by omega)) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : (e * r + m) * dW ≤ (e * r + (m + 1)) * dW := Nat.mul_le_mul_right dW (by omega)
      have hjL_le : m * L + dW ≤ r * L := by
        have : m * L + L ≤ r * L := by
          calc m * L + L = (m + 1) * L := by ring
            _ ≤ r * L := Nat.mul_le_mul_right L hm
        omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by omega)]; exact ih_out k (by omega)
      · by_cases hjm : j < m
        · have hj1 : (e * r + j) * dW + i < (e * r + m) * dW := by
            calc (e * r + j) * dW + i < (e * r + j) * dW + dW := Nat.add_lt_add_left hi _
              _ = (e * r + (j + 1)) * dW := by ring
              _ ≤ (e * r + m) * dW := Nat.mul_le_mul_right dW (by omega)
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _, if_pos (by omega), show (e * r + j) * dW + i - (e * r + j) * dW = i by omega,
            ih_out _ (by omega), ih_out _ (by omega)]
  have hfin := hinv r le_rfl
  rw [show e * r + r = (e + 1) * r by ring] at hfin
  simpa [copyOutInRegOps, rangeFuel_eq_range hrN] using hfin

lemma copyOutTagOps_valid {W N r dW labW src dstTag : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW) (hdL2 : dW ≤ dW + 2)
    (hsrc : src + r * (dW + 2) ≤ W) (hdst : dstTag + (r + 1) * labW ≤ W)
    (hdisj : dstTag + (r + 1) * labW ≤ src ∨ src + r * (dW + 2) ≤ dstTag) :
    ∀ op ∈ copyOutTagOps (List.range N) r dW labW src dstTag, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyOutTagOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * (dW + 2) + dW ≤ r * (dW + 2) := by
    have : j * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc j * (dW + 2) + (dW + 2) = (j + 1) * (dW + 2) := by ring
                                                             _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hj
    omega
  have hj2 : (j + 1) * labW + dW ≤ (r + 1) * labW := by
    have : (j + 1) * labW + labW ≤ (r + 1) * labW := by calc (j + 1) * labW + labW = (j + 2) * labW := by ring
                                                             _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (by rcases hdisj with h | h <;> [right; left] <;> omega) op hop'

lemma copyOutTagOps_eval {N r dW labW src dstTag : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hdisj : dstTag + (r + 1) * labW ≤ src ∨ src + r * (dW + 2) ≤ dstTag) (s : ℕ → Bool) :
    let st := evalOps (copyOutTagOps (List.range N) r dW labW src dstTag) s
    (∀ k, ¬ (dstTag + labW ≤ k ∧ k < dstTag + (r + 1) * labW) → st k = s k) ∧
    (∀ j < r, ∀ i < labW, st (dstTag + (j + 1) * labW + i) =
      if i < dW then xor (s (dstTag + (j + 1) * labW + i)) (s (src + j * (dW + 2) + i)) else s (dstTag + (j + 1) * labW + i)) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * (dW + 2)) (dstTag + (j + 1) * labW) dW) s
      (∀ k, ¬ (dstTag + labW ≤ k ∧ k < dstTag + (m + 1) * labW) → st k = s k) ∧
      (∀ j < m, ∀ i < labW, st (dstTag + (j + 1) * labW + i) =
        if i < dW then xor (s (dstTag + (j + 1) * labW + i)) (s (src + j * (dW + 2) + i)) else s (dstTag + (j + 1) * labW + i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k hk => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : m * (dW + 2) + dW ≤ r * (dW + 2) := by
        have : m * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc m * (dW + 2) + (dW + 2) = (m + 1) * (dW + 2) := by ring
                                                                 _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hm
        omega
      have hm2 : (m + 1) * labW + dW ≤ (r + 1) * labW := by
        have : (m + 1) * labW + labW ≤ (r + 1) * labW := by calc (m + 1) * labW + labW = (m + 2) * labW := by ring
                                                                 _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
        omega
      have h1L : 1 * labW = labW := one_mul _
      have hm2' : (m + 1) * labW + labW = (m + 2) * labW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * (dW + 2)) (dstTag + (j + 1) * labW) dW) s
      have hc := cnotCopyOps_eval (src := src + m * (dW + 2)) (dst := dstTag + (m + 1) * labW) hdN
        (by rcases hdisj with h | h <;> [right; left] <;> omega) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : (m + 1) * labW + dW ≤ (m + 1 + 1) * labW := by
        calc (m + 1) * labW + dW ≤ (m + 1) * labW + labW := by omega
             _ = (m + 1 + 1) * labW := by ring
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by
          intro h; apply hk; constructor
          · calc dstTag + labW = dstTag + 1 * labW := by ring
              _ ≤ dstTag + (m + 1) * labW := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
              _ ≤ k := h.1
          · omega)]
        exact ih_out k (by intro h; apply hk; constructor <;> [exact h.1; omega])
      · by_cases hjm : j < m
        · have hj1 : (j + 1) * labW + i < (m + 1) * labW := by
            calc (j + 1) * labW + i < (j + 1) * labW + labW := Nat.add_lt_add_left hi _
                 _ = (j + 2) * labW := by ring
                 _ ≤ (m + 1) * labW := Nat.mul_le_mul_right _ (by omega : j + 2 ≤ m + 1)
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _]
          by_cases hid : i < dW
          · have hj_r : (j + 1) * labW ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
            rw [if_pos (by omega), if_pos hid, show dstTag + (j + 1) * labW + i - (dstTag + (j + 1) * labW) = i by omega,
              ih_out _ (by omega), ih_out _ (by intro h; rcases hdisj with hd | hd <;> omega)]
          · rw [if_neg (by omega), if_neg hid, ih_out _ (by omega)]
  simpa [copyOutTagOps, rangeFuel_eq_range hrN] using hinv r le_rfl

lemma copyFromOutTagOps_valid {W N r dW labW srcTag dst : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hsrc : srcTag + (r + 1) * labW ≤ W) (hdst : dst + r * (dW + 2) ≤ W)
    (hdisj : srcTag + (r + 1) * labW ≤ dst ∨ dst + r * (dW + 2) ≤ srcTag) :
    ∀ op ∈ copyFromOutTagOps (List.range N) r dW labW srcTag dst, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyFromOutTagOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * (dW + 2) + dW ≤ r * (dW + 2) := by
    have : j * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc j * (dW + 2) + (dW + 2) = (j + 1) * (dW + 2) := by ring
                                                             _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hj
    omega
  have hj2 : (j + 1) * labW + dW ≤ (r + 1) * labW := by
    have : (j + 1) * labW + labW ≤ (r + 1) * labW := by calc (j + 1) * labW + labW = (j + 2) * labW := by ring
                                                             _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (by rcases hdisj with h | h <;> [left; right] <;> omega) op hop'

lemma copyFromOutTagOps_wires {P : ℕ → Prop} {N r dW labW srcTag dst : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hsrc : ∀ k < (r + 1) * labW, P (srcTag + k)) (hdst : ∀ k < r * (dW + 2), P (dst + k)) :
    ∀ op ∈ copyFromOutTagOps (List.range N) r dW labW srcTag dst, opAllWires P op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyFromOutTagOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * (dW + 2) + dW ≤ r * (dW + 2) := by
    have : j * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc j * (dW + 2) + (dW + 2) = (j + 1) * (dW + 2) := by ring
                                                             _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hj
    omega
  have hj2 : (j + 1) * labW + dW ≤ (r + 1) * labW := by
    have : (j + 1) * labW + labW ≤ (r + 1) * labW := by calc (j + 1) * labW + labW = (j + 2) * labW := by ring
                                                             _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
    omega
  exact cnotCopyOps_wires hdN (fun i hi => ⟨by rw [show srcTag + (j + 1) * labW + i = srcTag + ((j + 1) * labW + i) by omega]; exact hsrc _ (by omega),
    by rw [show dst + j * (dW + 2) + i = dst + (j * (dW + 2) + i) by omega]; exact hdst _ (by omega)⟩) op hop'

lemma copyFromOutTagOps_eval {N r dW labW srcTag dst : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hdisj : srcTag + (r + 1) * labW ≤ dst ∨ dst + r * (dW + 2) ≤ srcTag) (s : ℕ → Bool) :
    let st := evalOps (copyFromOutTagOps (List.range N) r dW labW srcTag dst) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * (dW + 2)) → st k = s k) ∧
    (∀ j < r, ∀ i < dW + 2, st (dst + j * (dW + 2) + i) =
      if i < dW then xor (s (dst + j * (dW + 2) + i)) (s (srcTag + (j + 1) * labW + i)) else s (dst + j * (dW + 2) + i)) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (srcTag + (j + 1) * labW) (dst + j * (dW + 2)) dW) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * (dW + 2)) → st k = s k) ∧
      (∀ j < m, ∀ i < dW + 2, st (dst + j * (dW + 2) + i) =
        if i < dW then xor (s (dst + j * (dW + 2) + i)) (s (srcTag + (j + 1) * labW + i)) else s (dst + j * (dW + 2) + i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm0 : m * (dW + 2) + dW ≤ r * (dW + 2) := by
        have : m * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by
          calc m * (dW + 2) + (dW + 2) = (m + 1) * (dW + 2) := by ring
               _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hm
        omega
      have hm1 : (m + 1) * labW + dW ≤ (r + 1) * labW := by
        have : (m + 1) * labW + labW ≤ (r + 1) * labW := by calc (m + 1) * labW + labW = (m + 2) * labW := by ring
                                                                 _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
        omega
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (srcTag + (j + 1) * labW) (dst + j * (dW + 2)) dW) s
      have hc := cnotCopyOps_eval (src := srcTag + (m + 1) * labW) (dst := dst + m * (dW + 2)) hdN
        (by rcases hdisj with h | h <;> [left; right] <;> omega) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : m * (dW + 2) ≤ (m + 1) * (dW + 2) := Nat.mul_le_mul_right _ (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * (dW + 2) + dW := h.2
              _ ≤ dst + m * (dW + 2) + (dW + 2) := by omega
              _ = dst + (m + 1) * (dW + 2) := by ring)]
        exact ih_out k (by intro h; apply hk; omega)
      · by_cases hjm : j < m
        · have hj1 : j * (dW + 2) + i < m * (dW + 2) := by
            calc j * (dW + 2) + i < j * (dW + 2) + (dW + 2) := Nat.add_lt_add_left hi _
                 _ = (j + 1) * (dW + 2) := by ring
                 _ ≤ m * (dW + 2) := Nat.mul_le_mul_right _ hjm
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _]
          by_cases hid : i < dW
          · have hj_r : j * (dW + 2) ≤ r * (dW + 2) := Nat.mul_le_mul_right _ (by omega)
            rw [if_pos (by omega), if_pos hid, show dst + j * (dW + 2) + i - (dst + j * (dW + 2)) = i by omega,
              ih_out _ (by omega), ih_out _ (by intro h; rcases hdisj with hd | hd <;> omega)]
          · rw [if_neg (by omega), if_neg hid, ih_out _ (by omega)]
  simpa [copyFromOutTagOps, rangeFuel_eq_range hrN] using hinv r le_rfl

lemma fqPowOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqPowScrW expBits.length r L, P (scr + k)) :
    ∀ op ∈ fqPowOps (List.range N) negF expBits r xOff dst scr K L, opAllWires P op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hres : (expBits.length + 1 + expBits.length) * (r * L) + r * L ≤ fqPowScrW expBits.length r L := by
    have : (expBits.length + 1 + expBits.length) * (r * L) + r * L = 2 * (expBits.length + 1) * (r * L) := by ring
    rw [hPowW]; omega
  intro op hop; simp only [fqPowOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqPowComp_wires negF expBits hN hL hr hx hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + (expBits.length + 1 + expBits.length) * (r * L) + i =
        scr + ((expBits.length + 1 + expBits.length) * (r * L) + i) by omega]
      exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqPowComp_wires negF expBits hN hL hr hx hscr op h3

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

lemma digitW_eq_bits_length (D : FieldData) : D.digitW = (D.p - 1).bits.length := by
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hle : D.digitW ≤ (D.p - 1).bits.length := by
    unfold FieldData.digitW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hlt := natBits_length_le_iff.mp (le_refl (D.p - 1).bits.length)
    omega
  have hge : (D.p - 1).bits.length ≤ D.digitW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) D.p
    change D.p ≤ 2 ^ D.digitW at hp
    omega
  omega

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma two_mul_p_lt_pow_L (D : FieldData) : 2 * D.p < 2 ^ (D.digitW + 2) := by
  have hp_le : D.p ≤ 2 ^ D.digitW := Nat.le_pow_clog (by decide : 1 < 2) D.p
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hdW1 : 1 ≤ D.digitW := digitW_pos D
  have hpow : 1 ≤ 2 ^ D.digitW := Nat.one_le_two_pow
  rw [Nat.pow_add]; norm_num; omega

lemma digit_testBit_of_ge (D : FieldData) (x : D.Fq) (j i : ℕ) (hi : D.digitW ≤ i) :
    (D.digit x j).testBit i = false := by
  have hlt : D.digit x j < 2 ^ D.digitW :=
    lt_of_lt_of_le (digit_lt_p D x j) (Nat.le_pow_clog (by decide : 1 < 2) D.p)
  have hlt_i : D.digit x j < 2 ^ i :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_eq_false_of_lt hlt_i

lemma digit_zero (D : FieldData) (j : ℕ) : D.digit 0 j = 0 := by
  simp [FieldData.digit]

lemma eq_zero_of_testBit_lt {x W : ℕ} (hx : x < 2 ^ W) (ht : ∀ i < W, x.testBit i = false) :
    x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < W
  · exact ht i hi
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))

lemma fq_eq_zero_iff_digits_zero (D : FieldData) (x : D.Fq) :
    x = 0 ↔ ∀ j < D.r, D.digit x j = 0 := by
  constructor
  · rintro rfl j _; exact digit_zero D j
  · intro h
    rw [← polyEvalFq_digits D x]
    rw [polyEvalFq_congr D h, polyEvalFq_zero]

lemma fqMulScrW_ge_nine_add_three (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    9 * L + 3 ≤ fqMulScrW r L := by
  have hL_le_R : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have h1_le_LL : L ≤ L * L := Nat.le_mul_of_pos_left L hL
  have h3r1 : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  dsimp [fqMulScrW, fqMulXScrW, modMulScrW]
  omega

lemma fqMulScrW_le_fqPowScrW (E r L : ℕ) : fqMulScrW r L ≤ fqPowScrW E r L := by
  dsimp [fqPowScrW]; omega

lemma fwdComp_valid (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let W := encTotalW expBits.length D.r dW labW
    ∀ op ∈ fwdComp (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p), ValidOp W op := by
  intro dW labW L expBits W op hop
  set E := expBits.length
  set R := D.r * L
  set scr := encScrStart D.r dW labW
  set zFlag := scr + 14 * R
  set workScr := scr + 14 * R + 1
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNE : E ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hLr : D.r ≤ R := Nat.le_mul_of_pos_right D.r hL
  have hLL : L ≤ R := Nat.le_mul_of_pos_left L hr
  have hNrd : max D.r dW ≤ N := max_le (le_trans hLr hNR) (le_trans (le_trans hdL hLL) hNR)
  have hNrL : max D.r L ≤ N := max_le (le_trans hLr hNR) (le_trans hLL hNR)
  have hNmul : max R (max D.r L) ≤ N := max_le hNR hNrL
  have hNpow : max R (max (max D.r L) E) ≤ N := max_le hNR (max_le hNrL hNE)
  have hin : encInW D.r dW ≤ scr := by
    dsimp [scr, encScrStart, encOutStart]; omega
  have hW_work : workScr + fqPowScrW E D.r L ≤ W := by
    dsimp [W, encTotalW, workScr, scr, R, L, dW, labW, E]; omega
  have hW_zFlag : zFlag < W := by
    dsimp [zFlag]; omega
  have hW_reg : ∀ m ≤ 14, scr + m * R ≤ zFlag := fun m hm => by
    have : m * R ≤ 14 * R := Nat.mul_le_mul_right R hm
    dsimp [zFlag]; omega
  have hW_reg_lt : ∀ m ≤ 14, scr + m * R ≤ W := fun m hm => by
    have := hW_reg m hm; omega
  have hW_reg_plus : ∀ m ≤ 13, scr + m * R + R ≤ W := fun m hm => by
    have := hW_reg_lt (m + 1) (by omega)
    rw [show scr + m * R + R = scr + (m + 1) * R by ring]
    exact this
  have hW_reg_z : ∀ m ≤ 13, scr + m * R + R ≤ zFlag := fun m hm => by
    have := hW_reg (m + 1) (by omega)
    rw [show scr + m * R + R = scr + (m + 1) * R by ring]
    exact this
  have hW_mul : workScr + fqMulScrW D.r L ≤ W := by
    have := fqMulScrW_le_fqPowScrW E D.r L; omega
  have hW_sub : workScr + 9 * L + 3 ≤ W := by
    have := fqMulScrW_ge_nine_add_three D.r L hr hL; omega
  have hreg_disj : ∀ a b : ℕ, a ≠ b → a * R + R ≤ b * R ∨ b * R + R ≤ a * R := fun a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · left; calc a * R + R = (a + 1) * R := by ring
                 _ ≤ b * R := Nat.mul_le_mul_right R h
    · right; calc b * R + R = (b + 1) * R := by ring
                  _ ≤ a * R := Nat.mul_le_mul_right R h
  have hscr_disj : ∀ a b : ℕ, a ≠ b → scr + a * R + R ≤ scr + b * R ∨ scr + b * R + R ≤ scr + a * R := fun a b hab => by
    rcases hreg_disj a b hab with h | h <;> [left; right] <;> omega
  have hin_eq : ∀ e, (e + 1) * D.r * dW = (e + 1) * (D.r * dW) := fun e => by ring
  have hin_bound : ∀ e ≤ 3, (e + 1) * D.r * dW ≤ scr := fun e he => by
    have : (e + 1) * D.r * dW ≤ 4 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
    have : 4 * D.r * dW = encInW D.r dW := rfl
    omega
  have hscr_rfl : encScrStart D.r dW labW = scr := rfl
  have hR_rfl : D.r * (dW + 2) = R := rfl
  have hL_rfl : dW + 2 = L := rfl
  have hz_rfl : scr + 14 * R = zFlag := rfl
  have hwk_rfl : scr + 14 * R + 1 = workScr := rfl
  have h1R_rfl : scr + R = scr + 1 * R := by omega
  have haz_len : (allZeroWiresFuel (List.range N) (scr + 2 * R) D.r dW L).length ≤ R := by
    rw [allZeroWiresFuel_length hNrd]
    exact Nat.mul_le_mul_left D.r hdL
  have hR_le_pow : R ≤ fqPowScrW E D.r L := by
    have : R ≤ (3 * D.r + 1) * R := Nat.le_mul_of_pos_left R (by omega)
    dsimp [fqPowScrW, fqMulScrW, R] at *
    omega
  simp only [fwdComp, List.append_assoc, List.mem_append, List.mem_singleton] at hop
  rw [hscr_rfl, hR_rfl, hL_rfl, hz_rfl, hwk_rfl, h1R_rfl] at hop
  rcases hop with h | h | h | h | h | h | h | rfl | h | rfl | h | h | h | h | h | h | h
  · exact copyInRegOps_valid hNrd hdL (hin_bound 0 (by omega)) (by have := hW_reg_plus 0 (by omega); omega) op h
  · exact copyInRegOps_valid hNrd hdL (by have := hin_bound 1 (by omega); omega)
      (by have := hW_reg_plus 1 (by omega); omega) op h
  · exact copyInRegOps_valid hNrd hdL (by have := hin_bound 2 (by omega); omega)
      (by have := hW_reg_plus 2 (by omega); omega) op h
  · exact copyInRegOps_valid hNrd hdL (by have := hin_bound 3 (by omega); omega)
      (by have := hW_reg_plus 3 (by omega); omega) op h
  · exact allZeroFlagOps_valid _ workScr zFlag
      (fun w hw => by
        rw [allZeroWiresFuel_mem_iff hNrd] at hw
        rcases hw with ⟨j, hj, d, hd, rfl⟩
        have hj1 : j * L + d < R := by
          calc j * L + d < j * L + L := by omega
            _ = (j + 1) * L := by ring
            _ ≤ R := Nat.mul_le_mul_right L hj
        have := hW_reg_plus 2 (by omega)
        calc scr + 2 * R + j * L + d = scr + 2 * R + (j * L + d) := by omega
          _ < scr + 2 * R + R := by omega
          _ ≤ W := this)
      (by have := haz_len; have := hW_work; have := hR_le_pow; dsimp [workScr] at *; omega) hW_zFlag
      (fun w hw => by
        rw [allZeroWiresFuel_mem_iff hNrd] at hw
        rcases hw with ⟨j, hj, d, hd, rfl⟩
        have hj1 : j * L + d < R := by
          calc j * L + d < j * L + L := by omega
            _ = (j + 1) * L := by ring
            _ ≤ R := Nat.mul_le_mul_right L hj
        have := hW_reg_z 2 (by omega)
        left; dsimp [workScr]
        calc scr + 2 * R + j * L + d = scr + 2 * R + (j * L + d) := by omega
          _ < scr + 2 * R + R := by omega
          _ ≤ zFlag := this
          _ < zFlag + 1 := by omega)
      (fun hw => by
        rw [allZeroWiresFuel_mem_iff hNrd] at hw
        rcases hw with ⟨j, hj, d, hd, heq⟩
        have hj1 : j * L + d < R := by
          calc j * L + d < j * L + L := by omega
            _ = (j + 1) * L := by ring
            _ ≤ R := Nat.mul_le_mul_right L hj
        have := hW_reg_z 2 (by omega)
        omega)
      (Or.inl (by dsimp [zFlag, workScr]; omega)) op h
  · exact fqPowOps_valid (negFList D) expBits hNpow hL hr
      (by have := hW_reg_plus 2 (by omega); omega)
      (by have := hW_reg_plus 4 (by omega); omega) hW_work
      (Or.inl (by have := hW_reg_z 2 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 4 (by omega); dsimp [workScr]; omega)) op h
  · exact fqMulOps_valid (negFList D) hNmul hL hr
      (by have := hW_reg_plus 0 (by omega); omega)
      (by have := hW_reg_plus 4 (by omega); omega)
      (by have := hW_reg_plus 6 (by omega); omega) hW_mul
      (Or.inl (by have := hW_reg_z 0 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 4 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 6 (by omega); dsimp [workScr]; omega)) op h
  · exact Or.inl ⟨rfl, hW_zFlag⟩
  · exact ctrlCopyOps_valid hNR hW_zFlag
      (by have := hW_reg_plus 6 (by omega); omega)
      (by have := hW_reg_plus 5 (by omega); omega)
      (Or.inr (by have := hW_reg_z 6 (by omega); dsimp [zFlag]; omega))
      (Or.inr (by have := hW_reg_z 5 (by omega); dsimp [zFlag]; omega))
      (hscr_disj 6 5 (by omega)) op h
  · exact Or.inl ⟨rfl, hW_zFlag⟩
  · exact fqMulOps_valid (negFList D) hNmul hL hr
      (by have := hW_reg_plus 5 (by omega); omega)
      (by have := hW_reg_plus 3 (by omega); omega)
      (by have := hW_reg_plus 7 (by omega); omega) hW_mul
      (Or.inl (by have := hW_reg_z 5 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 3 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 7 (by omega); dsimp [workScr]; omega)) op h
  · exact fqSubOps_valid hNrL hL
      (by have := hW_reg_plus 1 (by omega); omega)
      (by have := hW_reg_plus 7 (by omega); omega)
      (by have := hW_reg_plus 8 (by omega); omega) hW_sub
      (Or.inl (by have := hW_reg_z 1 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 7 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 8 (by omega); dsimp [workScr]; omega)) op h
  · exact muxCopyOps_valid hNR hW_zFlag
      (by have := hW_reg_plus 0 (by omega); omega)
      (by have := hW_reg_plus 2 (by omega); omega)
      (by have := hW_reg_plus 9 (by omega); omega)
      (Or.inr (by have := hW_reg_z 0 (by omega); dsimp [zFlag]; omega))
      (Or.inr (by have := hW_reg_z 2 (by omega); dsimp [zFlag]; omega))
      (Or.inr (by have := hW_reg_z 9 (by omega); dsimp [zFlag]; omega))
      (by have := hscr_disj 0 9 (by omega); omega) (hscr_disj 2 9 (by omega)) op h
  · exact muxCopyOps_valid hNR hW_zFlag
      (by have := hW_reg_plus 3 (by omega); omega)
      (by have := hW_reg_plus 8 (by omega); omega)
      (by have := hW_reg_plus 10 (by omega); omega)
      (Or.inr (by have := hW_reg_z 3 (by omega); dsimp [zFlag]; omega))
      (Or.inr (by have := hW_reg_z 8 (by omega); dsimp [zFlag]; omega))
      (Or.inr (by have := hW_reg_z 10 (by omega); dsimp [zFlag]; omega))
      (hscr_disj 3 10 (by omega)) (hscr_disj 8 10 (by omega)) op h
  · exact muxCopyOps_valid hNR hW_zFlag
      (by have := hW_reg_plus 1 (by omega); omega)
      (by have := hW_reg_plus 3 (by omega); omega)
      (by have := hW_reg_plus 11 (by omega); omega)
      (Or.inr (by have := hW_reg_z 1 (by omega); dsimp [zFlag]; omega))
      (Or.inr (by have := hW_reg_z 3 (by omega); dsimp [zFlag]; omega))
      (Or.inr (by have := hW_reg_z 11 (by omega); dsimp [zFlag]; omega))
      (hscr_disj 1 11 (by omega)) (hscr_disj 3 11 (by omega)) op h
  · exact fqPowOps_valid (negFList D) expBits hNpow hL hr
      (by have := hW_reg_plus 10 (by omega); omega)
      (by have := hW_reg_plus 12 (by omega); omega) hW_work
      (Or.inl (by have := hW_reg_z 10 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 12 (by omega); dsimp [workScr]; omega)) op h
  · exact fqMulOps_valid (negFList D) hNmul hL hr
      (by have := hW_reg_plus 11 (by omega); omega)
      (by have := hW_reg_plus 12 (by omega); omega)
      (by have := hW_reg_plus 13 (by omega); omega) hW_mul
      (Or.inl (by have := hW_reg_z 11 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 12 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_z 13 (by omega); dsimp [workScr]; omega)) op h

lemma fwdComp_wires (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let out := encOutStart D.r dW labW
    let outW := encOutW D.r labW
    ∀ op ∈ fwdComp (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p),
      opAllWires (fun k => ¬ (out ≤ k ∧ k < out + outW)) op := by
  intro dW labW L expBits out outW op hop
  set E := expBits.length
  set R := D.r * L
  set scr := encScrStart D.r dW labW
  set zFlag := scr + 14 * R
  set workScr := scr + 14 * R + 1
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNE : E ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNrd : max D.r dW ≤ N := max_le (le_trans (Nat.le_mul_of_pos_right D.r hL) hNR) (le_trans (le_trans hdL (Nat.le_mul_of_pos_left L hr)) hNR)
  have hNrL : max D.r L ≤ N := max_le (le_trans (Nat.le_mul_of_pos_right D.r hL) hNR) (le_trans (Nat.le_mul_of_pos_left L hr) hNR)
  have hNmul : max R (max D.r L) ≤ N := max_le hNR hNrL
  have hNpow : max R (max (max D.r L) E) ≤ N := max_le hNR (max_le hNrL hNE)
  have hscr_eq : scr = out + outW := rfl
  have hout_in : ∀ e ≤ 3, ∀ k < D.r * dW, ¬ (out ≤ e * D.r * dW + k ∧ e * D.r * dW + k < out + outW) := fun e he k hk => by
    have h1 : e * D.r * dW + k < (e + 1) * D.r * dW := by
      calc e * D.r * dW + k < e * D.r * dW + D.r * dW := Nat.add_lt_add_left hk _
           _ = (e + 1) * D.r * dW := by ring
    have h2 : (e + 1) * D.r * dW ≤ 4 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
    have h3 : 4 * D.r * dW ≤ out := by dsimp [out, encOutStart, encInW]; omega
    omega
  have hscr_out : ∀ m, ∀ i < R, ¬ (out ≤ scr + m * R + i ∧ scr + m * R + i < out + outW) := fun m i _ => by omega
  have hscr_out0 : ∀ i < R, ¬ (out ≤ scr + i ∧ scr + i < out + outW) := fun i _ => by omega
  have hscr_out1 : ∀ i < R, ¬ (out ≤ scr + R + i ∧ scr + R + i < out + outW) := fun i _ => by omega
  have hwk_out : ∀ k, ¬ (out ≤ workScr + k ∧ workScr + k < out + outW) := fun k => by dsimp [workScr]; omega
  have hz_out : ¬ (out ≤ zFlag ∧ zFlag < out + outW) := by dsimp [zFlag]; omega
  have hscr_rfl : encScrStart D.r dW labW = scr := rfl
  have hR_rfl : D.r * (dW + 2) = R := rfl
  simp only [fwdComp, List.append_assoc, List.mem_append, List.mem_singleton] at hop
  rw [hscr_rfl, hR_rfl] at hop
  rcases hop with h | h | h | h | h | h | h | rfl | h | rfl | h | h | h | h | h | h | h
  · exact copyInRegOps_wires hNrd hdL (hout_in 0 (by omega)) hscr_out0 op h
  · exact copyInRegOps_wires hNrd hdL (hout_in 1 (by omega)) hscr_out1 op h
  · exact copyInRegOps_wires hNrd hdL (hout_in 2 (by omega)) (hscr_out 2) op h
  · exact copyInRegOps_wires hNrd hdL (hout_in 3 (by omega)) (hscr_out 3) op h
  · exact allZeroFlagOps_wires _ workScr zFlag
      (fun w hw => by rw [allZeroWiresFuel_mem_iff hNrd] at hw; rcases hw with ⟨j, hj, d, hd, rfl⟩; omega)
      (fun j _ => hwk_out j) hz_out op h
  · exact fqPowOps_wires (negFList D) expBits hNpow hL hr (hscr_out 2) (hscr_out 4) (fun k _ => hwk_out k) op h
  · exact fqMulOps_wires (negFList D) hNmul hr hscr_out0 (hscr_out 4) (hscr_out 6) (fun k _ => hwk_out k) op h
  · exact Or.inl ⟨rfl, hz_out⟩
  · exact ctrlCopyOps_wires hNR hz_out (fun i hi => ⟨hscr_out 6 i hi, hscr_out 5 i hi⟩) op h
  · exact Or.inl ⟨rfl, hz_out⟩
  · exact fqMulOps_wires (negFList D) hNmul hr (hscr_out 5) (hscr_out 3) (hscr_out 7) (fun k _ => hwk_out k) op h
  · exact fqSubOps_wires hNrL hscr_out1 (hscr_out 7) (hscr_out 8) (fun k _ => hwk_out k) op h
  · exact muxCopyOps_wires hNR hz_out hscr_out0 (hscr_out 2) (hscr_out 9) op h
  · exact muxCopyOps_wires hNR hz_out (hscr_out 3) (hscr_out 8) (hscr_out 10) op h
  · exact muxCopyOps_wires hNR hz_out hscr_out1 (hscr_out 3) (hscr_out 11) op h
  · exact fqPowOps_wires (negFList D) expBits hNpow hL hr (hscr_out 10) (hscr_out 12) (fun k _ => hwk_out k) op h
  · exact fqMulOps_wires (negFList D) hNmul hr (hscr_out 11) (hscr_out 12) (hscr_out 13) (fun k _ => hwk_out k) op h

lemma fwdCopyOut_valid (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let W := encTotalW expBits.length D.r dW labW
    ∀ op ∈ fwdCopyOut (List.range N) D.r dW labW, ValidOp W op := by
  intro dW labW L expBits W op hop
  set E := expBits.length
  set R := D.r * L
  set scr := encScrStart D.r dW labW
  set out := encOutStart D.r dW labW
  set T := (D.r + 1) * labW
  set zFlag := scr + 14 * R
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hdLab : dW ≤ labW := digitW_le_labW D
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNrd : max D.r dW ≤ N := max_le (le_trans (Nat.le_mul_of_pos_right D.r hL) hNR) (le_trans (le_trans hdL (Nat.le_mul_of_pos_left L hr)) hNR)
  have hW_out : out + 1 + 4 * T ≤ W := by
    have : encOutW D.r labW = 1 + 4 * T := rfl
    have : scr = out + encOutW D.r labW := rfl
    dsimp [W, encTotalW]; omega
  have hW_zFlag : zFlag < W := by dsimp [W, encTotalW, zFlag, scr, encScrStart, encOutStart, encOutW, R, L, dW, labW]; omega
  have h15R : scr + 15 * R ≤ W := by dsimp [W, encTotalW, scr, R, L, dW]; omega
  have hW_reg : ∀ m ≤ 14, scr + m * R + R ≤ W := fun m hm => by
    have hm1 : m * R + R = (m + 1) * R := by ring
    have hm15 : (m + 1) * R ≤ 15 * R := Nat.mul_le_mul_right R (by omega)
    omega
  have hscr_rfl : encScrStart D.r dW labW = scr := rfl
  have hR_rfl : D.r * (dW + 2) = R := rfl
  have hz_rfl : scr + 14 * R = zFlag := rfl
  have hout_rfl : encOutStart D.r dW labW = out := rfl
  have hT_rfl : (D.r + 1) * labW = T := rfl
  simp only [fwdCopyOut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
  rw [hscr_rfl, hR_rfl, hz_rfl, hout_rfl, hT_rfl] at hop
  rcases hop with ((((rfl | rfl | rfl) | h) | h) | h) | h
  · exact Or.inl ⟨rfl, hW_zFlag⟩
  · have hout_lt : out < W := by have := hW_out; omega
    have hzne : zFlag ≠ out := by
      have : 1 ≤ encOutW D.r labW := by dsimp [encOutW]; omega
      have : out + encOutW D.r labW = scr := rfl
      dsimp [zFlag]; omega
    exact Or.inr (Or.inl ⟨rfl, hW_zFlag, hout_lt, hzne⟩)
  · exact Or.inl ⟨rfl, hW_zFlag⟩
  · exact copyOutTagOps_valid hNrd hdLab hdL (hW_reg 5 (by omega))
      (by have := hW_out; dsimp [T] at *; omega)
      (Or.inl (by dsimp [scr, encScrStart, encOutW, out, T, labW, dW]; omega)) op h
  · exact copyOutTagOps_valid hNrd hdLab hdL (hW_reg 9 (by omega))
      (by have := hW_out; dsimp [T] at *; omega)
      (Or.inl (by dsimp [scr, encScrStart, encOutW, out, T, labW, dW]; omega)) op h
  · exact copyOutTagOps_valid hNrd hdLab hdL (hW_reg 10 (by omega))
      (by have := hW_out; dsimp [T] at *; omega)
      (Or.inl (by dsimp [scr, encScrStart, encOutW, out, T, labW, dW]; omega)) op h
  · exact copyOutTagOps_valid hNrd hdLab hdL (hW_reg 13 (by omega))
      (by have := hW_out; dsimp [T] at *; omega)
      (Or.inl (by dsimp [scr, encScrStart, encOutW, out, T, labW, dW]; omega)) op h

lemma fwdOps_valid (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let W := encTotalW expBits.length D.r dW labW
    ∀ op ∈ fwdOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p), ValidOp W op := by
  intro dW labW L expBits W op hop
  simp only [fwdOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h | h) | h
  · exact fwdComp_valid D hN op h
  · exact fwdCopyOut_valid D hN op h
  · exact fwdComp_valid D hN op h

private lemma fwdComp_eval (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N)
    (g : D.G) (s : ℕ → Bool)
    (hs_in : ∀ k (hk : k < encInW D.r D.digitW), s k = D.inCode g ⟨k, hk⟩)
    (hs_zero : ∀ k, encInW D.r D.digitW ≤ k → s k = false) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let st := evalOps (fwdComp (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)) s
    (∀ j < D.r, ∀ i < L, st (encScrStart D.r dW labW + 5 * (D.r * L) + j * L + i) =
      (D.digit (if (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0 then 0 else (g : Matrix (Fin 2) (Fin 2) D.Fq) 0 0 * ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0)⁻¹) j).testBit i) ∧
    (∀ j < D.r, ∀ i < L, st (encScrStart D.r dW labW + 9 * (D.r * L) + j * L + i) = (D.digit (encClassMap D g).2.1.1 j).testBit i) ∧
    (∀ j < D.r, ∀ i < L, st (encScrStart D.r dW labW + 10 * (D.r * L) + j * L + i) = (D.digit (encClassMap D g).2.1.2 j).testBit i) ∧
    (∀ j < D.r, ∀ i < L, st (encScrStart D.r dW labW + 13 * (D.r * L) + j * L + i) = (D.digit (encClassMap D g).2.2 j).testBit i) ∧
    (st (encScrStart D.r dW labW + 14 * (D.r * L)) = decide ((g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0)) := by
  intro dW labW L expBits
  set out := encOutStart D.r dW labW
  set outW := encOutW D.r labW
  set E := expBits.length
  set R := D.r * L
  set scr := encScrStart D.r dW labW
  set T := (D.r + 1) * labW
  set zFlag := scr + 14 * R
  set workScr := scr + 14 * R + 1
  set M := D.p
  set K := 2 ^ L - D.p
  set W := encTotalW E D.r dW labW
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hdLab : dW ≤ labW := digitW_le_labW D
  have hM1 : 1 ≤ M := D.hp.pos
  have hML : 2 * M < 2 ^ L := two_mul_p_lt_pow_L D
  have hK : K = 2 ^ L - M := rfl
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNE : E ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hLr : D.r ≤ R := Nat.le_mul_of_pos_right D.r hL
  have hLL : L ≤ R := Nat.le_mul_of_pos_left L hr
  have hNrd : max D.r dW ≤ N := max_le (le_trans hLr hNR) (le_trans (le_trans hdL hLL) hNR)
  have hNrL : max D.r L ≤ N := max_le (le_trans hLr hNR) (le_trans hLL hNR)
  have hNmul : max R (max D.r L) ≤ N := max_le hNR hNrL
  have hNpow : max R (max (max D.r L) E) ≤ N := max_le hNR (max_le hNrL hNE)
  have hin_le_scr : encInW D.r dW ≤ scr := by dsimp [scr, encScrStart, encOutStart]; omega
  have hW_work : workScr + fqPowScrW E D.r L ≤ W := by
    dsimp [W, encTotalW, workScr, scr, R, L, dW, labW, E]; omega
  have hW_mul : workScr + fqMulScrW D.r L ≤ W := by
    have := fqMulScrW_le_fqPowScrW E D.r L; omega
  have hW_sub : workScr + 9 * L + 3 ≤ W := by
    have := fqMulScrW_ge_nine_add_three D.r L hr hL; omega
  have h15R : scr + 15 * R ≤ W := by dsimp [W, encTotalW, scr, R, L, dW]; omega
  have hW_reg : ∀ m ≤ 14, scr + m * R + R ≤ W := fun m hm => by
    have hm1 : m * R + R = (m + 1) * R := by ring
    have hm15 : (m + 1) * R ≤ 15 * R := Nat.mul_le_mul_right R (by omega)
    omega
  have hscr_reg : ∀ m ≤ 14, scr + m * R ≤ zFlag := fun m hm => by
    have : m * R ≤ 14 * R := Nat.mul_le_mul_right R hm
    dsimp [zFlag]; omega
  have hreg_disj : ∀ a b : ℕ, a ≠ b → a * R + R ≤ b * R ∨ b * R + R ≤ a * R := fun a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · left; calc a * R + R = (a + 1) * R := by ring
                 _ ≤ b * R := Nat.mul_le_mul_right R h
    · right; calc b * R + R = (b + 1) * R := by ring
                  _ ≤ a * R := Nat.mul_le_mul_right R h
  have hscr_disj : ∀ a b : ℕ, a ≠ b → scr + a * R + R ≤ scr + b * R ∨ scr + b * R + R ≤ scr + a * R := fun a b hab => by
    rcases hreg_disj a b hab with h | h <;> [left; right] <;> omega
  let mat : Matrix (Fin 2) (Fin 2) D.Fq := g
  let a := mat 0 0
  let b := mat 0 1
  let c := mat 1 0
  let d := mat 1 1
  have hs_reg_in : ∀ e : Fin 4, ∀ j < D.r, ∀ i < dW,
      s ((e.val * D.r + j) * dW + i) = (D.digit (mat ⟨e.val / 2, Nat.div_lt_of_lt_mul e.isLt⟩ ⟨e.val % 2, Nat.mod_lt _ (by decide)⟩) j).testBit i := by
    intro e j hj i hi
    have h1 : e.val * D.r + j < 4 * D.r := by
      calc e.val * D.r + j < e.val * D.r + D.r := by omega
           _ = (e.val + 1) * D.r := by ring
           _ ≤ 4 * D.r := Nat.mul_le_mul_right _ e.isLt
    have hk : (e.val * D.r + j) * dW + i < encInW D.r dW := by
      calc (e.val * D.r + j) * dW + i < (e.val * D.r + j) * dW + dW := by omega
        _ = (e.val * D.r + j + 1) * dW := by ring
        _ ≤ (4 * D.r) * dW := Nat.mul_le_mul_right _ h1
    rw [hs_in _ hk, inCode_bit D g e j hj i hi]
  have hs_scr0 : ∀ k, scr ≤ k → s k = false := fun k hk => hs_zero k (by dsimp [dW] at hin_le_scr; omega)
  let regVal (st : ℕ → Bool) (m : ℕ) (x : D.Fq) : Prop :=
    ∀ j < D.r, ∀ i < L, st (scr + m * R + j * L + i) = (D.digit x j).testBit i
  have hbit_pad : ∀ (x : D.Fq) j i, i < L → (if i < dW then (D.digit x j).testBit i else false) = (D.digit x j).testBit i := fun x j i _ => by
    split_ifs with hid
    · rfl
    · exact (digit_testBit_of_ge D x j i (not_lt.mp hid)).symm
  -- Step 1..4: copy inputs a, b, c, d into scr + 0..3 * R
  have hin_e : ∀ e ≤ 3, (e + 1) * D.r * dW ≤ scr := fun e he => by
    have : (e + 1) * D.r * dW ≤ 4 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
    have h4_eq : 4 * D.r * dW = 4 * (D.r * dW) := by ring
    dsimp [scr, encScrStart, encOutStart, encInW, dW] at *; omega
  have hji_in : ∀ e ≤ 3, ∀ j < D.r, ∀ i < dW, (e * D.r + j) * dW + i < scr := fun e he j hj i hi => by
    have h1 : (e * D.r + j) * dW + i < (e + 1) * D.r * dW := by
      calc (e * D.r + j) * dW + i < (e * D.r + j) * dW + dW := Nat.add_lt_add_left hi _
           _ = (e * D.r + (j + 1)) * dW := by ring
           _ ≤ (e * D.r + D.r) * dW := Nat.mul_le_mul_right dW (by omega)
           _ = (e + 1) * D.r * dW := by ring
    have := hin_e e he; omega
  obtain ⟨st1, hst1_def⟩ : ∃ st, evalOps (copyInRegOps (List.range N) 0 D.r dW scr L) s = st := ⟨_, rfl⟩
  have hst1 := copyInRegOps_eval (e := 0) (dst := scr) (L := L) hNrd hdL (hin_e 0 (by omega)) s
  rw [hst1_def] at hst1
  obtain ⟨st2, hst2_def⟩ : ∃ st, evalOps (copyInRegOps (List.range N) 1 D.r dW (scr + R) L) st1 = st := ⟨_, rfl⟩
  have hst2 := copyInRegOps_eval (e := 1) (dst := scr + R) (L := L) hNrd hdL (by have := hin_e 1 (by omega); omega) st1
  rw [hst2_def] at hst2
  obtain ⟨st3, hst3_def⟩ : ∃ st, evalOps (copyInRegOps (List.range N) 2 D.r dW (scr + 2 * R) L) st2 = st := ⟨_, rfl⟩
  have hst3 := copyInRegOps_eval (e := 2) (dst := scr + 2 * R) (L := L) hNrd hdL (by have := hin_e 2 (by omega); omega) st2
  rw [hst3_def] at hst3
  obtain ⟨st4, hst4_def⟩ : ∃ st, evalOps (copyInRegOps (List.range N) 3 D.r dW (scr + 3 * R) L) st3 = st := ⟨_, rfl⟩
  have hst4 := copyInRegOps_eval (e := 3) (dst := scr + 3 * R) (L := L) hNrd hdL (by have := hin_e 3 (by omega); omega) st3
  rw [hst4_def] at hst4
  have hst4_above : ∀ k, scr + 4 * R ≤ k → st4 k = false := fun k hk => by
    rw [hst4.1 k (by omega), hst3.1 k (by omega), hst2.1 k (by omega), hst1.1 k (by omega), hs_scr0 k (by omega)]
  have hj_lt_R : ∀ j < D.r, ∀ i < L, j * L + i < R := fun j hj i hi => by
    calc j * L + i < j * L + L := by omega
         _ = (j + 1) * L := by ring
         _ ≤ R := Nat.mul_le_mul_right L hj
  have hst4_a : regVal st4 0 a := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst4.1 _ (by omega), hst3.1 _ (by omega), hst2.1 _ (by omega)]
    rw [show scr + 0 * R + j * L + i = scr + j * L + i by omega, hst1.2 j hj i hi, hs_scr0 _ (by omega)]
    by_cases hid : i < dW
    · rw [if_pos hid, Bool.false_xor, show (0 * D.r + j) * dW + i = ((0 : Fin 4).val * D.r + j) * dW + i by simp,
        hs_reg_in 0 j hj i hid]
      exact (hbit_pad a j i hi).symm.trans (by simp [hid])
    · rw [if_neg hid, (digit_testBit_of_ge D a j i (not_lt.mp hid))]
  have hst4_b : regVal st4 1 b := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [show scr + 1 * R + j * L + i = scr + R + j * L + i by omega,
      hst4.1 _ (by omega), hst3.1 _ (by omega), hst2.2 j hj i hi,
      hst1.1 _ (by omega), hs_scr0 _ (by omega), Bool.false_xor]
    by_cases hid : i < dW
    · have hlt := hji_in 1 (by omega) j hj i hid
      rw [if_pos hid, hst1.1 _ (by omega), show (1 * D.r + j) * dW + i = ((1 : Fin 4).val * D.r + j) * dW + i by simp,
        hs_reg_in 1 j hj i hid]
      exact (hbit_pad b j i hi).symm.trans (by simp [hid])
    · rw [if_neg hid, (digit_testBit_of_ge D b j i (not_lt.mp hid))]
  have hst4_c : regVal st4 2 c := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst4.1 _ (by omega), hst3.2 j hj i hi, hst2.1 _ (by omega),
      hst1.1 _ (by omega), hs_scr0 _ (by omega), Bool.false_xor]
    by_cases hid : i < dW
    · have hlt := hji_in 2 (by omega) j hj i hid
      rw [if_pos hid, hst2.1 _ (by omega), hst1.1 _ (by omega),
        show (2 * D.r + j) * dW + i = ((2 : Fin 4).val * D.r + j) * dW + i by simp,
        hs_reg_in 2 j hj i hid]
      exact (hbit_pad c j i hi).symm.trans (by simp [hid])
    · rw [if_neg hid, (digit_testBit_of_ge D c j i (not_lt.mp hid))]
  have hst4_d : regVal st4 3 d := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst4.2 j hj i hi, hst3.1 _ (by omega), hst2.1 _ (by omega),
      hst1.1 _ (by omega), hs_scr0 _ (by omega), Bool.false_xor]
    by_cases hid : i < dW
    · have hlt := hji_in 3 (by omega) j hj i hid
      rw [if_pos hid, hst3.1 _ (by omega), hst2.1 _ (by omega), hst1.1 _ (by omega),
        show (3 * D.r + j) * dW + i = ((3 : Fin 4).val * D.r + j) * dW + i by simp,
        hs_reg_in 3 j hj i hid]
      exact (hbit_pad d j i hi).symm.trans (by simp [hid])
    · rw [if_neg hid, (digit_testBit_of_ge D d j i (not_lt.mp hid))]
  -- Step 5: allZeroFlagOps
  let azWires := allZeroWiresFuel (List.range N) (scr + 2 * R) D.r dW L
  have haz_len : azWires.length ≤ R := by
    dsimp [azWires]; rw [allZeroWiresFuel_length hNrd]; exact Nat.mul_le_mul_left D.r hdL
  obtain ⟨st5, hst5_def⟩ : ∃ st, evalOps (allZeroFlagOps azWires workScr zFlag) st4 = st := ⟨_, rfl⟩
  have hst5_raw := by
    simpa [hst5_def] using allZeroFlagOps_eval (W := W) azWires (allZeroWiresFuel_nodup hNrd hdL) workScr zFlag
      (fun w hw => by
        dsimp [azWires] at hw; rw [allZeroWiresFuel_mem_iff hNrd] at hw
        rcases hw with ⟨j, hj, dd, hdd, rfl⟩
        have := hj_lt_R j hj dd (by omega); have := hW_reg 2 (by omega); omega)
      (by have hww := hW_work; have haz := haz_len; have hRpow : R ≤ 2 * (E + 1) * R := Nat.le_mul_of_pos_left R (by omega); dsimp [fqPowScrW, R] at hww haz hRpow ⊢; omega)
      (by dsimp [zFlag]; have := hW_reg 14 (by omega); omega)
      (fun w hw => by
        dsimp [azWires] at hw; rw [allZeroWiresFuel_mem_iff hNrd] at hw
        rcases hw with ⟨j, hj, dd, hdd, rfl⟩
        have := hj_lt_R j hj dd (by omega); left; dsimp [workScr]; omega)
      (fun hw => by
        dsimp [azWires] at hw; rw [allZeroWiresFuel_mem_iff hNrd] at hw
        rcases hw with ⟨j, hj, dd, hdd, heq⟩
        have := hj_lt_R j hj dd (by omega); dsimp [zFlag] at heq; omega)
      (Or.inl (by dsimp [zFlag, workScr]; omega)) st4
      (fun j hj => hst4_above _ (by dsimp [workScr]; omega))
  have haz_eval : azWires.all (fun w => !(st4 w)) = decide (c = 0) := by
    dsimp [azWires]
    cases hb : (allZeroWiresFuel (List.range N) (scr + 2 * R) D.r dW L).all (fun w => !(st4 w))
    · rw [eq_comm, decide_eq_false_iff_not]
      intro hc0
      have hall : (allZeroWiresFuel (List.range N) (scr + 2 * R) D.r dW L).all (fun w => !(st4 w)) = true := by
        rw [List.all_eq_true]
        intro w hw; rw [allZeroWiresFuel_mem_iff hNrd] at hw
        rcases hw with ⟨j, hj, dd, hdd, rfl⟩
        rw [hst4_c j hj dd (by omega), hc0, digit_zero, Nat.zero_testBit]; rfl
      rw [hall] at hb; cases hb
    · rw [List.all_eq_true] at hb
      rw [eq_comm, decide_eq_true_iff, fq_eq_zero_iff_digits_zero]
      intro j hj
      apply eq_zero_of_testBit_lt (lt_of_lt_of_le (digit_lt_p D c j) (Nat.le_pow_clog (by decide : 1 < 2) D.p))
      intro dd hdd
      change dd < dW at hdd
      have hw := hb (scr + 2 * R + j * L + dd) ((allZeroWiresFuel_mem_iff hNrd).mpr ⟨j, hj, dd, hdd, rfl⟩)
      rw [hst4_c j hj dd (by omega)] at hw
      by_cases hbit : (D.digit c j).testBit dd = true <;> simp [hbit] at hw ⊢
  have hst5_z : st5 zFlag = decide (c = 0) := by
    rw [hst5_raw.2, hst4_above zFlag (by dsimp [zFlag]; omega), Bool.false_xor, haz_eval]
  have hst5_clean : ∀ k, scr + 4 * R ≤ k → k ≠ zFlag → st5 k = false := fun k hk hkz => by
    rw [hst5_raw.1 k (by dsimp [zFlag, workScr] at hk hkz ⊢; omega), hst4_above k hk]
  have hst5_above : ∀ k, workScr ≤ k → st5 k = false := fun k hk =>
    hst5_clean k (by dsimp [workScr] at hk; omega) (by dsimp [zFlag, workScr] at hk ⊢; omega)
  have hst5_reg : ∀ m x, m < 14 → regVal st4 m x → regVal st5 m x := fun m x hm hreg j hj i hi => by
    have := hj_lt_R j hj i hi
    have hmR : m * R + R ≤ 14 * R := by
      calc m * R + R = (m + 1) * R := by ring
           _ ≤ 14 * R := Nat.mul_le_mul_right R hm
    rw [hst5_raw.1 _ (by dsimp [zFlag]; omega), hreg j hj i hi]
  -- Step 6: fqPowOps -> rInvC (4) = c ^ (D.q - 2)
  let invC : D.Fq := c ^ (D.q - 2)
  obtain ⟨st6, hst6_def⟩ : ∃ st, evalOps (fqPowOps (List.range N) (negFList D) expBits D.r (scr + 2 * R) (scr + 4 * R) workScr K L) st5 = st := ⟨_, rfl⟩
  have hst6_raw := by
    simpa [hst6_def] using fqPowOps_eval D expBits (W := W)
      (xOff := scr + 2 * R) (dst := scr + 4 * R) (scr := workScr) (K := K) (L := L) hNpow hL
      (by have := hW_reg 2 (by omega); omega) (by have := hW_reg 4 (by omega); omega) hW_work
      (hscr_disj 2 4 (by omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 3 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 5 (by omega); omega))
      hML hK (D.digit c) (fun j _ => digit_lt_p D c j) st5
      (fun j hj i hi => hst5_reg 2 c (by omega) hst4_c j hj i hi)
      (fun k hk => hst5_above _ (by omega))
  have hst6_4 : regVal st6 4 invC := by
    rcases hst6_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, decodeBits_bits] at hw_poly
    intro j hj i hi
    have hji := hj_lt_R j hj i hi
    dsimp [invC]
    rw [hw_bit j hj i hi, hst5_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor, ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst6_pres : ∀ k, ¬ (scr + 4 * R ≤ k ∧ k < scr + 5 * R) → st6 k = st5 k := fun k hk =>
    hst6_raw.1 k (by omega)
  -- Step 7: fqMulOps -> rXDMul (6) = a * invC
  obtain ⟨st7, hst7_def⟩ : ∃ st, evalOps (fqMulOps (List.range N) (negFList D) D.r scr (scr + 4 * R) (scr + 6 * R) workScr K L) st6 = st := ⟨_, rfl⟩
  have hst7_raw := by
    simpa [hst7_def] using fqMulOps_eval D (W := W)
      (aOff := scr) (bOff := scr + 4 * R) (dst := scr + 6 * R) (scr := workScr) (K := K) (L := L) hNmul hL
      (by have := hW_reg 0 (by omega); omega) (by have := hW_reg 4 (by omega); omega)
      (by have := hW_reg 6 (by omega); omega) hW_mul
      (by have := hscr_disj 0 6 (by omega); omega) (Or.inl (by dsimp [workScr]; omega))
      (hscr_disj 4 6 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 5 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 7 (by omega); omega))
      hML hK (D.digit a) (D.digit invC) (fun j _ => digit_lt_p D a j) (fun j _ => digit_lt_p D invC j) st6
      (fun j hj i hi => by
        have := hj_lt_R j hj i hi
        rw [hst6_pres _ (by omega), show scr + j * L + i = scr + 0 * R + j * L + i by omega]
        exact hst5_reg 0 a (by omega) hst4_a j hj i hi)
      (fun j hj i hi => hst6_4 j hj i hi)
      (fun k hk => by rw [hst6_pres _ (by dsimp [workScr]; omega)]; exact hst5_above _ (by omega))
  have hst7_6 : regVal st7 6 (a * invC) := by
    rcases hst7_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, polyEvalFq_digits] at hw_poly
    intro j hj i hi
    have hji := hj_lt_R j hj i hi
    rw [hw_bit j hj i hi, hst6_pres _ (by omega), hst5_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor,
      ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst7_pres : ∀ k, ¬ (scr + 6 * R ≤ k ∧ k < scr + 7 * R) → st7 k = st6 k := fun k hk =>
    hst7_raw.1 k (by omega)
  -- Step 8: [opX zFlag] ++ ctrlCopyOps zFlag (6*R) (5*R) ++ [opX zFlag] -> rX (5)
  let xVal : D.Fq := if c = 0 then 0 else a * c⁻¹
  obtain ⟨st8, hst8_def⟩ : ∃ st, evalOps ([opX zFlag] ++ ctrlCopyOps (List.range N) zFlag (scr + 6 * R) (scr + 5 * R) R ++ [opX zFlag]) st7 = st := ⟨_, rfl⟩
  have hst8_eval : ∀ k, st8 k = if scr + 5 * R ≤ k ∧ k < scr + 6 * R then
      xor (st7 k) (!(st7 zFlag) && st7 (scr + 6 * R + (k - (scr + 5 * R)))) else st7 k := by
    intro k
    have hc := ctrlCopyInvOps_eval (N := N) (ctrl := zFlag) (src := scr + 6 * R) (dst := scr + 5 * R) (len := R)
      hNR (Or.inr (by dsimp [zFlag]; have := hscr_reg 6 (by omega); omega))
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 5 (by omega); omega)) (hscr_disj 6 5 (by omega)) st7 k
    rw [show scr + 5 * R + R = scr + 6 * R by ring] at hc
    rw [← hst8_def]
    simpa [ctrlCopyInvOps, List.append_assoc, evalOps_append, evalOps_cons, evalOps_nil] using hc
  have hst7_z : st7 zFlag = decide (c = 0) := by
    rw [hst7_pres _ (by dsimp [zFlag]; omega), hst6_pres _ (by dsimp [zFlag]; omega), hst5_z]
  have hst8_5 : regVal st8 5 xVal := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst8_eval _, if_pos (by omega), hst7_pres _ (by omega), hst6_pres _ (by omega),
      hst5_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor, hst7_z]
    rw [show scr + 6 * R + (scr + 5 * R + j * L + i - (scr + 5 * R)) = scr + 6 * R + j * L + i by omega,
      hst7_6 j hj i hi]
    dsimp [xVal]
    by_cases hc : c = 0
    · simp [hc, digit_zero]
    · simp [hc, invC, fq_pow_q_sub_two_eq_inv D hc]
  have hst8_pres : ∀ k, ¬ (scr + 5 * R ≤ k ∧ k < scr + 6 * R) → st8 k = st7 k := fun k hk => by
    rw [hst8_eval k, if_neg hk]
  -- Collect preservation on 0..4, 7..13, zFlag, workScr..
  have hst8_clean : ∀ k, scr + 7 * R ≤ k → k ≠ zFlag → st8 k = false := fun k hk hkz => by
    rw [hst8_pres k (by omega), hst7_pres k (by omega), hst6_pres k (by omega), hst5_clean k (by omega) hkz]
  have hst8_above : ∀ k, workScr ≤ k → st8 k = false := fun k hk =>
    hst8_clean k (by dsimp [workScr] at hk; omega) (by dsimp [zFlag, workScr] at hk ⊢; omega)
  have hst8_z : st8 zFlag = decide (c = 0) := by
    rw [hst8_pres _ (by dsimp [zFlag]; omega), hst7_z]
  have hst8_reg04 : ∀ m ∈ ([0, 1, 2, 3] : List ℕ), ∀ x, regVal st4 m x → regVal st8 m x := fun m hm x hx j hj i hi => by
    have hji := hj_lt_R j hj i hi
    have hm4 : m ≤ 3 := by simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> omega
    have hmR : m * R + R ≤ 4 * R := by
      calc m * R + R = (m + 1) * R := by ring
           _ ≤ 4 * R := Nat.mul_le_mul_right R (by omega)
    rw [hst8_pres _ (by omega), hst7_pres _ (by omega), hst6_pres _ (by omega)]
    exact hst5_reg m x (by omega) hx j hj i hi
  -- Step 9: fqMulOps -> 7*R = xVal * d
  obtain ⟨st9, hst9_def⟩ : ∃ st, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + 5 * R) (scr + 3 * R) (scr + 7 * R) workScr K L) st8 = st := ⟨_, rfl⟩
  have hst9_raw := by
    simpa [hst9_def] using fqMulOps_eval D (W := W)
      (aOff := scr + 5 * R) (bOff := scr + 3 * R) (dst := scr + 7 * R) (scr := workScr) (K := K) (L := L) hNmul hL
      (by have := hW_reg 5 (by omega); omega) (by have := hW_reg 3 (by omega); omega)
      (by have := hW_reg 7 (by omega); omega) hW_mul
      (hscr_disj 5 7 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 6 (by omega); omega))
      (hscr_disj 3 7 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 4 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 8 (by omega); omega))
      hML hK (D.digit xVal) (D.digit d) (fun j _ => digit_lt_p D xVal j) (fun j _ => digit_lt_p D d j) st8
      (fun j hj i hi => hst8_5 j hj i hi)
      (fun j hj i hi => hst8_reg04 3 (by simp) d hst4_d j hj i hi)
      (fun k hk => hst8_above _ (by omega))
  have hst9_7 : regVal st9 7 (xVal * d) := by
    rcases hst9_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, polyEvalFq_digits] at hw_poly
    intro j hj i hi; have hji := hj_lt_R j hj i hi
    rw [hw_bit j hj i hi, hst8_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor, ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst9_pres : ∀ k, ¬ (scr + 7 * R ≤ k ∧ k < scr + 8 * R) → st9 k = st8 k := fun k hk => hst9_raw.1 k (by omega)
  -- Step 10: fqSubOps -> 8*R = b - xVal * d
  obtain ⟨st10, hst10_def⟩ : ∃ st, evalOps (fqSubOps (List.range N) D.r (scr + R) (scr + 7 * R) (scr + 8 * R) workScr M K L) st9 = st := ⟨_, rfl⟩
  have hst10_raw := by
    simpa [hst10_def] using fqSubOps_eval (W := W) (N := N) (r := D.r) (aOff := scr + R) (bOff := scr + 7 * R)
      (dst := scr + 8 * R) (scr := workScr) (M := M) (K := K) (L := L) hNrL hL
      (by have := hW_reg 1 (by omega); omega) (by have := hW_reg 7 (by omega); omega)
      (by have := hW_reg 8 (by omega); omega) hW_sub
      (by simpa [R] using hscr_disj 1 8 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 2 (by omega); omega))
      (hscr_disj 7 8 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 8 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 9 (by omega); omega))
      hM1 hML hK (D.digit b) (D.digit (xVal * d)) (fun j _ => digit_lt_p D b j) (fun j _ => digit_lt_p D (xVal * d) j) st9
      (fun j hj i hi => by
        have hji := hj_lt_R j hj i hi
        rw [hst9_pres _ (by omega), show scr + R + j * L + i = scr + 1 * R + j * L + i by omega]
        exact hst8_reg04 1 (by simp) b hst4_b j hj i hi)
      (fun j hj i hi => hst9_7 j hj i hi)
      (fun k hk => by rw [hst9_pres _ (by dsimp [workScr]; omega)]; exact hst8_above _ (by omega))
  have hst10_8 : regVal st10 8 (b - xVal * d) := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst10_raw.2 j hj i hi, hst9_pres _ (by omega), hst8_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor]
    have hsub : polyEvalFq D (D.digit b) - polyEvalFq D (D.digit (xVal * d)) =
        polyEvalFq D (fun j => (D.p + D.digit b j - D.digit (xVal * d) j) % D.p) :=
      polyEvalFq_sub D (D.digit b) (D.digit (xVal * d)) (fun j _ => digit_lt_p D b j) (fun j _ => digit_lt_p D (xVal * d) j)
    rw [polyEvalFq_digits, polyEvalFq_digits] at hsub
    have hdig := digit_polyEvalFq D (fun j => (D.p + D.digit b j - D.digit (xVal * d) j) % D.p)
      (fun j _ => Nat.mod_lt _ D.hp.pos) j hj
    rw [← hsub] at hdig
    rw [hdig]
  have hst10_pres : ∀ k, ¬ (scr + 8 * R ≤ k ∧ k < scr + 9 * R) → st10 k = st9 k := fun k hk => hst10_raw.1 k (by omega)
  -- Step 11..13: muxCopyOps -> 9*R = xa, 10*R = xd, 11*R = bNum
  let xa : D.Fq := (encClassMap D g).2.1.1
  let xd : D.Fq := (encClassMap D g).2.1.2
  let xb : D.Fq := (encClassMap D g).2.2
  let bNum : D.Fq := if c = 0 then b else d
  have hxa_eq : xa = if c = 0 then a else c := by dsimp [xa, encClassMap, mat, a, c]; split_ifs <;> rfl
  have hxd_eq : xd = if c = 0 then d else b - xVal * d := by dsimp [xd, encClassMap, xVal, mat, a, b, c, d]; split_ifs <;> rfl
  have hxb_eq : xb = bNum * xd⁻¹ := by
    dsimp [xb, bNum, xd, encClassMap, xVal, mat, a, b, c, d]
    split_ifs <;> rfl
  obtain ⟨st11, hst11_def⟩ : ∃ st, evalOps (muxCopyOps (List.range N) zFlag scr (scr + 2 * R) (scr + 9 * R) R) st10 = st := ⟨_, rfl⟩
  have hst11_eval := by
    simpa [hst11_def] using muxCopyOps_eval (N := N) (ctrl := zFlag) (aOff := scr) (bOff := scr + 2 * R)
      (dst := scr + 9 * R) (len := R) hNR
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 0 (by omega); omega))
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 2 (by omega); omega))
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 9 (by omega); omega))
      (by have := hscr_disj 0 9 (by omega); omega) (hscr_disj 2 9 (by omega)) st10
  have hst11_9 : regVal st11 9 xa := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst11_eval _, if_pos (by omega), hst10_pres _ (by omega), hst9_pres _ (by omega),
      hst8_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor]
    rw [hst10_pres _ (by dsimp [zFlag]; omega), hst9_pres _ (by dsimp [zFlag]; omega), hst8_z]
    rw [show scr + (scr + 9 * R + j * L + i - (scr + 9 * R)) = scr + 0 * R + j * L + i by omega,
      show scr + 2 * R + (scr + 9 * R + j * L + i - (scr + 9 * R)) = scr + 2 * R + j * L + i by omega]
    rw [hst10_pres _ (by omega), hst9_pres _ (by omega), hst10_pres _ (by omega), hst9_pres _ (by omega)]
    rw [hst8_reg04 0 (by simp) a hst4_a j hj i hi, hst8_reg04 2 (by simp) c hst4_c j hj i hi]
    rw [hxa_eq]; by_cases hc : c = 0 <;> simp [hc]
  have hst11_pres : ∀ k, ¬ (scr + 9 * R ≤ k ∧ k < scr + 10 * R) → st11 k = st10 k := fun k hk => by
    rw [hst11_eval k, if_neg (by omega)]
  obtain ⟨st12, hst12_def⟩ : ∃ st, evalOps (muxCopyOps (List.range N) zFlag (scr + 3 * R) (scr + 8 * R) (scr + 10 * R) R) st11 = st := ⟨_, rfl⟩
  have hst12_eval := by
    simpa [hst12_def] using muxCopyOps_eval (N := N) (ctrl := zFlag) (aOff := scr + 3 * R) (bOff := scr + 8 * R)
      (dst := scr + 10 * R) (len := R) hNR
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 3 (by omega); omega))
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 8 (by omega); omega))
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 10 (by omega); omega))
      (hscr_disj 3 10 (by omega)) (hscr_disj 8 10 (by omega)) st11
  have hst12_10 : regVal st12 10 xd := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst12_eval _, if_pos (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega),
      hst9_pres _ (by omega), hst8_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor]
    rw [hst11_pres _ (by dsimp [zFlag]; omega), hst10_pres _ (by dsimp [zFlag]; omega),
      hst9_pres _ (by dsimp [zFlag]; omega), hst8_z]
    rw [show scr + 3 * R + (scr + 10 * R + j * L + i - (scr + 10 * R)) = scr + 3 * R + j * L + i by omega,
      show scr + 8 * R + (scr + 10 * R + j * L + i - (scr + 10 * R)) = scr + 8 * R + j * L + i by omega]
    rw [hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_pres _ (by omega),
      hst8_reg04 3 (by simp) d hst4_d j hj i hi, hst11_pres _ (by omega), hst10_8 j hj i hi]
    rw [hxd_eq]; by_cases hc : c = 0 <;> simp [hc]
  have hst12_pres : ∀ k, ¬ (scr + 10 * R ≤ k ∧ k < scr + 11 * R) → st12 k = st11 k := fun k hk => by
    rw [hst12_eval k, if_neg (by omega)]
  obtain ⟨st13, hst13_def⟩ : ∃ st, evalOps (muxCopyOps (List.range N) zFlag (scr + R) (scr + 3 * R) (scr + 11 * R) R) st12 = st := ⟨_, rfl⟩
  have hst13_eval := by
    simpa [hst13_def] using muxCopyOps_eval (N := N) (ctrl := zFlag) (aOff := scr + R) (bOff := scr + 3 * R)
      (dst := scr + 11 * R) (len := R) hNR
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 1 (by omega); omega))
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 3 (by omega); omega))
      (Or.inr (by dsimp [zFlag]; have := hscr_reg 11 (by omega); omega))
      (by simpa [R] using hscr_disj 1 11 (by omega)) (hscr_disj 3 11 (by omega)) st12
  have hst13_11 : regVal st13 11 bNum := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst13_eval _, if_pos (by omega), hst12_pres _ (by omega), hst11_pres _ (by omega),
      hst10_pres _ (by omega), hst9_pres _ (by omega), hst8_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor]
    rw [hst12_pres _ (by dsimp [zFlag]; omega), hst11_pres _ (by dsimp [zFlag]; omega),
      hst10_pres _ (by dsimp [zFlag]; omega), hst9_pres _ (by dsimp [zFlag]; omega), hst8_z]
    rw [show scr + R + (scr + 11 * R + j * L + i - (scr + 11 * R)) = scr + 1 * R + j * L + i by omega,
      show scr + 3 * R + (scr + 11 * R + j * L + i - (scr + 11 * R)) = scr + 3 * R + j * L + i by omega]
    rw [hst12_pres _ (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_pres _ (by omega),
      hst8_reg04 1 (by simp) b hst4_b j hj i hi]
    rw [hst12_pres _ (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_pres _ (by omega),
      hst8_reg04 3 (by simp) d hst4_d j hj i hi]
    dsimp [bNum]; by_cases hc : c = 0 <;> simp [hc]
  have hst13_pres : ∀ k, ¬ (scr + 11 * R ≤ k ∧ k < scr + 12 * R) → st13 k = st12 k := fun k hk => by
    rw [hst13_eval k, if_neg (by omega)]
  -- Step 14: fqPowOps -> 12*R = xd⁻¹
  have hxd_ne : xd ≠ 0 := encClassMap_d_ne_zero D g
  obtain ⟨st14, hst14_def⟩ : ∃ st, evalOps (fqPowOps (List.range N) (negFList D) expBits D.r (scr + 10 * R) (scr + 12 * R) workScr K L) st13 = st := ⟨_, rfl⟩
  have hst14_raw := by
    simpa [hst14_def] using fqPowOps_eval D expBits (W := W)
      (xOff := scr + 10 * R) (dst := scr + 12 * R) (scr := workScr) (K := K) (L := L) hNpow hL
      (by have := hW_reg 10 (by omega); omega) (by have := hW_reg 12 (by omega); omega) hW_work
      (hscr_disj 10 12 (by omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 11 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 13 (by omega); omega))
      hML hK (D.digit xd) (fun j _ => digit_lt_p D xd j) st13
      (fun j hj i hi => by have hji := hj_lt_R j hj i hi; rw [hst13_pres _ (by omega)]; exact hst12_10 j hj i hi)
      (fun k hk => by rw [hst13_pres _ (by dsimp [workScr]; omega), hst12_pres _ (by dsimp [workScr]; omega),
        hst11_pres _ (by dsimp [workScr]; omega), hst10_pres _ (by dsimp [workScr]; omega),
        hst9_pres _ (by dsimp [workScr]; omega)]; exact hst8_above _ (by omega))
  have hst14_12 : regVal st14 12 xd⁻¹ := by
    rcases hst14_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, decodeBits_bits, fq_pow_q_sub_two_eq_inv D hxd_ne] at hw_poly
    intro j hj i hi; have hji := hj_lt_R j hj i hi
    rw [hw_bit j hj i hi, hst13_pres _ (by omega), hst12_pres _ (by omega),
      hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_pres _ (by omega),
      hst8_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor, ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst14_pres : ∀ k, ¬ (scr + 12 * R ≤ k ∧ k < scr + 13 * R) → st14 k = st13 k := fun k hk => hst14_raw.1 k (by omega)
  -- Step 15: fqMulOps -> 13*R = xb
  obtain ⟨st15, hst15_def⟩ : ∃ st, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + 11 * R) (scr + 12 * R) (scr + 13 * R) workScr K L) st14 = st := ⟨_, rfl⟩
  have hst15_raw := by
    simpa [hst15_def] using fqMulOps_eval D (W := W)
      (aOff := scr + 11 * R) (bOff := scr + 12 * R) (dst := scr + 13 * R) (scr := workScr) (K := K) (L := L) hNmul hL
      (by have := hW_reg 11 (by omega); omega) (by have := hW_reg 12 (by omega); omega)
      (by have := hW_reg 13 (by omega); omega) hW_mul
      (hscr_disj 11 13 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 12 (by omega); omega))
      (hscr_disj 12 13 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 13 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 14 (by omega); omega))
      hML hK (D.digit bNum) (D.digit xd⁻¹) (fun j _ => digit_lt_p D bNum j) (fun j _ => digit_lt_p D xd⁻¹ j) st14
      (fun j hj i hi => by have hji := hj_lt_R j hj i hi; rw [hst14_pres _ (by omega)]; exact hst13_11 j hj i hi)
      (fun j hj i hi => hst14_12 j hj i hi)
      (fun k hk => by rw [hst14_pres _ (by dsimp [workScr]; omega), hst13_pres _ (by dsimp [workScr]; omega),
        hst12_pres _ (by dsimp [workScr]; omega), hst11_pres _ (by dsimp [workScr]; omega),
        hst10_pres _ (by dsimp [workScr]; omega), hst9_pres _ (by dsimp [workScr]; omega)]; exact hst8_above _ (by omega))
  have hst15_13 : regVal st15 13 xb := by
    rcases hst15_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, polyEvalFq_digits, ← hxb_eq] at hw_poly
    intro j hj i hi; have hji := hj_lt_R j hj i hi
    rw [hw_bit j hj i hi, hst14_pres _ (by omega), hst13_pres _ (by omega),
      hst12_pres _ (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega),
      hst9_pres _ (by omega), hst8_clean _ (by omega) (by dsimp [zFlag]; omega), Bool.false_xor, ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst15_pres : ∀ k, ¬ (scr + 13 * R ≤ k ∧ k < scr + 14 * R) → st15 k = st14 k := fun k hk => hst15_raw.1 k (by omega)
  -- Summary of st15 = evalOps fwdComp s
  have h_comp_eq : evalOps (fwdComp (List.range N) (negFList D) expBits D.r dW labW M K) s = st15 := by
    rw [← hst15_def, ← hst14_def, ← hst13_def, ← hst12_def, ← hst11_def, ← hst10_def,
      ← hst9_def, ← hst8_def, ← hst7_def, ← hst6_def, ← hst5_def, ← hst4_def, ← hst3_def, ← hst2_def, ← hst1_def]
    dsimp only [fwdComp, azWires, L, R, scr, zFlag, workScr]
    simp only [List.append_assoc, evalOps_append]
  clear hst15_def hst14_def hst13_def hst12_def hst11_def hst10_def hst9_def hst8_def
    hst7_def hst6_def hst5_def hst4_def hst3_def hst2_def hst1_def
  have hst15_5 : regVal st15 5 xVal := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst15_pres _ (by omega), hst14_pres _ (by omega), hst13_pres _ (by omega),
      hst12_pres _ (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_pres _ (by omega)]
    exact hst8_5 j hj i hi
  have hst15_9 : regVal st15 9 xa := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst15_pres _ (by omega), hst14_pres _ (by omega), hst13_pres _ (by omega), hst12_pres _ (by omega)]
    exact hst11_9 j hj i hi
  have hst15_10 : regVal st15 10 xd := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst15_pres _ (by omega), hst14_pres _ (by omega), hst13_pres _ (by omega)]
    exact hst12_10 j hj i hi
  have hst15_z : st15 zFlag = decide (c = 0) := by
    rw [hst15_pres _ (by dsimp [zFlag]; omega), hst14_pres _ (by dsimp [zFlag]; omega),
      hst13_pres _ (by dsimp [zFlag]; omega), hst12_pres _ (by dsimp [zFlag]; omega),
      hst11_pres _ (by dsimp [zFlag]; omega), hst10_pres _ (by dsimp [zFlag]; omega),
      hst9_pres _ (by dsimp [zFlag]; omega), hst8_z]
  rw [h_comp_eq]
  exact ⟨hst15_5, hst15_9, hst15_10, hst15_13, hst15_z⟩

lemma fwdOps_eval (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N)
    (g : D.G) (s : ℕ → Bool)
    (hs_in : ∀ k (hk : k < encInW D.r D.digitW), s k = D.inCode g ⟨k, hk⟩)
    (hs_zero : ∀ k, encInW D.r D.digitW ≤ k → s k = false) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let out := encOutStart D.r dW labW
    let outW := encOutW D.r labW
    let st := evalOps (fwdOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)) s
    (∀ k, ¬ (out ≤ k ∧ k < out + outW) → st k = s k) ∧
    (∀ k (hk : k < outW), st (out + k) = preMidCode D (encClassMap D g) ⟨k, by
      change k < (1 + (D.r + 1) * D.labW) + (((D.r + 1) * D.labW + (D.r + 1) * D.labW) + (D.r + 1) * D.labW)
      dsimp [outW, encOutW, labW] at hk
      omega⟩) := by
  intro dW labW L expBits out outW
  set E := expBits.length
  set R := D.r * L
  set scr := encScrStart D.r dW labW
  set T := (D.r + 1) * labW
  set zFlag := scr + 14 * R
  set M := D.p
  set K := 2 ^ L - D.p
  set W := encTotalW E D.r dW labW
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hdLab : dW ≤ labW := digitW_le_labW D
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hLr : D.r ≤ R := Nat.le_mul_of_pos_right D.r hL
  have hLL : L ≤ R := Nat.le_mul_of_pos_left L hr
  have hNrd : max D.r dW ≤ N := max_le (le_trans hLr hNR) (le_trans (le_trans hdL hLL) hNR)
  let mat : Matrix (Fin 2) (Fin 2) D.Fq := g
  let a := mat 0 0
  let c := mat 1 0
  let xVal : D.Fq := if c = 0 then 0 else a * c⁻¹
  let xa : D.Fq := (encClassMap D g).2.1.1
  let xd : D.Fq := (encClassMap D g).2.1.2
  let xb : D.Fq := (encClassMap D g).2.2
  have hfc := fwdComp_eval D hN g s hs_in hs_zero
  obtain ⟨st15, h_comp_eq⟩ : ∃ st, evalOps (fwdComp (List.range N) (negFList D) expBits D.r dW labW M K) s = st := ⟨_, rfl⟩
  dsimp only at hfc
  rw [show evalOps (fwdComp (List.range N) (negFList D) (D.q - 2).bits D.r D.digitW D.labW D.p (2 ^ (D.digitW + 2) - D.p)) s = st15 from h_comp_eq] at hfc
  have hst15_5 : ∀ j < D.r, ∀ i < L, st15 (scr + 5 * R + j * L + i) = (D.digit xVal j).testBit i := hfc.1
  have hst15_9 : ∀ j < D.r, ∀ i < L, st15 (scr + 9 * R + j * L + i) = (D.digit xa j).testBit i := hfc.2.1
  have hst15_10 : ∀ j < D.r, ∀ i < L, st15 (scr + 10 * R + j * L + i) = (D.digit xd j).testBit i := hfc.2.2.1
  have hst15_13 : ∀ j < D.r, ∀ i < L, st15 (scr + 13 * R + j * L + i) = (D.digit xb j).testBit i := hfc.2.2.2.1
  have hst15_z : st15 zFlag = decide (c = 0) := hfc.2.2.2.2
  -- Now Bennett uncomputation around fwdCopyOut!
  let outP : ℕ → Prop := fun k => out ≤ k ∧ k < out + outW
  have hcompV : ∀ op ∈ fwdComp (List.range N) (negFList D) expBits D.r dW labW M K, ValidOp W op := fwdComp_valid D hN
  have hcompW : ∀ op ∈ fwdComp (List.range N) (negFList D) expBits D.r dW labW M K, opAllWires (fun k => ¬ outP k) op :=
    fwdComp_wires D hN
  have hcomp_pres_out : ∀ k, outP k → evalOps (fwdComp (List.range N) (negFList D) expBits D.r dW labW M K) s k = false := fun k hk => by
    rw [evalOps_preserves_not _ _ hcompW s k (fun h => h hk)]
    exact hs_zero k (by dsimp [outP] at hk; have hin_out : encInW D.r dW ≤ out := le_max_left _ _; change encInW D.r dW ≤ k; omega)
  obtain ⟨c1, hc1_def⟩ : ∃ st, evalOps [opX zFlag, opCnot zFlag out, opX zFlag] st15 = st := ⟨_, rfl⟩
  have hc1 : ∀ k, c1 k = if k = out then xor (st15 out) (!(st15 zFlag)) else st15 k := fun k => by
    rw [← hc1_def]; simp only [evalOps_cons, evalOps_nil, evalOp, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
    have hne : zFlag ≠ out := by dsimp [zFlag, scr, encScrStart]; omega
    by_cases hk : k = out
    · subst hk; simp [hne.symm]
    · by_cases hkz : k = zFlag
      · subst hkz; simp [hne]
      · simp [hk, hkz]
  obtain ⟨c2, hc2_def⟩ : ∃ st, evalOps (copyOutTagOps (List.range N) D.r dW labW (scr + 5 * R) (out + 1)) c1 = st := ⟨_, rfl⟩
  have hc2 := by
    simpa [hc2_def] using copyOutTagOps_eval (r := D.r) (dW := dW) (labW := labW)
      (src := scr + 5 * R) (dstTag := out + 1) hNrd hdLab
      (Or.inl (by dsimp [scr, encScrStart, out, encOutW, T]; omega)) c1
  obtain ⟨c3, hc3_def⟩ : ∃ st, evalOps (copyOutTagOps (List.range N) D.r dW labW (scr + 9 * R) (out + 1 + T)) c2 = st := ⟨_, rfl⟩
  have hc3 := by
    simpa [hc3_def] using copyOutTagOps_eval (r := D.r) (dW := dW) (labW := labW)
      (src := scr + 9 * R) (dstTag := out + 1 + T) hNrd hdLab
      (Or.inl (by dsimp [scr, encScrStart, out, encOutW, T]; omega)) c2
  obtain ⟨c4, hc4_def⟩ : ∃ st, evalOps (copyOutTagOps (List.range N) D.r dW labW (scr + 10 * R) (out + 1 + 2 * T)) c3 = st := ⟨_, rfl⟩
  have hc4 := by
    simpa [hc4_def] using copyOutTagOps_eval (r := D.r) (dW := dW) (labW := labW)
      (src := scr + 10 * R) (dstTag := out + 1 + 2 * T) hNrd hdLab
      (Or.inl (by dsimp [scr, encScrStart, out, encOutW, T]; omega)) c3
  obtain ⟨c5, hc5_def⟩ : ∃ st, evalOps (copyOutTagOps (List.range N) D.r dW labW (scr + 13 * R) (out + 1 + 3 * T)) c4 = st := ⟨_, rfl⟩
  have hc5 := by
    simpa [hc5_def] using copyOutTagOps_eval (r := D.r) (dW := dW) (labW := labW)
      (src := scr + 13 * R) (dstTag := out + 1 + 3 * T) hNrd hdLab
      (Or.inl (by dsimp [scr, encScrStart, out, encOutW, T]; omega)) c4
  have hcopy_eq : evalOps (fwdCopyOut (List.range N) D.r dW labW) st15 = c5 := by
    rw [← hc5_def, ← hc4_def, ← hc3_def, ← hc2_def, ← hc1_def]
    dsimp only [fwdCopyOut, L, R, scr, out, T, zFlag]
    simp only [List.append_assoc, evalOps_append]
  clear hc5_def hc4_def hc3_def hc2_def hc1_def
  have hcopy_out : ∀ k, ¬ outP k → evalOps (fwdCopyOut (List.range N) D.r dW labW) st15 k = st15 k := fun k hk => by
    rw [hcopy_eq]
    have hnot : ¬ (out ≤ k ∧ k < out + 1 + 4 * T) := by dsimp [outP, outW, encOutW, T] at hk; omega
    rw [hc5.1 k (by omega), hc4.1 k (by omega), hc3.1 k (by omega), hc2.1 k (by omega), hc1 k, if_neg (by omega)]
  have hT_eq : (D.r + 1) * labW = T := rfl
  have hL_eq : dW + 2 = L := rfl
  rw [hT_eq, hL_eq] at hc2 hc3 hc4 hc5
  have hb := evalOps_bennett_at outP
    (fwdComp (List.range N) (negFList D) expBits D.r dW labW M K)
    (fwdCopyOut (List.range N) D.r dW labW) s hcompV hcompW
    (fun k hk => by rw [h_comp_eq]; exact hcopy_out k hk)
  refine ⟨fun k hk => by dsimp only [fwdOps]; exact hb.1 k hk, fun k hk => ?_⟩
  dsimp only [fwdOps]
  rw [hb.2 (out + k) (by dsimp [outP]; omega), h_comp_eq, hcopy_eq]
  -- Now prove c5 (out + k) = preMidCode D (encClassMap D g) ⟨k, hk⟩
  have hpre_split : ∀ (q0 : Qubits (1 + T)) (q1 q2 q3 : Qubits T) (m : ℕ) (hm : m < (1 + T) + ((T + T) + T)),
      appendCode (fun _ : Unit => q0)
        (fun _ : Unit => appendCode (fun _ : Unit => appendCode (fun _ : Unit => q1) (fun _ : Unit => q2) ((), ())) (fun _ : Unit => q3) ((), ()))
        ((), ()) ⟨m, hm⟩ =
        if h0 : m < 1 + T then q0 ⟨m, h0⟩
        else if h1 : m - (1 + T) < T then q1 ⟨m - (1 + T), h1⟩
        else if h2 : m - (1 + 2 * T) < T then q2 ⟨m - (1 + 2 * T), h2⟩
        else q3 ⟨m - (1 + 3 * T), by omega⟩ := fun q0 q1 q2 q3 m hm => by
    dsimp [appendCode]
    by_cases h0 : m < 1 + T
    · simp only [h0, ↓reduceDIte]
      have hL0 : (⟨m, hm⟩ : Fin ((1 + T) + ((T + T) + T))) = Fin.castAdd ((T + T) + T) ⟨m, h0⟩ := rfl
      rw [hL0, Fin.append_left]
    · simp only [h0, ↓reduceDIte]
      have hR0 : (⟨m, hm⟩ : Fin ((1 + T) + ((T + T) + T))) = Fin.natAdd (1 + T) ⟨m - (1 + T), by omega⟩ := by ext; simp; omega
      rw [hR0, Fin.append_right]
      by_cases h1 : m - (1 + T) < T
      · simp only [h1, ↓reduceDIte]
        have hL1 : (⟨m - (1 + T), by omega⟩ : Fin ((T + T) + T)) = Fin.castAdd T ⟨m - (1 + T), by omega⟩ := rfl
        rw [hL1, Fin.append_left]
        have hL2 : (⟨m - (1 + T), by omega⟩ : Fin (T + T)) = Fin.castAdd T ⟨m - (1 + T), h1⟩ := rfl
        rw [hL2, Fin.append_left]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : m - (1 + 2 * T) < T
        · simp only [h2, ↓reduceDIte]
          have hL1 : (⟨m - (1 + T), by omega⟩ : Fin ((T + T) + T)) = Fin.castAdd T ⟨m - (1 + T), by omega⟩ := rfl
          rw [hL1, Fin.append_left]
          have hR2 : (⟨m - (1 + T), by omega⟩ : Fin (T + T)) = Fin.natAdd T ⟨m - (1 + 2 * T), h2⟩ := by ext; simp; omega
          rw [hR2, Fin.append_right]
        · simp only [h2, ↓reduceDIte]
          have hR1 : (⟨m - (1 + T), by omega⟩ : Fin ((T + T) + T)) = Fin.natAdd (T + T) ⟨m - (1 + 3 * T), by omega⟩ := by ext; simp; omega
          rw [hR1, Fin.append_right]
  have hout_eq : outW = 1 + 4 * T := rfl
  have hk' : k < 1 + 4 * T := hk
  change c5 (out + k) =
    appendCode (fun _ : Unit => cosetCode D (encClassMap D g).1)
      (fun _ : Unit => appendCode (fun _ : Unit => appendCode (fun _ : Unit => D.tagCode (.inl xa)) (fun _ : Unit => D.tagCode (.inl xd)) ((), ())) (fun _ : Unit => D.tagCode (.inl xb)) ((), ())) ((), ()) ⟨k, by dsimp only [outW, encOutW, T, labW] at hk ⊢; omega⟩
  rw [hpre_split _ _ _ _ k (by omega)]
  have h_st15_out : ∀ m < 1 + 4 * T, st15 (out + m) = false := fun m hm => by
    rw [← h_comp_eq]; exact hcomp_pres_out (out + m) ⟨by omega, by dsimp [outW, encOutW, T]; omega⟩
  have hLab0 : 0 < labW := Nat.le_trans hdW1 hdLab
  have hdiv_helper : ∀ off, off < T → labW ≤ off →
      1 ≤ off / labW ∧ off / labW - 1 < D.r ∧
      off = ((off / labW - 1) + 1) * labW + off % labW ∧
      (((off / labW - 1) + 1) * labW + off % labW < T) := fun off hoff hge => by
    have h1d : 1 ≤ off / labW := Nat.div_pos hge hLab0
    have h2d : off / labW < D.r + 1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hoff)
    have hdm : (off / labW) * labW + off % labW = off := by rw [mul_comm]; exact Nat.div_add_mod off labW
    have heq1 : ((off / labW - 1) + 1) * labW = (off / labW) * labW := by rw [Nat.sub_add_cancel h1d]
    have hlt : ((off / labW - 1) + 1) * labW + off % labW < T := by rw [heq1, hdm]; exact hoff
    exact ⟨h1d, by omega, by rw [heq1, hdm], hlt⟩
  have hLT : labW ≤ T := Nat.le_mul_of_pos_left labW (by omega)
  have hT_sub : ∀ m : ℕ, (m + 1) * T = m * T + T := fun m => by ring
  have hscr_out : out + 1 + 4 * T = scr := by dsimp [scr, encScrStart, out, encOutW, T]; ring
  have hscr_c4 : ∀ rOff j i, out + 1 + 2 * T + labW ≤ scr + rOff + j * L + i → out + 1 + 2 * T + T ≤ scr + rOff + j * L + i := fun _ _ _ _ => by have := hT_sub 2; have := hT_sub 3; omega
  have hscr_c3 : ∀ rOff j i, out + 1 + T + labW ≤ scr + rOff + j * L + i → out + 1 + T + T ≤ scr + rOff + j * L + i := fun _ _ _ _ => by have := hT_sub 1; have := hT_sub 2; have := hT_sub 3; omega
  have hscr_c2 : ∀ rOff j i, out + 1 + labW ≤ scr + rOff + j * L + i → out + 1 + T ≤ scr + rOff + j * L + i := fun _ _ _ _ => by have := hT_sub 0; have := hT_sub 1; have := hT_sub 2; have := hT_sub 3; omega
  have hscr_ne_out : ∀ rOff j i, scr + rOff + j * L + i ≠ out := fun _ _ _ h => by omega
  by_cases h0 : k < 1 + T
  · rw [dif_pos h0, cosetCode_bit D (encClassMap D g).1 k h0]
    have hk_out : out + k < out + 1 + T := by omega
    rw [hc5.1 _ (by have := hT_sub 3; omega), hc4.1 _ (by have := hT_sub 2; omega), hc3.1 _ (by have := hT_sub 1; omega)]
    by_cases hk0 : k = 0
    · subst hk0
      have h0_out := h_st15_out 0 (by omega)
      simp only [Nat.add_zero] at h0_out
      rw [if_pos rfl, hc2.1 _ (by omega), hc1 _, if_pos (Nat.add_zero _), h0_out,
        Bool.false_xor, hst15_z]
      dsimp [encClassMap, c, mat]; by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0 <;> simp [hc]
    · rw [if_neg hk0]
      have hk1 : k - 1 < T := by omega
      by_cases hkl : k - 1 < labW
      · rw [if_pos hkl, hc2.1 _ (by omega), hc1 _, if_neg (by omega), h_st15_out k hk']
      · rcases hdiv_helper (k - 1) hk1 (not_lt.mp hkl) with ⟨_, hjr, hdm, hlt_T⟩
        set j0 := (k - 1) / labW - 1
        set i0 := (k - 1) % labW
        have hi0 : i0 < labW := Nat.mod_lt _ hLab0
        have heq : out + k = out + 1 + (j0 + 1) * labW + i0 := by omega
        rw [if_neg (by omega), heq, hc2.2 j0 hjr i0 hi0]
        split_ifs with hid
        · rw [hc1 _, if_neg (by omega),
            show out + 1 + (j0 + 1) * labW + i0 = out + (1 + (j0 + 1) * labW + i0) by ring,
            h_st15_out _ (by omega), Bool.false_xor,
            hc1 _, if_neg (hscr_ne_out (5 * R) j0 i0), hst15_5 j0 hjr i0 (by omega)]
          dsimp [xVal, encClassMap, a, c, mat]; by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0 <;> simp [hc]
        · rw [hc1 _, if_neg (by omega),
            show out + 1 + (j0 + 1) * labW + i0 = out + (1 + (j0 + 1) * labW + i0) by ring,
            h_st15_out _ (by omega)]
          exact (digit_testBit_of_ge D _ _ _ (not_lt.mp hid)).symm
  · rw [dif_neg h0]
    by_cases h1 : k - (1 + T) < T
    · rw [dif_pos h1, tagCode_inl_bit D xa (k - (1 + T)) h1]
      change _ = if k - (1 + T) < labW then false else (D.digit xa ((k - (1 + T)) / labW - 1)).testBit ((k - (1 + T)) % labW)
      have hk_lo : 1 + T ≤ k := by omega
      have hk_hi : k < 1 + 2 * T := by omega
      rw [hc5.1 _ (by have := hT_sub 3; omega), hc4.1 _ (by have := hT_sub 2; omega)]
      by_cases hkl : k - (1 + T) < labW
      · rw [if_pos hkl, hc3.1 _ (by omega), hc2.1 _ (by omega), hc1 _, if_neg (by omega), h_st15_out k hk']
      · rcases hdiv_helper (k - (1 + T)) h1 (not_lt.mp hkl) with ⟨_, hjr, hdm, hlt_T⟩
        set j0 := (k - (1 + T)) / labW - 1
        set i0 := (k - (1 + T)) % labW
        have hi0 : i0 < labW := Nat.mod_lt _ hLab0
        have heq : out + k = out + 1 + T + (j0 + 1) * labW + i0 := by omega
        rw [if_neg hkl, heq, hc3.2 j0 hjr i0 hi0]
        split_ifs with hid
        · rw [hc2.1 _ (by omega), hc1 _, if_neg (by omega),
            show out + 1 + T + (j0 + 1) * labW + i0 = out + (1 + T + (j0 + 1) * labW + i0) by ring,
            h_st15_out _ (by omega), Bool.false_xor,
            hc2.1 _ (hscr_c2 (9 * R) j0 i0), hc1 _, if_neg (hscr_ne_out (9 * R) j0 i0),
            hst15_9 j0 hjr i0 (lt_of_lt_of_le hid hdL)]
        · rw [hc2.1 _ (by omega), hc1 _, if_neg (by omega),
            show out + 1 + T + (j0 + 1) * labW + i0 = out + (1 + T + (j0 + 1) * labW + i0) by ring,
            h_st15_out _ (by omega)]
          exact (digit_testBit_of_ge D xa j0 i0 (not_lt.mp hid)).symm
    · rw [dif_neg h1]
      by_cases h2 : k - (1 + 2 * T) < T
      · rw [dif_pos h2, tagCode_inl_bit D xd (k - (1 + 2 * T)) h2]
        change _ = if k - (1 + 2 * T) < labW then false else (D.digit xd ((k - (1 + 2 * T)) / labW - 1)).testBit ((k - (1 + 2 * T)) % labW)
        have hk_lo : 1 + 2 * T ≤ k := by omega
        have hk_hi : k < 1 + 3 * T := by omega
        rw [hc5.1 _ (by have := hT_sub 3; omega)]
        by_cases hkl : k - (1 + 2 * T) < labW
        · rw [if_pos hkl, hc4.1 _ (by omega), hc3.1 _ (by omega), hc2.1 _ (by omega), hc1 _, if_neg (by omega), h_st15_out k hk']
        · rcases hdiv_helper (k - (1 + 2 * T)) h2 (not_lt.mp hkl) with ⟨_, hjr, hdm, hlt_T⟩
          set j0 := (k - (1 + 2 * T)) / labW - 1
          set i0 := (k - (1 + 2 * T)) % labW
          have hi0 : i0 < labW := Nat.mod_lt _ hLab0
          have heq : out + k = out + 1 + 2 * T + (j0 + 1) * labW + i0 := by omega
          rw [if_neg hkl, heq, hc4.2 j0 hjr i0 hi0]
          split_ifs with hid
          · rw [hc3.1 _ (by have := hT_sub 1; omega), hc2.1 _ (by omega), hc1 _, if_neg (by omega),
              show out + 1 + 2 * T + (j0 + 1) * labW + i0 = out + (1 + 2 * T + (j0 + 1) * labW + i0) by ring,
              h_st15_out _ (by omega), Bool.false_xor,
              hc3.1 _ (hscr_c3 (10 * R) j0 i0), hc2.1 _ (hscr_c2 (10 * R) j0 i0), hc1 _, if_neg (hscr_ne_out (10 * R) j0 i0),
              hst15_10 j0 hjr i0 (lt_of_lt_of_le hid hdL)]
          · rw [hc3.1 _ (by have := hT_sub 1; omega), hc2.1 _ (by omega), hc1 _, if_neg (by omega),
              show out + 1 + 2 * T + (j0 + 1) * labW + i0 = out + (1 + 2 * T + (j0 + 1) * labW + i0) by ring,
              h_st15_out _ (by omega)]
            exact (digit_testBit_of_ge D xd j0 i0 (not_lt.mp hid)).symm
      · rw [dif_neg h2]
        have h3 : k - (1 + 3 * T) < T := by omega
        rw [tagCode_inl_bit D xb (k - (1 + 3 * T)) h3]
        change _ = if k - (1 + 3 * T) < labW then false else (D.digit xb ((k - (1 + 3 * T)) / labW - 1)).testBit ((k - (1 + 3 * T)) % labW)
        have hk_lo : 1 + 3 * T ≤ k := by omega
        by_cases hkl : k - (1 + 3 * T) < labW
        · rw [if_pos hkl, hc5.1 _ (by omega), hc4.1 _ (by have := hT_sub 2; omega), hc3.1 _ (by have := hT_sub 1; omega), hc2.1 _ (by omega), hc1 _, if_neg (by omega), h_st15_out k hk']
        · rcases hdiv_helper (k - (1 + 3 * T)) h3 (not_lt.mp hkl) with ⟨_, hjr, hdm, hlt_T⟩
          set j0 := (k - (1 + 3 * T)) / labW - 1
          set i0 := (k - (1 + 3 * T)) % labW
          have hi0 : i0 < labW := Nat.mod_lt _ hLab0
          have heq : out + k = out + 1 + 3 * T + (j0 + 1) * labW + i0 := by omega
          rw [if_neg hkl, heq, hc5.2 j0 hjr i0 hi0]
          split_ifs with hid
          · rw [hc4.1 _ (by have := hT_sub 2; omega), hc3.1 _ (by have := hT_sub 1; omega), hc2.1 _ (by omega), hc1 _, if_neg (by omega),
              show out + 1 + 3 * T + (j0 + 1) * labW + i0 = out + (1 + 3 * T + (j0 + 1) * labW + i0) by ring,
              h_st15_out _ (by omega), Bool.false_xor,
              hc4.1 _ (hscr_c4 (13 * R) j0 i0), hc3.1 _ (hscr_c3 (13 * R) j0 i0), hc2.1 _ (hscr_c2 (13 * R) j0 i0), hc1 _, if_neg (hscr_ne_out (13 * R) j0 i0),
              hst15_13 j0 hjr i0 (lt_of_lt_of_le hid hdL)]
          · rw [hc4.1 _ (by have := hT_sub 2; omega), hc3.1 _ (by have := hT_sub 1; omega), hc2.1 _ (by omega), hc1 _, if_neg (by omega),
              show out + 1 + 3 * T + (j0 + 1) * labW + i0 = out + (1 + 3 * T + (j0 + 1) * labW + i0) by ring,
              h_st15_out _ (by omega)]
            exact (digit_testBit_of_ge D xb j0 i0 (not_lt.mp hid)).symm

lemma bwdComp_valid (D : FieldData) {N E : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) E) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let W := encTotalW E D.r dW labW
    ∀ op ∈ bwdComp (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p), ValidOp W op := by
  intro dW labW L W op hop
  set R := D.r * L
  set out := encOutStart D.r dW labW
  set T := (D.r + 1) * labW
  set scr := encScrStart D.r dW labW
  set wFlag := scr + 14 * R
  set workScr := scr + 14 * R + 1
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hdLab : dW ≤ labW := digitW_le_labW D
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hLr : D.r ≤ R := Nat.le_mul_of_pos_right D.r hL
  have hLL : L ≤ R := Nat.le_mul_of_pos_left L hr
  have hNrd : max D.r dW ≤ N := max_le (le_trans hLr hNR) (le_trans (le_trans hdL hLL) hNR)
  have hNrL : max D.r L ≤ N := max_le (le_trans hLr hNR) (le_trans hLL hNR)
  have hNmul : max R (max D.r L) ≤ N := max_le hNR hNrL
  have hW_out : out + 1 + 4 * T ≤ scr := by dsimp [scr, encScrStart, encOutW, T]; omega
  have hW_work : workScr + fqPowScrW E D.r L ≤ W := by
    dsimp [W, encTotalW, workScr, scr, R, L, dW, labW]; omega
  have hW_mul : workScr + fqMulScrW D.r L ≤ W := by
    have := fqMulScrW_le_fqPowScrW E D.r L; omega
  have hW_add : workScr + 5 * L + 2 ≤ W := by
    have := fqMulScrW_ge_nine_add_three D.r L hr hL; omega
  have hW_wFlag : wFlag < W := by dsimp [wFlag]; omega
  have hW_reg : ∀ m ≤ 14, scr + m * R ≤ wFlag := fun m hm => by
    have : m * R ≤ 14 * R := Nat.mul_le_mul_right R hm
    dsimp [wFlag]; omega
  have hW_reg_lt : ∀ m ≤ 14, scr + m * R ≤ W := fun m hm => by
    have := hW_reg m hm; omega
  have hW_reg_plus : ∀ m ≤ 13, scr + m * R + R ≤ W := fun m hm => by
    have := hW_reg_lt (m + 1) (by omega)
    rw [show scr + m * R + R = scr + (m + 1) * R by ring]
    exact this
  have hW_reg_w : ∀ m ≤ 13, scr + m * R + R ≤ wFlag := fun m hm => by
    have := hW_reg (m + 1) (by omega)
    rw [show scr + m * R + R = scr + (m + 1) * R by ring]
    exact this
  have hscr_le_W : scr ≤ W := by have := hW_reg 0 (by omega); omega
  have hreg_disj : ∀ a b : ℕ, a ≠ b → a * R + R ≤ b * R ∨ b * R + R ≤ a * R := fun a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · left; calc a * R + R = (a + 1) * R := by ring
                 _ ≤ b * R := Nat.mul_le_mul_right R h
    · right; calc b * R + R = (b + 1) * R := by ring
                  _ ≤ a * R := Nat.mul_le_mul_right R h
  have hscr_disj : ∀ a b : ℕ, a ≠ b → scr + a * R + R ≤ scr + b * R ∨ scr + b * R + R ≤ scr + a * R := fun a b hab => by
    rcases hreg_disj a b hab with h | h <;> [left; right] <;> omega
  have hscr_rfl : encScrStart D.r dW labW = scr := rfl
  have hR_rfl : D.r * (dW + 2) = R := rfl
  have hout_rfl : encOutStart D.r dW labW = out := rfl
  have hT_rfl : (D.r + 1) * labW = T := rfl
  have hw_rfl : scr + 14 * R = wFlag := rfl
  have hwk_rfl : scr + 14 * R + 1 = workScr := rfl
  have h1R_rfl : scr + R = scr + 1 * R := by omega
  simp only [bwdComp, List.append_assoc, List.mem_append, List.mem_singleton] at hop
  rw [hscr_rfl, hR_rfl, hout_rfl, hT_rfl, hw_rfl, hwk_rfl, h1R_rfl] at hop
  rcases hop with rfl | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inl ⟨rfl, by have := hW_out; dsimp [wFlag]; omega, hW_wFlag, by dsimp [wFlag]; omega⟩)
  · exact copyFromOutTagOps_valid hNrd hdLab (by omega) (by have := hW_reg_plus 0 (by omega); omega) (Or.inl (by omega)) op h
  · exact copyFromOutTagOps_valid hNrd hdLab (by omega) (by have := hW_reg_plus 1 (by omega); omega) (Or.inl (by omega)) op h
  · exact copyFromOutTagOps_valid hNrd hdLab (by omega) (by have := hW_reg_plus 2 (by omega); omega) (Or.inl (by omega)) op h
  · exact copyFromOutTagOps_valid hNrd hdLab (by omega) (by have := hW_reg_plus 3 (by omega); omega) (Or.inl (by omega)) op h
  · exact fqMulOps_valid (negFList D) hNmul hL hr
      (by have := hW_reg_plus 3 (by omega); omega) (by have := hW_reg_plus 2 (by omega); omega)
      (by have := hW_reg_plus 4 (by omega); omega) hW_mul
      (Or.inl (by have := hW_reg_w 3 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_w 2 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_w 4 (by omega); dsimp [workScr]; omega)) op h
  · exact fqMulOps_valid (negFList D) hNmul hL hr
      (by have := hW_reg_plus 0 (by omega); omega) (by have := hW_reg_plus 1 (by omega); omega)
      (by have := hW_reg_plus 5 (by omega); omega) hW_mul
      (Or.inl (by have := hW_reg_w 0 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_w 1 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_w 5 (by omega); dsimp [workScr]; omega)) op h
  · exact fqMulOps_valid (negFList D) hNmul hL hr
      (by have := hW_reg_plus 0 (by omega); omega) (by have := hW_reg_plus 4 (by omega); omega)
      (by have := hW_reg_plus 6 (by omega); omega) hW_mul
      (Or.inl (by have := hW_reg_w 0 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_w 4 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_w 6 (by omega); dsimp [workScr]; omega)) op h
  · exact fqAddOps_valid hNrL hL
      (by have := hW_reg_plus 6 (by omega); omega) (by have := hW_reg_plus 2 (by omega); omega)
      (by have := hW_reg_plus 7 (by omega); omega) hW_add
      (hscr_disj 6 2 (by omega)) (hscr_disj 6 7 (by omega))
      (Or.inl (by have := hW_reg_w 6 (by omega); dsimp [workScr]; omega))
      (hscr_disj 2 7 (by omega))
      (Or.inl (by have := hW_reg_w 2 (by omega); dsimp [workScr]; omega))
      (Or.inl (by have := hW_reg_w 7 (by omega); dsimp [workScr]; omega)) op h
  · exact muxCopyOps_valid hNR hW_wFlag
      (by have := hW_reg_plus 5 (by omega); omega) (by have := hW_reg_plus 1 (by omega); omega)
      (by have := hW_reg_plus 8 (by omega); omega)
      (Or.inr (by have := hW_reg_w 5 (by omega); dsimp [wFlag]; omega))
      (Or.inr (by have := hW_reg_w 1 (by omega); dsimp [wFlag]; omega))
      (Or.inr (by have := hW_reg_w 8 (by omega); dsimp [wFlag]; omega))
      (hscr_disj 5 8 (by omega)) (hscr_disj 1 8 (by omega)) op h
  · exact muxCopyOps_valid hNR hW_wFlag
      (by have := hW_reg_plus 7 (by omega); omega) (by have := hW_reg_plus 4 (by omega); omega)
      (by have := hW_reg_plus 9 (by omega); omega)
      (Or.inr (by have := hW_reg_w 7 (by omega); dsimp [wFlag]; omega))
      (Or.inr (by have := hW_reg_w 4 (by omega); dsimp [wFlag]; omega))
      (Or.inr (by have := hW_reg_w 9 (by omega); dsimp [wFlag]; omega))
      (hscr_disj 7 9 (by omega)) (hscr_disj 4 9 (by omega)) op h
  · exact ctrlCopyOps_valid hNR hW_wFlag
      (by have := hW_reg_plus 1 (by omega); omega) (by have := hW_reg_plus 10 (by omega); omega)
      (Or.inr (by have := hW_reg_w 1 (by omega); dsimp [wFlag]; omega))
      (Or.inr (by have := hW_reg_w 10 (by omega); dsimp [wFlag]; omega))
      (hscr_disj 1 10 (by omega)) op h
  · exact muxCopyOps_valid hNR hW_wFlag
      (by have := hW_reg_plus 4 (by omega); omega) (by have := hW_reg_plus 2 (by omega); omega)
      (by have := hW_reg_plus 11 (by omega); omega)
      (Or.inr (by have := hW_reg_w 4 (by omega); dsimp [wFlag]; omega))
      (Or.inr (by have := hW_reg_w 2 (by omega); dsimp [wFlag]; omega))
      (Or.inr (by have := hW_reg_w 11 (by omega); dsimp [wFlag]; omega))
      (hscr_disj 4 11 (by omega)) (hscr_disj 2 11 (by omega)) op h

lemma bwdComp_wires (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let inW := encInW D.r dW
    ∀ op ∈ bwdComp (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p),
      opAllWires (fun k => ¬ (k < inW)) op := by
  intro dW labW L inW op hop
  set R := D.r * L
  set out := encOutStart D.r dW labW
  set T := (D.r + 1) * labW
  set scr := encScrStart D.r dW labW
  set wFlag := scr + 14 * R
  set workScr := scr + 14 * R + 1
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hdLab : dW ≤ labW := digitW_le_labW D
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNrd : max D.r dW ≤ N := max_le (le_trans (Nat.le_mul_of_pos_right D.r hL) hNR) (le_trans (le_trans hdL (Nat.le_mul_of_pos_left L hr)) hNR)
  have hNrL : max D.r L ≤ N := max_le (le_trans (Nat.le_mul_of_pos_right D.r hL) hNR) (le_trans (Nat.le_mul_of_pos_left L hr) hNR)
  have hNmul : max R (max D.r L) ≤ N := max_le hNR hNrL
  have hin_le_out : inW ≤ out := by dsimp [out, encOutStart]; exact le_max_left _ _
  have hout_le_scr : out ≤ scr := by dsimp [scr, encScrStart]; exact Nat.le_add_right _ _
  have hge_in : ∀ k, inW ≤ k → ¬ (k < inW) := fun k hk hlt => by omega
  have hreg_out : ∀ m, ∀ i < R, ¬ (scr + m * R + i < inW) := fun m i _ => hge_in _ (by omega)
  have hwk_out : ∀ k, ¬ (workScr + k < inW) := fun k => hge_in _ (by dsimp [workScr]; omega)
  have hw_out : ¬ (wFlag < inW) := hge_in _ (by dsimp [wFlag]; omega)
  have htag_out : ∀ o, out ≤ o → ∀ k < T, ¬ (o + k < inW) := fun o ho k _ => hge_in _ (by omega)
  have hscr_rfl : encScrStart D.r dW labW = scr := rfl
  have hR_rfl : D.r * (dW + 2) = R := rfl
  have hout_rfl : encOutStart D.r dW labW = out := rfl
  have hT_rfl : (D.r + 1) * labW = T := rfl
  have hw_rfl : scr + 14 * R = wFlag := rfl
  have hwk_rfl : scr + 14 * R + 1 = workScr := rfl
  have hreg_out0 : ∀ i < R, ¬ (scr + i < inW) := fun i _ => hge_in _ (by omega)
  have h1R_rfl : scr + R = scr + 1 * R := by omega
  simp only [bwdComp, List.append_assoc, List.mem_append, List.mem_singleton] at hop
  rw [hscr_rfl, hR_rfl, hout_rfl, hT_rfl, hw_rfl, hwk_rfl, h1R_rfl] at hop
  rcases hop with rfl | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inl ⟨rfl, hge_in out (by omega), hw_out⟩)
  · exact copyFromOutTagOps_wires hNrd hdLab (htag_out _ (by omega)) hreg_out0 op h
  · exact copyFromOutTagOps_wires hNrd hdLab (htag_out _ (by omega)) (hreg_out 1) op h
  · exact copyFromOutTagOps_wires hNrd hdLab (htag_out _ (by omega)) (hreg_out 2) op h
  · exact copyFromOutTagOps_wires hNrd hdLab (htag_out _ (by omega)) (hreg_out 3) op h
  · exact fqMulOps_wires (negFList D) hNmul hr (hreg_out 3) (hreg_out 2) (hreg_out 4) (fun k _ => hwk_out k) op h
  · exact fqMulOps_wires (negFList D) hNmul hr hreg_out0 (hreg_out 1) (hreg_out 5) (fun k _ => hwk_out k) op h
  · exact fqMulOps_wires (negFList D) hNmul hr hreg_out0 (hreg_out 4) (hreg_out 6) (fun k _ => hwk_out k) op h
  · exact fqAddOps_wires hNrL (hreg_out 6) (hreg_out 2) (hreg_out 7) (fun k _ => hwk_out k) op h
  · exact muxCopyOps_wires hNR hw_out (hreg_out 5) (hreg_out 1) (hreg_out 8) op h
  · exact muxCopyOps_wires hNR hw_out (hreg_out 7) (hreg_out 4) (hreg_out 9) op h
  · exact ctrlCopyOps_wires hNR hw_out (fun i hi => ⟨hreg_out 1 i hi, hreg_out 10 i hi⟩) op h
  · exact muxCopyOps_wires hNR hw_out (hreg_out 4) (hreg_out 2) (hreg_out 11) op h

lemma bwdCopyIn_valid (D : FieldData) {N E : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) E) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let W := encTotalW E D.r dW labW
    ∀ op ∈ bwdCopyIn (List.range N) D.r dW labW, ValidOp W op := by
  intro dW labW L W op hop
  set R := D.r * L
  set scr := encScrStart D.r dW labW
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNrd : max D.r dW ≤ N := max_le (le_trans (Nat.le_mul_of_pos_right D.r hL) hNR) (le_trans (le_trans hdL (Nat.le_mul_of_pos_left L hr)) hNR)
  have hin_le_scr : encInW D.r dW ≤ scr := by dsimp [scr, encScrStart, encOutStart]; omega
  have h15R : scr + 15 * R ≤ W := by dsimp [W, encTotalW, scr, R, L, dW]; omega
  have hW_reg : ∀ m ≤ 14, scr + m * R + R ≤ W := fun m hm => by
    have hm1 : m * R + R = (m + 1) * R := by ring
    have hm15 : (m + 1) * R ≤ 15 * R := Nat.mul_le_mul_right R (by omega)
    omega
  have hreg_disj : ∀ m, 4 * D.r * dW ≤ scr + m * R := fun m => by
    change encInW D.r dW ≤ scr + m * R; omega
  have hin_bound : ∀ e ≤ 3, (e + 1) * D.r * dW ≤ 4 * D.r * dW := fun e he =>
    Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
  have hscr_rfl : encScrStart D.r dW labW = scr := rfl
  have hR_rfl : D.r * (dW + 2) = R := rfl
  simp only [bwdCopyIn, List.mem_append] at hop
  rw [hscr_rfl, hR_rfl] at hop
  rcases hop with ((h | h) | h) | h
  · exact copyOutInRegOps_valid hNrd hdL (by have := hin_bound 0 (by omega); have := hreg_disj 8; omega)
      (by have := hW_reg 8 (by omega); dsimp [R] at *; omega) op h
  · exact copyOutInRegOps_valid hNrd hdL (by have := hin_bound 1 (by omega); have := hreg_disj 9; omega)
      (by have := hW_reg 9 (by omega); dsimp [R] at *; omega) op h
  · exact copyOutInRegOps_valid hNrd hdL (by have := hin_bound 2 (by omega); have := hreg_disj 10; omega)
      (by have := hW_reg 10 (by omega); dsimp [R] at *; omega) op h
  · exact copyOutInRegOps_valid hNrd hdL (by have := hin_bound 3 (by omega); have := hreg_disj 11; omega)
      (by have := hW_reg 11 (by omega); dsimp [R] at *; omega) op h

lemma bwdOps_valid (D : FieldData) {N E : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) E) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let W := encTotalW E D.r dW labW
    ∀ op ∈ bwdOps (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p), ValidOp W op := by
  intro dW labW L W op hop
  simp only [bwdOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h | h) | h
  · exact bwdComp_valid D hN op h
  · exact bwdCopyIn_valid D hN op h
  · exact bwdComp_valid D hN op h

set_option maxHeartbeats 700000 in
lemma bwdOps_eval (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N)
    (g : D.G) (s : ℕ → Bool)
    (hs_in0 : ∀ k, k < encInW D.r D.digitW → s k = false)
    (hs_out : ∀ k (hk : k < encOutW D.r D.labW), s (encOutStart D.r D.digitW D.labW + k) = preMidCode D (encClassMap D g) ⟨k, by dsimp [encOutW] at hk ⊢; omega⟩)
    (hs_scr0 : ∀ k, encScrStart D.r D.digitW D.labW ≤ k → s k = false) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let inW := encInW D.r dW
    let st := evalOps (bwdOps (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p)) s
    (∀ k, inW ≤ k → st k = s k) ∧
    (∀ k (hk : k < inW), st k = D.inCode g ⟨k, hk⟩) := by
  intro dW labW L inW
  set E := (D.q - 2).bits.length
  set R := D.r * L
  set out := encOutStart D.r dW labW
  set outW := encOutW D.r labW
  set T := (D.r + 1) * labW
  set scr := encScrStart D.r dW labW
  set wFlag := scr + 14 * R
  set workScr := scr + 14 * R + 1
  set M := D.p
  set K := 2 ^ L - D.p
  set W := encTotalW E D.r dW labW
  have hr : 1 ≤ D.r := D.hr
  have hdW1 : 1 ≤ dW := digitW_pos D
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hdLab : dW ≤ labW := digitW_le_labW D
  have hLab0 : 0 < labW := Nat.le_trans hdW1 hdLab
  have hM1 : 1 ≤ M := D.hp.pos
  have hML : 2 * M < 2 ^ L := two_mul_p_lt_pow_L D
  have hK : K = 2 ^ L - M := rfl
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hLr : D.r ≤ R := Nat.le_mul_of_pos_right D.r hL
  have hLL : L ≤ R := Nat.le_mul_of_pos_left L hr
  have hNrd : max D.r dW ≤ N := max_le (le_trans hLr hNR) (le_trans (le_trans hdL hLL) hNR)
  have hNrL : max D.r L ≤ N := max_le (le_trans hLr hNR) (le_trans hLL hNR)
  have hNmul : max R (max D.r L) ≤ N := max_le hNR hNrL
  have hW_out : out + 1 + 4 * T ≤ scr := by dsimp [scr, encScrStart, encOutW, T]; omega
  have hW_work : workScr + fqPowScrW E D.r L ≤ W := by
    dsimp [W, encTotalW, workScr, scr, R, L, dW, labW, E]; omega
  have hW_mul : workScr + fqMulScrW D.r L ≤ W := by
    have := fqMulScrW_le_fqPowScrW E D.r L; omega
  have hW_add : workScr + 5 * L + 2 ≤ W := by
    have := fqMulScrW_ge_nine_add_three D.r L hr hL; omega
  have h15R : scr + 15 * R ≤ W := by dsimp [W, encTotalW, scr, R, L, dW]; omega
  have hW_reg : ∀ m ≤ 14, scr + m * R + R ≤ W := fun m hm => by
    have hm1 : m * R + R = (m + 1) * R := by ring
    have hm15 : (m + 1) * R ≤ 15 * R := Nat.mul_le_mul_right R (by omega)
    omega
  have hscr_reg : ∀ m ≤ 14, scr + m * R ≤ wFlag := fun m hm => by
    have : m * R ≤ 14 * R := Nat.mul_le_mul_right R hm
    dsimp [wFlag]; omega
  have hreg_disj : ∀ a b : ℕ, a ≠ b → a * R + R ≤ b * R ∨ b * R + R ≤ a * R := fun a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    · left; calc a * R + R = (a + 1) * R := by ring
                 _ ≤ b * R := Nat.mul_le_mul_right R h
    · right; calc b * R + R = (b + 1) * R := by ring
                  _ ≤ a * R := Nat.mul_le_mul_right R h
  have hscr_disj : ∀ a b : ℕ, a ≠ b → scr + a * R + R ≤ scr + b * R ∨ scr + b * R + R ≤ scr + a * R := fun a b hab => by
    rcases hreg_disj a b hab with h | h <;> [left; right] <;> omega
  let mat : Matrix (Fin 2) (Fin 2) D.Fq := g
  let a := mat 0 0
  let b := mat 0 1
  let c := mat 1 0
  let d := mat 1 1
  let xVal : D.Fq := if c = 0 then 0 else a * c⁻¹
  let xa : D.Fq := (encClassMap D g).2.1.1
  let xd : D.Fq := (encClassMap D g).2.1.2
  let xb : D.Fq := (encClassMap D g).2.2
  have hpre_val : ∀ k (hk : k < outW), s (out + k) =
      if h0 : k < 1 + T then cosetCode D (encClassMap D g).1 ⟨k, h0⟩
      else if h1 : k - (1 + T) < T then D.tagCode (.inl xa) ⟨k - (1 + T), h1⟩
      else if h2 : k - (1 + 2 * T) < T then D.tagCode (.inl xd) ⟨k - (1 + 2 * T), h2⟩
      else D.tagCode (.inl xb) ⟨k - (1 + 3 * T), by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ := fun k hk => by
    rw [hs_out k hk]
    dsimp only [preMidCode, preMidInnerCode, appendCode]
    change Fin.append (cosetCode D (encClassMap D g).1)
        (Fin.append (Fin.append (D.tagCode (.inl xa)) (D.tagCode (.inl xd))) (D.tagCode (.inl xb)))
        ⟨k, by dsimp [outW, encOutW, labW] at hk ⊢; omega⟩ = _
    by_cases h0 : k < 1 + T
    · have hL0 : (⟨k, by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ : Fin ((1 + T) + ((T + T) + T))) =
          Fin.castAdd ((T + T) + T) ⟨k, h0⟩ := rfl
      rw [hL0, Fin.append_left, dif_pos h0]
    · simp only [h0, ↓reduceDIte]
      have hR0 : (⟨k, by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ : Fin ((1 + T) + ((T + T) + T))) =
          Fin.natAdd (1 + T) ⟨k - (1 + T), by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ := by ext; simp; omega
      rw [hR0, Fin.append_right]
      by_cases h1 : k - (1 + T) < T
      · simp only [h1, ↓reduceDIte]
        have hL1 : (⟨k - (1 + T), by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ : Fin ((T + T) + T)) = Fin.castAdd T ⟨k - (1 + T), by omega⟩ := rfl
        rw [hL1, Fin.append_left]
        have hL2 : (⟨k - (1 + T), by omega⟩ : Fin (T + T)) = Fin.castAdd T ⟨k - (1 + T), h1⟩ := rfl
        rw [hL2, Fin.append_left]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k - (1 + 2 * T) < T
        · simp only [h2, ↓reduceDIte]
          have hL1 : (⟨k - (1 + T), by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ : Fin ((T + T) + T)) = Fin.castAdd T ⟨k - (1 + T), by omega⟩ := rfl
          rw [hL1, Fin.append_left]
          have hR2 : (⟨k - (1 + T), by omega⟩ : Fin (T + T)) = Fin.natAdd T ⟨k - (1 + 2 * T), h2⟩ := by ext; simp; omega
          rw [hR2, Fin.append_right]
        · simp only [h2, ↓reduceDIte]
          have hR1 : (⟨k - (1 + T), by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ : Fin ((T + T) + T)) =
              Fin.natAdd (T + T) ⟨k - (1 + 3 * T), by dsimp [outW, encOutW, T, labW] at hk ⊢; omega⟩ := by ext; simp; omega
          rw [hR1, Fin.append_right]
  have hs_out0 : s out = decide (c ≠ 0) := by
    have hk0 : 0 < outW := by dsimp [outW, encOutW]; omega
    rw [show out = out + 0 by omega, hpre_val 0 hk0, dif_pos (by omega), cosetCode_bit D _ 0 (by omega), if_pos rfl]
    dsimp [encClassMap, c, mat]; by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0 <;> simp [hc]
  have hs_out_x : ∀ j < D.r, ∀ i < dW, s (out + 1 + (j + 1) * labW + i) = (D.digit xVal j).testBit i := fun j hj i hi => by
    have hk : 1 + (j + 1) * labW + i < 1 + T := by
      have h1 : (j + 1) * labW + i < (j + 2) * labW := by
        have := lt_of_lt_of_le hi hdLab
        calc (j + 1) * labW + i < (j + 1) * labW + labW := by omega
             _ = (j + 2) * labW := by ring
      have h2 : (j + 2) * labW ≤ (D.r + 1) * labW := Nat.mul_le_mul_right labW (by omega)
      dsimp [T]; omega
    have hkW : 1 + (j + 1) * labW + i < outW := by dsimp [outW, encOutW, T]; omega
    rw [show out + 1 + (j + 1) * labW + i = out + (1 + (j + 1) * labW + i) by omega,
      hpre_val _ hkW, dif_pos hk, cosetCode_bit D _ _ hk, if_neg (by omega)]
    have hge_l : ¬ ((j + 1) * labW + i < labW) := by
      have : labW ≤ (j + 1) * labW := Nat.le_mul_of_pos_left labW (by omega)
      omega
    have hdiv : ((j + 1) * labW + i) / labW - 1 = j := by
      rw [add_comm ((j + 1) * labW) i, Nat.add_mul_div_right _ _ hLab0, Nat.div_eq_of_lt (lt_of_lt_of_le hi hdLab)]; omega
    have hmod : ((j + 1) * labW + i) % labW = i := by
      rw [add_comm ((j + 1) * labW) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi hdLab)]
    rw [show 1 + (j + 1) * labW + i - 1 = (j + 1) * labW + i by omega, if_neg hge_l, hdiv, hmod]
    dsimp [encClassMap, xVal, mat, a, c]; by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0 <;> simp [hc, digit_zero]
  have hs_out_tag : ∀ (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 3) (x : D.Fq),
      (if m = 1 then x = xa else if m = 2 then x = xd else x = xb) →
      ∀ j < D.r, ∀ i < dW, s (out + 1 + m * T + (j + 1) * labW + i) = (D.digit x j).testBit i := fun m hm x hx j hj i hi => by
    have hkT : (j + 1) * labW + i < T := by
      have h1 : (j + 1) * labW + i < (j + 2) * labW := by
        have := lt_of_lt_of_le hi hdLab
        calc (j + 1) * labW + i < (j + 1) * labW + labW := by omega
             _ = (j + 2) * labW := by ring
      have h2 : (j + 2) * labW ≤ (D.r + 1) * labW := Nat.mul_le_mul_right labW (by omega)
      exact lt_of_lt_of_le h1 h2
    have hkW : 1 + m * T + (j + 1) * labW + i < outW := by
      have : m * T + ((j + 1) * labW + i) < 4 * T := by
        have : m * T + T = (m + 1) * T := by ring
        have : (m + 1) * T ≤ 4 * T := Nat.mul_le_mul_right T (by omega)
        omega
      dsimp [outW, encOutW]; omega
    have hmT_ge : T ≤ m * T := Nat.le_mul_of_pos_left T (by omega)
    rw [show out + 1 + m * T + (j + 1) * labW + i = out + (1 + m * T + (j + 1) * labW + i) by omega,
      hpre_val _ hkW, dif_neg (by omega)]
    have hge_l : ¬ ((j + 1) * labW + i < labW) := by
      have : labW ≤ (j + 1) * labW := Nat.le_mul_of_pos_left labW (by omega); omega
    have hdiv : ((j + 1) * labW + i) / labW - 1 = j := by
      rw [add_comm ((j + 1) * labW) i, Nat.add_mul_div_right _ _ hLab0, Nat.div_eq_of_lt (lt_of_lt_of_le hi hdLab)]; omega
    have hmod : ((j + 1) * labW + i) % labW = i := by
      rw [add_comm ((j + 1) * labW) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi hdLab)]
    rcases hm with ⟨hm1, hm3⟩
    interval_cases m
    · rw [if_pos rfl] at hx; subst hx
      have hsub : (⟨1 + 1 * T + (j + 1) * labW + i - (1 + T), by dsimp [T, labW] at *; omega⟩ : Fin ((D.r + 1) * D.labW)) =
          ⟨(j + 1) * labW + i, hkT⟩ := by ext; dsimp [T, labW]; omega
      rw [dif_pos (by omega), hsub, tagCode_inl_bit D _ _ hkT, if_neg hge_l, hdiv, hmod]
    · rw [if_neg (by omega), if_pos rfl] at hx; subst hx
      have hsub : (⟨1 + 2 * T + (j + 1) * labW + i - (1 + 2 * T), by dsimp [T, labW] at *; omega⟩ : Fin ((D.r + 1) * D.labW)) =
          ⟨(j + 1) * labW + i, hkT⟩ := by ext; dsimp [T, labW]; omega
      rw [dif_neg (by omega), dif_pos (by omega), hsub, tagCode_inl_bit D _ _ hkT, if_neg hge_l, hdiv, hmod]
    · rw [if_neg (by omega), if_neg (by omega)] at hx; subst hx
      have hsub : (⟨1 + 3 * T + (j + 1) * labW + i - (1 + 3 * T), by dsimp [T, labW] at *; omega⟩ : Fin ((D.r + 1) * D.labW)) =
          ⟨(j + 1) * labW + i, hkT⟩ := by ext; dsimp [T, labW]; omega
      rw [dif_neg (by omega), dif_neg (by omega), hsub, tagCode_inl_bit D _ _ hkT, if_neg hge_l, hdiv, hmod]
  let regVal (st : ℕ → Bool) (m : ℕ) (x : D.Fq) : Prop :=
    ∀ j < D.r, ∀ i < L, st (scr + m * R + j * L + i) = (D.digit x j).testBit i
  have hj_lt_R : ∀ j < D.r, ∀ i < L, j * L + i < R := fun j hj i hi => by
    calc j * L + i < j * L + L := by omega
         _ = (j + 1) * L := by ring
         _ ≤ R := Nat.mul_le_mul_right L hj
  -- Step 1: [opCnot out wFlag]
  obtain ⟨st1, hst1_def⟩ : ∃ st, evalOps [opCnot out wFlag] s = st := ⟨_, rfl⟩
  have hst1 : ∀ k, st1 k = if k = wFlag then xor (s wFlag) (s out) else s k := fun k => by
    rw [← hst1_def]; simp [evalOp, Function.update_apply]
  have hst1_w : st1 wFlag = decide (c ≠ 0) := by
    rw [hst1 wFlag, if_pos rfl, hs_scr0 wFlag (by dsimp [wFlag]; omega), Bool.false_xor, hs_out0]
  -- Step 2..5: copyFromOutTagOps into 0..3 * R
  have h1T : (D.r + 1) * labW ≤ 4 * T := by dsimp [T]; omega
  obtain ⟨st2, hst2_def⟩ : ∃ st, evalOps (copyFromOutTagOps (List.range N) D.r dW labW (out + 1) scr) st1 = st := ⟨_, rfl⟩
  have hst2 := by
    simpa [hst2_def] using copyFromOutTagOps_eval (N := N) (r := D.r) (dW := dW) (labW := labW)
      (srcTag := out + 1) (dst := scr) hNrd hdLab (Or.inl (by dsimp [T] at hW_out h1T ⊢; omega)) st1
  obtain ⟨st3, hst3_def⟩ : ∃ st, evalOps (copyFromOutTagOps (List.range N) D.r dW labW (out + 1 + T) (scr + R)) st2 = st := ⟨_, rfl⟩
  have hst3 := by
    simpa [hst3_def] using copyFromOutTagOps_eval (N := N) (r := D.r) (dW := dW) (labW := labW)
      (srcTag := out + 1 + T) (dst := scr + R) hNrd hdLab (Or.inl (by dsimp [T] at hW_out h1T ⊢; omega)) st2
  obtain ⟨st4, hst4_def⟩ : ∃ st, evalOps (copyFromOutTagOps (List.range N) D.r dW labW (out + 1 + 2 * T) (scr + 2 * R)) st3 = st := ⟨_, rfl⟩
  have hst4 := by
    simpa [hst4_def] using copyFromOutTagOps_eval (N := N) (r := D.r) (dW := dW) (labW := labW)
      (srcTag := out + 1 + 2 * T) (dst := scr + 2 * R) hNrd hdLab (Or.inl (by dsimp [T] at hW_out h1T ⊢; omega)) st3
  obtain ⟨st5, hst5_def⟩ : ∃ st, evalOps (copyFromOutTagOps (List.range N) D.r dW labW (out + 1 + 3 * T) (scr + 3 * R)) st4 = st := ⟨_, rfl⟩
  have hst5 := by
    simpa [hst5_def] using copyFromOutTagOps_eval (N := N) (r := D.r) (dW := dW) (labW := labW)
      (srcTag := out + 1 + 3 * T) (dst := scr + 3 * R) hNrd hdLab (Or.inl (by dsimp [T] at hW_out h1T ⊢; omega)) st4
  have hRL_eq : D.r * (dW + 2) = R := rfl
  have hL_eq : dW + 2 = L := rfl
  rw [hRL_eq, hL_eq] at hst2 hst3 hst4 hst5
  have hst5_above : ∀ k, scr + 4 * R ≤ k → st5 k = if k = wFlag then decide (c ≠ 0) else false := fun k hk => by
    rw [hst5.1 k (by omega), hst4.1 k (by omega), hst3.1 k (by omega), hst2.1 k (by omega)]
    by_cases hkw : k = wFlag
    · subst hkw; rw [hst1_w, if_pos rfl]
    · rw [hst1 k, if_neg hkw, hs_scr0 k (by omega), if_neg hkw]
  have hscr_le_w : scr ≤ wFlag := by dsimp [wFlag]; omega
  have hout_tag_lt : ∀ m < 4, ∀ j < D.r, ∀ i < labW, out + 1 + m * T + (j + 1) * labW + i < scr := fun m hm j hj i hi => by
    have hj1 : (j + 1) * labW + i < T := by
      calc (j + 1) * labW + i < (j + 1) * labW + labW := Nat.add_lt_add_left hi _
        _ = (j + 2) * labW := by ring
        _ ≤ (D.r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
    have hm1 : (m + 1) * T ≤ 4 * T := Nat.mul_le_mul_right T (by omega)
    have hscr_eq : scr = out + 1 + 4 * T := by dsimp [scr, encScrStart, out, encOutW, T]; ring
    calc out + 1 + m * T + (j + 1) * labW + i
        < out + 1 + m * T + T := by omega
      _ = out + 1 + (m + 1) * T := by ring
      _ ≤ out + 1 + 4 * T := by omega
      _ = scr := hscr_eq.symm
  have hscr_reg_lt_w : ∀ m < 4, ∀ j < D.r, ∀ i < L, scr + m * R + j * L + i < wFlag := fun m hm j hj i hi => by
    have := hj_lt_R j hj i hi
    have hmR : (m + 1) * R = m * R + R := by ring
    have : (m + 1) * R ≤ 14 * R := Nat.mul_le_mul_right R (by omega)
    dsimp [wFlag]; omega
  have hst5_0 : regVal st5 0 xVal := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    have hlt_w := hscr_reg_lt_w 0 (by omega) j hj i hi
    rw [hst5.1 _ (by omega), hst4.1 _ (by omega), hst3.1 _ (by omega),
      show scr + 0 * R + j * L + i = scr + j * L + i by omega, hst2.2 j hj i hi]
    by_cases hid : i < dW
    · have hlt_scr := hout_tag_lt 0 (by omega) j hj i (lt_of_lt_of_le hid hdLab)
      rw [if_pos hid, hst1 _, if_neg (by omega), hs_scr0 _ (by omega), Bool.false_xor,
        hst1 _, if_neg (by omega), hs_out_x j hj i hid]
    · rw [if_neg hid, hst1 _, if_neg (by omega), hs_scr0 _ (by omega), digit_testBit_of_ge D xVal j i (not_lt.mp hid)]
  have hst5_1 : regVal st5 1 xa := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    have hlt_w := hscr_reg_lt_w 1 (by omega) j hj i hi
    rw [hst5.1 _ (by omega), hst4.1 _ (by omega),
      show scr + 1 * R + j * L + i = scr + R + j * L + i by omega, hst3.2 j hj i hi]
    by_cases hid : i < dW
    · have hlt_scr := hout_tag_lt 1 (by omega) j hj i (lt_of_lt_of_le hid hdLab)
      rw [if_pos hid, hst2.1 _ (by omega), hst1 _, if_neg (by omega), hs_scr0 _ (by omega), Bool.false_xor,
        hst2.1 _ (by dsimp [T] at hlt_scr ⊢; omega), hst1 _, if_neg (by omega),
        show out + 1 + T + (j + 1) * labW + i = out + 1 + 1 * T + (j + 1) * labW + i by ring,
        hs_out_tag 1 ⟨le_rfl, by omega⟩ xa (by simp) j hj i hid]
    · rw [if_neg hid, hst2.1 _ (by omega), hst1 _, if_neg (by omega), hs_scr0 _ (by omega),
        digit_testBit_of_ge D xa j i (not_lt.mp hid)]
  have hst5_2 : regVal st5 2 xd := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    have hlt_w := hscr_reg_lt_w 2 (by omega) j hj i hi
    rw [hst5.1 _ (by omega), hst4.2 j hj i hi]
    by_cases hid : i < dW
    · have hlt_scr := hout_tag_lt 2 (by omega) j hj i (lt_of_lt_of_le hid hdLab)
      rw [if_pos hid, hst3.1 _ (by omega), hst2.1 _ (by omega),
        hst1 _, if_neg (by omega), hs_scr0 _ (by omega), Bool.false_xor,
        hst3.1 _ (by dsimp [T] at hlt_scr ⊢; omega),
        hst2.1 _ (by dsimp [T] at hlt_scr ⊢; omega),
        hst1 _, if_neg (by omega),
        hs_out_tag 2 ⟨by omega, by omega⟩ xd (by simp) j hj i hid]
    · rw [if_neg hid, hst3.1 _ (by omega), hst2.1 _ (by omega), hst1 _, if_neg (by omega),
        hs_scr0 _ (by omega), digit_testBit_of_ge D xd j i (not_lt.mp hid)]
  have hst5_3 : regVal st5 3 xb := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    have hlt_w := hscr_reg_lt_w 3 (by omega) j hj i hi
    rw [hst5.2 j hj i hi]
    by_cases hid : i < dW
    · have hlt_scr := hout_tag_lt 3 (by omega) j hj i (lt_of_lt_of_le hid hdLab)
      rw [if_pos hid, hst4.1 _ (by omega), hst3.1 _ (by omega), hst2.1 _ (by omega),
        hst1 _, if_neg (by omega), hs_scr0 _ (by omega), Bool.false_xor,
        hst4.1 _ (by dsimp [T] at hlt_scr ⊢; omega),
        hst3.1 _ (by dsimp [T] at hlt_scr ⊢; omega),
        hst2.1 _ (by dsimp [T] at hlt_scr ⊢; omega),
        hst1 _, if_neg (by omega),
        hs_out_tag 3 ⟨by omega, by omega⟩ xb (by simp) j hj i hid]
    · rw [if_neg hid, hst4.1 _ (by omega), hst3.1 _ (by omega), hst2.1 _ (by omega),
        hst1 _, if_neg (by omega), hs_scr0 _ (by omega), digit_testBit_of_ge D xb j i (not_lt.mp hid)]
  have hst5_work0 : ∀ k, workScr ≤ k → st5 k = false := fun k hk => by
    rw [hst5_above k (by dsimp [workScr] at hk; omega), if_neg (by dsimp [wFlag, workScr] at hk ⊢; omega)]
  have hst5_w : st5 wFlag = decide (c ≠ 0) := by
    rw [hst5_above wFlag (by dsimp [wFlag]; omega), if_pos rfl]
  -- Step 6: fqMulOps -> 4*R = xb * xd
  obtain ⟨st6, hst6_def⟩ : ∃ st, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + 3 * R) (scr + 2 * R) (scr + 4 * R) workScr K L) st5 = st := ⟨_, rfl⟩
  have hst6_raw := by
    simpa [hst6_def] using fqMulOps_eval D (W := W)
      (aOff := scr + 3 * R) (bOff := scr + 2 * R) (dst := scr + 4 * R) (scr := workScr) (K := K) (L := L) hNmul hL
      (by have := hW_reg 3 (by omega); omega) (by have := hW_reg 2 (by omega); omega)
      (by have := hW_reg 4 (by omega); omega) hW_mul
      (hscr_disj 3 4 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 4 (by omega); omega))
      (hscr_disj 2 4 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 3 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 5 (by omega); omega))
      hML hK (D.digit xb) (D.digit xd) (fun j _ => digit_lt_p D xb j) (fun j _ => digit_lt_p D xd j) st5
      hst5_3 hst5_2 (fun k hk => hst5_work0 _ (by omega))
  have hst6_4 : regVal st6 4 (xb * xd) := by
    rcases hst6_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, polyEvalFq_digits] at hw_poly
    intro j hj i hi; have hji := hj_lt_R j hj i hi
    rw [hw_bit j hj i hi, hst5_above _ (by omega), if_neg (by dsimp [wFlag]; omega), Bool.false_xor,
      ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst6_pres : ∀ k, ¬ (scr + 4 * R ≤ k ∧ k < scr + 5 * R) → st6 k = st5 k := fun k hk => hst6_raw.1 k (by omega)
  -- Step 7: fqMulOps -> 5*R = xVal * xa
  obtain ⟨st7, hst7_def⟩ : ∃ st, evalOps (fqMulOps (List.range N) (negFList D) D.r scr (scr + R) (scr + 5 * R) workScr K L) st6 = st := ⟨_, rfl⟩
  have hst7_raw := by
    simpa [hst7_def] using fqMulOps_eval D (W := W)
      (aOff := scr) (bOff := scr + R) (dst := scr + 5 * R) (scr := workScr) (K := K) (L := L) hNmul hL
      (by have := hW_reg 0 (by omega); omega) (by have := hW_reg 1 (by omega); omega)
      (by have := hW_reg 5 (by omega); omega) hW_mul
      (by have := hscr_disj 0 5 (by omega); omega) (Or.inl (by dsimp [workScr]; omega))
      (by have := hscr_disj 1 5 (by omega); omega) (Or.inl (by dsimp [workScr]; have := hscr_reg 2 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 6 (by omega); omega))
      hML hK (D.digit xVal) (D.digit xa) (fun j _ => digit_lt_p D xVal j) (fun j _ => digit_lt_p D xa j) st6
      (fun j hj i hi => by
        have hji := hj_lt_R j hj i hi
        rw [hst6_pres _ (by omega), show scr + j * L + i = scr + 0 * R + j * L + i by omega]
        exact hst5_0 j hj i hi)
      (fun j hj i hi => by
        have hji := hj_lt_R j hj i hi
        rw [hst6_pres _ (by omega), show scr + R + j * L + i = scr + 1 * R + j * L + i by omega]
        exact hst5_1 j hj i hi)
      (fun k hk => by rw [hst6_pres _ (by dsimp [workScr]; omega)]; exact hst5_work0 _ (by omega))
  have hst7_5 : regVal st7 5 (xVal * xa) := by
    rcases hst7_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, polyEvalFq_digits] at hw_poly
    intro j hj i hi; have hji := hj_lt_R j hj i hi
    rw [hw_bit j hj i hi, hst6_pres _ (by omega), hst5_above _ (by omega),
      if_neg (by dsimp [wFlag]; omega), Bool.false_xor, ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst7_pres : ∀ k, ¬ (scr + 5 * R ≤ k ∧ k < scr + 6 * R) → st7 k = st6 k := fun k hk => hst7_raw.1 k (by omega)
  -- Step 8: fqMulOps -> 6*R = xVal * (xb * xd)
  obtain ⟨st8, hst8_def⟩ : ∃ st, evalOps (fqMulOps (List.range N) (negFList D) D.r scr (scr + 4 * R) (scr + 6 * R) workScr K L) st7 = st := ⟨_, rfl⟩
  have hst8_raw := by
    simpa [hst8_def] using fqMulOps_eval D (W := W)
      (aOff := scr) (bOff := scr + 4 * R) (dst := scr + 6 * R) (scr := workScr) (K := K) (L := L) hNmul hL
      (by have := hW_reg 0 (by omega); omega) (by have := hW_reg 4 (by omega); omega)
      (by have := hW_reg 6 (by omega); omega) hW_mul
      (by have := hscr_disj 0 6 (by omega); omega) (Or.inl (by dsimp [workScr]; omega))
      (hscr_disj 4 6 (by omega)) (Or.inl (by dsimp [workScr]; have := hscr_reg 5 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 7 (by omega); omega))
      hML hK (D.digit xVal) (D.digit (xb * xd)) (fun j _ => digit_lt_p D xVal j) (fun j _ => digit_lt_p D (xb * xd) j) st7
      (fun j hj i hi => by
        have hji := hj_lt_R j hj i hi
        rw [hst7_pres _ (by omega), hst6_pres _ (by omega), show scr + j * L + i = scr + 0 * R + j * L + i by omega]
        exact hst5_0 j hj i hi)
      (fun j hj i hi => by have hji := hj_lt_R j hj i hi; rw [hst7_pres _ (by omega)]; exact hst6_4 j hj i hi)
      (fun k hk => by rw [hst7_pres _ (by dsimp [workScr]; omega), hst6_pres _ (by dsimp [workScr]; omega)]; exact hst5_work0 _ (by omega))
  have hst8_6 : regVal st8 6 (xVal * (xb * xd)) := by
    rcases hst8_raw.2 with ⟨w, hw_lt, hw_poly, hw_bit⟩
    rw [polyEvalFq_digits, polyEvalFq_digits] at hw_poly
    intro j hj i hi; have hji := hj_lt_R j hj i hi
    rw [hw_bit j hj i hi, hst7_pres _ (by omega), hst6_pres _ (by omega),
      hst5_above _ (by omega), if_neg (by dsimp [wFlag]; omega), Bool.false_xor, ← hw_poly, digit_polyEvalFq D w hw_lt j hj]
  have hst8_pres : ∀ k, ¬ (scr + 6 * R ≤ k ∧ k < scr + 7 * R) → st8 k = st7 k := fun k hk => hst8_raw.1 k (by omega)
  -- Step 9: fqAddOps -> 7*R = xVal * (xb * xd) + xd
  obtain ⟨st9, hst9_def⟩ : ∃ st, evalOps (fqAddOps (List.range N) D.r (scr + 6 * R) (scr + 2 * R) (scr + 7 * R) workScr K L) st8 = st := ⟨_, rfl⟩
  have hst9_raw := by
    simpa [hst9_def] using fqAddOps_eval (W := W) (N := N) (r := D.r)
      (aOff := scr + 6 * R) (bOff := scr + 2 * R) (dst := scr + 7 * R) (scr := workScr) (K := K) (L := L) hNrL hL
      (by have := hW_reg 6 (by omega); omega) (by have := hW_reg 2 (by omega); omega)
      (by have := hW_reg 7 (by omega); omega) hW_add
      (hscr_disj 6 2 (by omega)) (hscr_disj 6 7 (by omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 7 (by omega); omega))
      (hscr_disj 2 7 (by omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 3 (by omega); omega))
      (Or.inl (by dsimp [workScr]; have := hscr_reg 8 (by omega); omega))
      hM1 hML hK (D.digit (xVal * (xb * xd))) (D.digit xd)
      (fun j _ => digit_lt_p D _ j) (fun j _ => digit_lt_p D _ j) st8
      hst8_6 (fun j hj i hi => by have hji := hj_lt_R j hj i hi; rw [hst8_pres _ (by omega), hst7_pres _ (by omega), hst6_pres _ (by omega)]; exact hst5_2 j hj i hi)
      (fun k hk => by rw [hst8_pres _ (by dsimp [workScr]; omega), hst7_pres _ (by dsimp [workScr]; omega),
        hst6_pres _ (by dsimp [workScr]; omega)]; exact hst5_work0 _ (by omega))
  have hst9_7 : regVal st9 7 (xVal * (xb * xd) + xd) := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst9_raw.2 j hj i hi, hst8_pres _ (by omega), hst7_pres _ (by omega), hst6_pres _ (by omega),
      hst5_above _ (by omega), if_neg (by dsimp [wFlag]; omega), Bool.false_xor]
    have hadd : polyEvalFq D (D.digit (xVal * (xb * xd))) + polyEvalFq D (D.digit xd) =
        polyEvalFq D (fun j => (D.digit (xVal * (xb * xd)) j + D.digit xd j) % D.p) :=
      polyEvalFq_add D _ _
    rw [polyEvalFq_digits, polyEvalFq_digits] at hadd
    have hdig := digit_polyEvalFq D (fun j => (D.digit (xVal * (xb * xd)) j + D.digit xd j) % D.p)
      (fun j _ => Nat.mod_lt _ D.hp.pos) j hj
    rw [← hadd] at hdig; rw [hdig]
  have hst9_pres : ∀ k, ¬ (scr + 7 * R ≤ k ∧ k < scr + 8 * R) → st9 k = st8 k := fun k hk => hst9_raw.1 k (by omega)
  have hst9_w : st9 wFlag = decide (c ≠ 0) := by
    rw [hst9_pres _ (by dsimp [wFlag]; omega), hst8_pres _ (by dsimp [wFlag]; omega),
      hst7_pres _ (by dsimp [wFlag]; omega), hst6_pres _ (by dsimp [wFlag]; omega), hst5_w]
  have hst9_above : ∀ k, scr + 8 * R ≤ k → st9 k = if k = wFlag then decide (c ≠ 0) else false := fun k hk => by
    rw [hst9_pres k (by omega), hst8_pres k (by omega), hst7_pres k (by omega),
      hst6_pres k (by omega), hst5_above k (by omega)]
  have hst9_1 : regVal st9 1 xa := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst9_pres _ (by omega), hst8_pres _ (by omega), hst7_pres _ (by omega), hst6_pres _ (by omega)]
    exact hst5_1 j hj i hi
  have hst9_2 : regVal st9 2 xd := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst9_pres _ (by omega), hst8_pres _ (by omega), hst7_pres _ (by omega), hst6_pres _ (by omega)]
    exact hst5_2 j hj i hi
  have hst9_4 : regVal st9 4 (xb * xd) := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst9_pres _ (by omega), hst8_pres _ (by omega), hst7_pres _ (by omega)]
    exact hst6_4 j hj i hi
  have hst9_5 : regVal st9 5 (xVal * xa) := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst9_pres _ (by omega), hst8_pres _ (by omega)]
    exact hst7_5 j hj i hi
  -- Algebraic identities recovering a, b, c, d from (xVal, xa, xd, xb)
  have h_a_id : (if c ≠ 0 then xVal * xa else xa) = a := by
    dsimp [xVal, xa, encClassMap, mat, a, c]
    by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0
    · simp [hc]
    · simp [hc, inv_mul_cancel₀ hc]
  have h_xbxd_id : xb * xd = if c = 0 then b else d := by
    have hxd_ne : xd ≠ 0 := encClassMap_d_ne_zero D g
    dsimp [xb, xd, encClassMap, mat, b, c, d] at hxd_ne ⊢
    by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0
    · rw [if_pos hc] at hxd_ne ⊢; rw [inv_mul_cancel_right₀ hxd_ne]; simp [hc]
    · rw [if_neg hc] at hxd_ne ⊢; rw [inv_mul_cancel_right₀ hxd_ne]; simp [hc]
  have h_b_id : (if c ≠ 0 then xVal * (xb * xd) + xd else xb * xd) = b := by
    rw [h_xbxd_id]
    dsimp [xVal, xd, encClassMap, mat, a, b, c, d]
    by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0
    · simp [hc]
    · simp [hc]
  have h_c_id : (if c ≠ 0 then xa else 0) = c := by
    dsimp [xa, encClassMap, mat, a, c]
    by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0 <;> simp [hc]
  have h_d_id : (if c ≠ 0 then xb * xd else xd) = d := by
    rw [h_xbxd_id]
    dsimp [xd, encClassMap, mat, c, d]
    by_cases hc : (g : Matrix (Fin 2) (Fin 2) D.Fq) 1 0 = 0 <;> simp [hc]
  -- Step 10..13: write a, b, c, d into registers 8..11
  obtain ⟨st10, hst10_def⟩ : ∃ st, evalOps (muxCopyOps (List.range N) wFlag (scr + 5 * R) (scr + R) (scr + 8 * R) R) st9 = st := ⟨_, rfl⟩
  have hst10_eval := by
    simpa [hst10_def] using muxCopyOps_eval (N := N) (ctrl := wFlag) (aOff := scr + 5 * R) (bOff := scr + R)
      (dst := scr + 8 * R) (len := R) hNR
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 5 (by omega); omega))
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 1 (by omega); omega))
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 8 (by omega); omega))
      (hscr_disj 5 8 (by omega)) (by have := hscr_disj 1 8 (by omega); omega) st9
  have hst10_8 : regVal st10 8 a := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst10_eval _, if_pos (by omega), hst9_above _ (by omega), if_neg (by dsimp [wFlag]; omega), Bool.false_xor, hst9_w]
    rw [show scr + 5 * R + (scr + 8 * R + j * L + i - (scr + 8 * R)) = scr + 5 * R + j * L + i by omega,
      show scr + R + (scr + 8 * R + j * L + i - (scr + 8 * R)) = scr + 1 * R + j * L + i by omega,
      hst9_5 j hj i hi, hst9_1 j hj i hi]
    rw [← h_a_id]; by_cases hc : c = 0 <;> simp [hc]
  have hst10_pres : ∀ k, ¬ (scr + 8 * R ≤ k ∧ k < scr + 9 * R) → st10 k = st9 k := fun k hk => by rw [hst10_eval k, if_neg (by omega)]
  obtain ⟨st11, hst11_def⟩ : ∃ st, evalOps (muxCopyOps (List.range N) wFlag (scr + 7 * R) (scr + 4 * R) (scr + 9 * R) R) st10 = st := ⟨_, rfl⟩
  have hst11_eval := by
    simpa [hst11_def] using muxCopyOps_eval (N := N) (ctrl := wFlag) (aOff := scr + 7 * R) (bOff := scr + 4 * R)
      (dst := scr + 9 * R) (len := R) hNR
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 7 (by omega); omega))
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 4 (by omega); omega))
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 9 (by omega); omega))
      (hscr_disj 7 9 (by omega)) (hscr_disj 4 9 (by omega)) st10
  have hst11_9 : regVal st11 9 b := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst11_eval _, if_pos (by omega), hst10_pres _ (by omega), hst9_above _ (by omega), if_neg (by dsimp [wFlag]; omega), Bool.false_xor,
      hst10_pres _ (by omega), hst9_w]
    rw [show scr + 7 * R + (scr + 9 * R + j * L + i - (scr + 9 * R)) = scr + 7 * R + j * L + i by omega,
      show scr + 4 * R + (scr + 9 * R + j * L + i - (scr + 9 * R)) = scr + 4 * R + j * L + i by omega,
      hst10_pres _ (by omega), hst9_7 j hj i hi, hst10_pres _ (by omega), hst9_4 j hj i hi]
    rw [← h_b_id]; by_cases hc : c = 0 <;> simp [hc]
  have hst11_pres : ∀ k, ¬ (scr + 9 * R ≤ k ∧ k < scr + 10 * R) → st11 k = st10 k := fun k hk => by rw [hst11_eval k, if_neg (by omega)]
  obtain ⟨st12, hst12_def⟩ : ∃ st, evalOps (ctrlCopyOps (List.range N) wFlag (scr + R) (scr + 10 * R) R) st11 = st := ⟨_, rfl⟩
  have hst12_eval := by
    simpa [hst12_def] using ctrlCopyOps_eval (N := N) (ctrl := wFlag) (src := scr + R) (dst := scr + 10 * R)
      (len := R) hNR
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 1 (by omega); omega))
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 10 (by omega); omega))
      (by simpa [R] using hscr_disj 1 10 (by omega)) st11
  have hst12_10 : regVal st12 10 c := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst12_eval _, if_pos (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega),
      hst9_above _ (by omega), if_neg (by dsimp [wFlag]; omega), Bool.false_xor,
      hst11_pres _ (by dsimp [wFlag]; omega), hst10_pres _ (by dsimp [wFlag]; omega), hst9_w]
    rw [show scr + R + (scr + 10 * R + j * L + i - (scr + 10 * R)) = scr + 1 * R + j * L + i by omega,
      hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_1 j hj i hi]
    conv_rhs => rw [← h_c_id]
    by_cases hc : c = 0 <;> simp [hc, digit_zero]
  have hst12_pres : ∀ k, ¬ (scr + 10 * R ≤ k ∧ k < scr + 11 * R) → st12 k = st11 k := fun k hk => by rw [hst12_eval k, if_neg (by omega)]
  obtain ⟨st13, hst13_def⟩ : ∃ st, evalOps (muxCopyOps (List.range N) wFlag (scr + 4 * R) (scr + 2 * R) (scr + 11 * R) R) st12 = st := ⟨_, rfl⟩
  have hst13_eval := by
    simpa [hst13_def] using muxCopyOps_eval (N := N) (ctrl := wFlag) (aOff := scr + 4 * R) (bOff := scr + 2 * R)
      (dst := scr + 11 * R) (len := R) hNR
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 4 (by omega); omega))
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 2 (by omega); omega))
      (Or.inr (by dsimp [wFlag]; have := hscr_reg 11 (by omega); omega))
      (hscr_disj 4 11 (by omega)) (hscr_disj 2 11 (by omega)) st12
  have hst13_11 : regVal st13 11 d := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst13_eval _, if_pos (by omega), hst12_pres _ (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega),
      hst9_above _ (by omega), if_neg (by dsimp [wFlag]; omega), Bool.false_xor,
      hst12_pres _ (by dsimp [wFlag]; omega), hst11_pres _ (by dsimp [wFlag]; omega), hst10_pres _ (by dsimp [wFlag]; omega), hst9_w]
    rw [show scr + 4 * R + (scr + 11 * R + j * L + i - (scr + 11 * R)) = scr + 4 * R + j * L + i by omega,
      show scr + 2 * R + (scr + 11 * R + j * L + i - (scr + 11 * R)) = scr + 2 * R + j * L + i by omega,
      hst12_pres _ (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_4 j hj i hi,
      hst12_pres _ (by omega), hst11_pres _ (by omega), hst10_pres _ (by omega), hst9_2 j hj i hi]
    rw [← h_d_id]; by_cases hc : c = 0 <;> simp [hc]
  have hst13_pres : ∀ k, ¬ (scr + 11 * R ≤ k ∧ k < scr + 12 * R) → st13 k = st12 k := fun k hk => by rw [hst13_eval k, if_neg (by omega)]
  have h_comp_eq : evalOps (bwdComp (List.range N) (negFList D) D.r dW labW K) s = st13 := by
    rw [← hst13_def, ← hst12_def, ← hst11_def, ← hst10_def, ← hst9_def, ← hst8_def,
      ← hst7_def, ← hst6_def, ← hst5_def, ← hst4_def, ← hst3_def, ← hst2_def, ← hst1_def]
    dsimp only [bwdComp, L, R, out, T, scr, wFlag, workScr]
    simp only [List.append_assoc, evalOps_append]
  clear hst13_def hst12_def hst11_def hst10_def hst9_def hst8_def
    hst7_def hst6_def hst5_def hst4_def hst3_def hst2_def hst1_def
  have hst13_8 : regVal st13 8 a := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst13_pres _ (by omega), hst12_pres _ (by omega), hst11_pres _ (by omega)]
    exact hst10_8 j hj i hi
  have hst13_9 : regVal st13 9 b := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst13_pres _ (by omega), hst12_pres _ (by omega)]
    exact hst11_9 j hj i hi
  have hst13_10 : regVal st13 10 c := fun j hj i hi => by
    have hji := hj_lt_R j hj i hi
    rw [hst13_pres _ (by omega)]
    exact hst12_10 j hj i hi
  -- Now Bennett uncomputation around bwdCopyIn!
  let inP : ℕ → Prop := fun k => k < inW
  have hcompV : ∀ op ∈ bwdComp (List.range N) (negFList D) D.r dW labW K, ValidOp W op := bwdComp_valid D hN
  have hcompW : ∀ op ∈ bwdComp (List.range N) (negFList D) D.r dW labW K, opAllWires (fun k => ¬ inP k) op := bwdComp_wires D hN
  have hin_e : ∀ e ≤ 3, (e + 1) * D.r * dW ≤ scr := fun e he => by
    have : (e + 1) * D.r * dW ≤ 4 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
    have h4 : 4 * D.r * dW = encInW D.r dW := rfl
    have hin_out : encInW D.r dW ≤ out := le_max_left _ _
    have hout_scr : out ≤ scr := by dsimp [scr, encScrStart]; omega
    omega
  obtain ⟨b1, hb1_def⟩ : ∃ st, evalOps (copyOutInRegOps (List.range N) 0 D.r dW (scr + 8 * R) L) st13 = st := ⟨_, rfl⟩
  have hb1 := by simpa [hb1_def] using copyOutInRegOps_eval (e := 0) (src := scr + 8 * R) (L := L) hNrd hdL (by have := hin_e 0 (by omega); omega) st13
  obtain ⟨b2, hb2_def⟩ : ∃ st, evalOps (copyOutInRegOps (List.range N) 1 D.r dW (scr + 9 * R) L) b1 = st := ⟨_, rfl⟩
  have hb2 := by simpa [hb2_def] using copyOutInRegOps_eval (e := 1) (src := scr + 9 * R) (L := L) hNrd hdL (by have := hin_e 1 (by omega); omega) b1
  obtain ⟨b3, hb3_def⟩ : ∃ st, evalOps (copyOutInRegOps (List.range N) 2 D.r dW (scr + 10 * R) L) b2 = st := ⟨_, rfl⟩
  have hb3 := by simpa [hb3_def] using copyOutInRegOps_eval (e := 2) (src := scr + 10 * R) (L := L) hNrd hdL (by have := hin_e 2 (by omega); omega) b2
  obtain ⟨b4, hb4_def⟩ : ∃ st, evalOps (copyOutInRegOps (List.range N) 3 D.r dW (scr + 11 * R) L) b3 = st := ⟨_, rfl⟩
  have hb4 := by simpa [hb4_def] using copyOutInRegOps_eval (e := 3) (src := scr + 11 * R) (L := L) hNrd hdL (by have := hin_e 3 (by omega); omega) b3
  have hcopy_eq : evalOps (bwdCopyIn (List.range N) D.r dW labW) st13 = b4 := by
    rw [← hb4_def, ← hb3_def, ← hb2_def, ← hb1_def]
    dsimp only [bwdCopyIn, L, R, scr]
    simp only [List.append_assoc, evalOps_append]
  clear hb4_def hb3_def hb2_def hb1_def
  have hcopy_out : ∀ k, ¬ inP k → evalOps (bwdCopyIn (List.range N) D.r dW labW) st13 k = st13 k := fun k hk => by
    dsimp [inP, inW, encInW] at hk
    have hk4 : 4 * D.r * dW ≤ k := not_lt.mp hk
    have hle01 : D.r * dW ≤ 2 * D.r * dW := Nat.mul_le_mul_right dW (Nat.le_mul_of_pos_left D.r (by omega))
    have hle12 : 2 * D.r * dW ≤ 3 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
    have hle23 : 3 * D.r * dW ≤ 4 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
    rw [hcopy_eq, hb4.1 k (fun _ => hk4),
      hb3.1 k (fun _ => le_trans hle23 hk4),
      hb2.1 k (fun _ => le_trans hle12 (le_trans hle23 hk4)),
      hb1.1 k (le_trans hle01 (le_trans hle12 (le_trans hle23 hk4)))]
  have hb := evalOps_bennett_at inP
    (bwdComp (List.range N) (negFList D) D.r dW labW K)
    (bwdCopyIn (List.range N) D.r dW labW) s hcompV hcompW
    (fun k hk => by rw [h_comp_eq]; exact hcopy_out k hk)
  refine ⟨fun k hk => by dsimp only [bwdOps]; exact hb.1 k (by simp [inP]; omega), fun k hk => ?_⟩
  dsimp only [bwdOps]
  rw [hb.2 k hk, h_comp_eq, hcopy_eq]
  have h_st13_in0 : ∀ m, m < inW → st13 m = false := fun m hm => by
    rw [← h_comp_eq, evalOps_preserves_not _ _ hcompW s m (by simp [inP, hm])]
    exact hs_in0 m hm
  have he : k / (D.r * dW) < 4 := Nat.div_lt_of_lt_mul (by change k < inW at hk; dsimp [inW, encInW] at hk; rw [show D.r * dW * 4 = 4 * D.r * dW by ring]; exact hk)
  have hrem_lt : k % (D.r * dW) < D.r * dW := Nat.mod_lt _ (Nat.mul_pos hr hdW1)
  have hj_lt : (k % (D.r * dW)) / dW < D.r := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hrem_lt)
  have hi_lt : (k % (D.r * dW)) % dW < dW := Nat.mod_lt _ hdW1
  set e0 := k / (D.r * dW)
  set j0 := (k % (D.r * dW)) / dW
  set i0 := (k % (D.r * dW)) % dW
  have hk_eq : k = (e0 * D.r + j0) * dW + i0 := by
    have h1 := Nat.div_add_mod k (D.r * dW)
    have h2 := Nat.div_add_mod (k % (D.r * dW)) dW
    calc k = D.r * dW * e0 + k % (D.r * dW) := h1.symm
      _ = D.r * dW * e0 + (dW * j0 + i0) := by rw [← h2]
      _ = (e0 * D.r + j0) * dW + i0 := by ring
  have h_bit := inCode_bit D g ⟨e0, he⟩ j0 hj_lt i0 hi_lt
  have hk_in' : (e0 * D.r + j0) * dW + i0 < inW := hk_eq ▸ hk
  rw [show (⟨((⟨e0, he⟩ : Fin 4).val * D.r + j0) * dW + i0, _⟩ : Fin (4 * D.r * dW)) = ⟨k, hk⟩ by ext; dsimp; exact hk_eq.symm] at h_bit
  rw [h_bit]
  conv_lhs => rw [hk_eq]
  have hlo : ∀ e, e * D.r * dW ≤ (e * D.r + j0) * dW + i0 := fun e => by
    calc e * D.r * dW ≤ e * D.r * dW + j0 * dW + i0 := by omega
      _ = (e * D.r + j0) * dW + i0 := by ring
  have hhi : ∀ e, (e * D.r + j0) * dW + i0 < (e + 1) * D.r * dW := fun e => by
    have : j0 * dW + i0 < D.r * dW := by
      calc j0 * dW + i0 < j0 * dW + dW := by omega
           _ = (j0 + 1) * dW := by ring
           _ ≤ D.r * dW := Nat.mul_le_mul_right dW hj_lt
    calc (e * D.r + j0) * dW + i0 = e * D.r * dW + (j0 * dW + i0) := by ring
      _ < e * D.r * dW + D.r * dW := by omega
      _ = (e + 1) * D.r * dW := by ring
  have hlt0 : j0 * dW + i0 < D.r * dW := by simpa using hhi 0
  have hge1 : D.r * dW ≤ (1 * D.r + j0) * dW + i0 := by simpa using hlo 1
  have hlt1 : (1 * D.r + j0) * dW + i0 < 2 * D.r * dW := by simpa using hhi 1
  have hge2 : 2 * D.r * dW ≤ (2 * D.r + j0) * dW + i0 := by simpa using hlo 2
  have hlt2 : (2 * D.r + j0) * dW + i0 < 3 * D.r * dW := by simpa using hhi 2
  have hge3 : 3 * D.r * dW ≤ (3 * D.r + j0) * dW + i0 := by simpa using hlo 3
  have hlt3 : (3 * D.r + j0) * dW + i0 < 4 * D.r * dW := by simpa using hhi 3
  have hle01 : D.r * dW ≤ 2 * D.r * dW := Nat.mul_le_mul_right dW (Nat.le_mul_of_pos_left D.r (by omega))
  have hle12 : 2 * D.r * dW ≤ 3 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
  have hle23 : 3 * D.r * dW ≤ 4 * D.r * dW := Nat.mul_le_mul_right dW (Nat.mul_le_mul_right D.r (by omega))
  have hscr_in : 4 * D.r * dW ≤ scr := by
    have h1 : encInW D.r dW ≤ out := le_max_left _ _
    have h2 : out ≤ scr := by dsimp [scr, encScrStart]; omega
    change encInW D.r dW ≤ scr; omega
  have hsrc_ge4 : ∀ m, 4 * D.r * dW ≤ scr + m * R + j0 * L + i0 := fun m => by omega
  have hi0L : i0 < L := lt_of_lt_of_le hi_lt hdL
  interval_cases e0
  · rw [Nat.zero_mul, Nat.zero_add]
    rw [hb4.1 _ (fun h => absurd (lt_of_lt_of_le hlt0 (le_trans hle01 hle12)) (not_lt.mpr h)),
      hb3.1 _ (fun h => absurd (lt_of_lt_of_le hlt0 hle01) (not_lt.mpr h)),
      hb2.1 _ (fun h => absurd hlt0 (not_lt.mpr h)),
      hb1.2 j0 hj_lt i0 hi_lt,
      h_st13_in0 _ (lt_of_lt_of_le hlt0 (le_trans hle01 (le_trans hle12 hle23))), Bool.false_xor]
    simpa [a, mat] using hst13_8 j0 hj_lt i0 hi0L
  · rw [one_mul]
    rw [one_mul] at hge1 hlt1
    rw [hb4.1 _ (fun h => absurd (lt_of_lt_of_le hlt1 hle12) (not_lt.mpr h)),
      hb3.1 _ (fun h => absurd hlt1 (not_lt.mpr h)),
      hb2.2 j0 hj_lt i0 hi_lt,
      hb1.1 _ hge1,
      h_st13_in0 _ (lt_of_lt_of_le hlt1 (le_trans hle12 hle23)), Bool.false_xor,
      hb1.1 _ (le_trans hle01 (le_trans hle12 (le_trans hle23 (hsrc_ge4 9))))]
    simpa [b, mat] using hst13_9 j0 hj_lt i0 hi0L
  · rw [hb4.1 _ (fun h => absurd hlt2 (not_lt.mpr h)),
      hb3.2 j0 hj_lt i0 hi_lt,
      hb2.1 _ (fun _ => hge2),
      hb1.1 _ (le_trans hle01 hge2),
      h_st13_in0 _ (lt_of_lt_of_le hlt2 hle23), Bool.false_xor,
      hb2.1 _ (fun _ => le_trans hle12 (le_trans hle23 (hsrc_ge4 10))),
      hb1.1 _ (le_trans hle01 (le_trans hle12 (le_trans hle23 (hsrc_ge4 10))))]
    simpa [c, mat] using hst13_10 j0 hj_lt i0 hi0L
  · rw [hb4.2 j0 hj_lt i0 hi_lt,
      hb3.1 _ (fun _ => hge3),
      hb2.1 _ (fun _ => le_trans hle12 hge3),
      hb1.1 _ (le_trans hle01 (le_trans hle12 hge3)),
      h_st13_in0 _ hlt3, Bool.false_xor,
      hb3.1 _ (fun _ => le_trans hle23 (hsrc_ge4 11)),
      hb2.1 _ (fun _ => le_trans hle12 (le_trans hle23 (hsrc_ge4 11))),
      hb1.1 _ (le_trans hle01 (le_trans hle12 (le_trans hle23 (hsrc_ge4 11))))]
    simpa [d, mat] using hst13_11 j0 hj_lt i0 hi0L

lemma encClassOps_valid (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let W := encTotalW expBits.length D.r dW labW
    ∀ op ∈ encClassOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p), ValidOp W op := by
  intro dW labW L expBits W op hop
  have hNout : encOutW D.r labW ≤ N := le_trans (le_max_left _ _) hN
  have hout : encOutStart D.r dW labW + encOutW D.r labW ≤ W := by
    dsimp [W, encTotalW, encScrStart]; omega
  simp only [encClassOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h | h) | h
  · exact fwdOps_valid D hN op h
  · exact bwdOps_valid D hN op h
  · exact swapRangeOps_valid (W := W) (N := N) (a := 0) (b := encOutStart D.r dW labW) (len := encOutW D.r labW)
      hNout (by omega) hout (Or.inl (by dsimp [encOutStart]; omega)) op h

lemma encClassOps_eval (D : FieldData) {N : ℕ}
    (hN : max (encOutW D.r D.labW) (max (D.r * (D.digitW + 2)) (D.q - 2).bits.length) ≤ N)
    (g : D.G) :
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let W := encTotalW expBits.length D.r dW labW
    ofInf (evalOps (encClassOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p))
      (toInf (padTo W (D.inCode g)))) = padTo W (preMidCode D (encClassMap D g)) := by
  intro dW labW L expBits W
  set out := encOutStart D.r dW labW
  set outW := encOutW D.r labW
  set inW := encInW D.r dW
  set scr := encScrStart D.r dW labW
  have hin_le_out : inW ≤ out := le_max_left _ _
  have houtW_le_out : outW ≤ out := le_max_right _ _
  have hout_le_W : out + outW ≤ W := by
    have : out + outW = scr := rfl
    rw [this]; dsimp [W, encTotalW, scr]; omega
  let sInit : ℕ → Bool := toInf (padTo W (D.inCode g))
  have hsInit_in : ∀ k (hk : k < inW), sInit k = D.inCode g ⟨k, hk⟩ := fun k hk => by
    have hkW : k < W := by omega
    dsimp [inW, encInW, dW] at hk
    simp [sInit, toInf, padTo, hkW, hk]
  have hsInit_zero : ∀ k, inW ≤ k → sInit k = false := fun k hk => by
    by_cases hkW : k < W
    · simp [sInit, toInf, padTo, hkW, show ¬ (k < 4 * D.r * D.digitW) by dsimp [inW, encInW, dW] at hk; omega]
    · simp [sInit, toInf, hkW]
  have hfwd := fwdOps_eval D hN g sInit hsInit_in hsInit_zero
  change (∀ k, ¬ (out ≤ k ∧ k < out + outW) → evalOps (fwdOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)) sInit k = sInit k) ∧
    (∀ k (hk : k < outW), evalOps (fwdOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)) sInit (out + k) =
      preMidCode D (encClassMap D g) ⟨k, by dsimp [outW, encOutW, labW] at hk ⊢; omega⟩) at hfwd
  let sClean : ℕ → Bool := fun k =>
    if hk : out ≤ k ∧ k < out + outW then preMidCode D (encClassMap D g) ⟨k - out, by dsimp [outW, encOutW, labW] at *; omega⟩ else false
  have hbwd := bwdOps_eval D hN g sClean
    (fun k hk => by
      have hk' : k < encInW D.r dW := hk
      have h_in_out : encInW D.r dW ≤ out := hin_le_out
      dsimp only [sClean]; rw [dif_neg (by omega)])
    (fun k hk => by
      change sClean (out + k) = _
      change k < outW at hk
      dsimp only [sClean]; rw [dif_pos (by omega)]
      exact congrArg (preMidCode D (encClassMap D g)) (Fin.ext (by dsimp [out, dW, labW]; simp)))
    (fun k hk => by dsimp only [sClean]; rw [dif_neg (by dsimp [scr, encScrStart, out, outW, dW, labW] at *; omega)])
  change (∀ k, inW ≤ k → evalOps (bwdOps (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p)) sClean k = sClean k) ∧
    (∀ k (hk : k < inW), evalOps (bwdOps (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p)) sClean k =
      D.inCode g ⟨k, by dsimp [inW, encInW, dW] at hk; exact hk⟩) at hbwd
  have h_mid_eq : evalOps (fwdOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)) sInit =
      evalOps (bwdOps (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p)) sClean := by
    funext k
    by_cases hk_in : k < inW
    · rw [hfwd.1 k (by omega), hsInit_in k hk_in, hbwd.2 k hk_in]
    · by_cases hk_out : out ≤ k ∧ k < out + outW
      · have hk_ge_in : inW ≤ k := by
          have : inW ≤ out := hin_le_out
          omega
        rw [hbwd.1 k hk_ge_in]
        have hfw := hfwd.2 (k - out) (by omega)
        have hko : out + (k - out) = k := by omega
        rw [hko] at hfw
        dsimp only [sClean]; rw [dif_pos hk_out, hfw]
      · rw [hfwd.1 k hk_out, hsInit_zero k (not_lt.mp hk_in), hbwd.1 k (not_lt.mp hk_in)]
        dsimp only [sClean]; rw [dif_neg hk_out]
  have hbwd_rev : evalOps ((fwdOps (List.range N) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)) ++
      (bwdOps (List.range N) (negFList D) D.r dW labW (2 ^ L - D.p)).reverse) sInit = sClean := by
    rw [evalOps_append, h_mid_eq]
    exact evalOps_reverse _ (bwdOps_valid D hN) sClean
  have hNout : outW ≤ N := le_trans (le_max_left _ _) hN
  have hswap := swapRangeOps_eval (N := N) (a := 0) (b := out) (len := outW) hNout (Or.inl (by omega)) sClean
  ext ⟨k, hkW⟩
  dsimp only [encClassOps]
  rw [evalOps_append, hbwd_rev]
  simp only [ofInf, padTo]
  rw [hswap k]
  by_cases hk : k < outW
  · rw [dif_pos (by dsimp [outW, encOutW, labW] at hk ⊢; omega), if_pos (by omega)]
    dsimp only [sClean]; rw [dif_pos (by omega)]
    exact congrArg (preMidCode D (encClassMap D g)) (Fin.ext (by simp))
  · rw [dif_neg (by dsimp [outW, encOutW, labW] at hk ⊢; omega), if_neg (by omega)]
    by_cases hkb : out ≤ k ∧ k < out + outW
    · rw [if_pos hkb]; dsimp only [sClean]; rw [dif_neg (by omega)]
    · rw [if_neg hkb]; dsimp only [sClean]; rw [dif_neg (by omega)]

lemma fqAddOps_length_le {N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) :
    (fqAddOps (List.range N) r aOff bOff dst scr K L).length ≤ r * (25 * L + 2) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqAddOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L).length).sum ≤
      (l.map fun _ => 25 * L + 2).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modAddOps_length_le (N := N) (aOff := aOff + hd * L) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 25 * L + 2) (List.range r)).sum := hs (List.range r)
    _ = r * (25 * L + 2) := by rw [list_sum_map_const, List.length_range]

lemma fqSubOps_length_le {N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) :
    (fqSubOps (List.range N) r aOff bOff dst scr M K L).length ≤ r * (41 * L + 4) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqSubOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L).length).sum ≤
      (l.map fun _ => 41 * L + 4).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modSubOps_length_le (N := N) (aOff := aOff + hd * L) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (M := M) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 41 * L + 4) (List.range r)).sum := hs (List.range r)
    _ = r * (41 * L + 4) := by rw [list_sum_map_const, List.length_range]

lemma fqScalarMulOps_length_le {N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) :
    (fqScalarMulOps (List.range N) r cOff bOff dst scr K L).length ≤ r * (112 * L * L + 15 * L) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqScalarMulOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L).length).sum ≤
      (l.map fun _ => 112 * L * L + 15 * L).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modMulPOps_length_le (N := N) (aOff := cOff) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 112 * L * L + 15 * L) (List.range r)).sum := hs (List.range r)
    _ = r * (112 * L * L + 15 * L) := by rw [list_sum_map_const, List.length_range]

lemma fqMulXOps_length_le {N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqMulXOps (List.range N) negF r xOff dst scr K L).length ≤ 320 * r * L * L := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNL : L ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hi_len : ((List.range r).flatMap fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length ≤ r * L := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j => (initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length).sum ≤
        (l.map fun _ => L).sum := fun l => by
      induction l with | nil => simp | cons j js ih =>
        simp only [List.map_cons, List.sum_cons]
        have hhd : (initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length ≤ L := by
          simp only [initConstOps, rangeFuel_eq_range hNL, List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
        omega
    calc _ ≤ (List.map (fun _ => L) (List.range r)).sum := hs (List.range r)
      _ = r * L := by rw [list_sum_map_const, List.length_range]
  have ha_len : ((List.range (r - 1)).flatMap fun j =>
      modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L).length ≤
      r * (25 * L + 2) := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j =>
        (modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L).length).sum ≤
        (l.map fun _ => 25 * L + 2).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have := modAddOps_length_le (N := N) (aOff := xOff + hd * L) (bOff := scr + r * L + (hd + 1) * L) (dst := scr + 2 * (r * L) + (hd + 1) * L) (scr := scr + 3 * (r * L)) (K := K) hNL; omega
    calc _ ≤ (List.map (fun _ => 25 * L + 2) (List.range (r - 1))).sum := hs (List.range (r - 1))
      _ = (r - 1) * (25 * L + 2) := by rw [list_sum_map_const, List.length_range]
      _ ≤ r * (25 * L + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsc_len := fqScalarMulOps_length_le (N := N) (r := r) (cOff := xOff + (r - 1) * L) (bOff := scr) (dst := scr + r * L) (scr := scr + 3 * (r * L)) (K := K) (le_trans (le_max_right _ _) hN)
  have hcomp_len : (fqMulXComp (List.range N) negF r xOff scr K L).length ≤
      r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2) := by
    simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.length_append]
    have hc1 : (cnotCopyOps (List.range N) (scr + r * L) (scr + 2 * (r * L)) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hNL]
    omega
  have hc2 : (cnotCopyOps (List.range N) (scr + 2 * (r * L)) dst (r * L)).length = r * L := by
    simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have h_num : 2 * (r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2)) + r * L ≤ 320 * r * L * L := by
    have hrL : L ≤ r * L := Nat.le_mul_of_pos_left L hr
    have hrLL : r * L ≤ r * L * L := Nat.le_mul_of_pos_right (r * L) hL
    have : r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2) =
        112 * (r * L * L) + 41 * (r * L) + L + 2 * r := by ring
    have h2r : r ≤ r * L * L := by
      have : r ≤ r * L := Nat.le_mul_of_pos_right r hL; exact le_trans this hrLL
    have h320 : 320 * r * L * L = 320 * (r * L * L) := by ring
    omega
  simp only [fqMulXOps, List.length_append, List.length_reverse]; omega

lemma fqMulOps_length_le {N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqMulOps (List.range N) negF r aOff bOff dst scr K L).length ≤ 950 * r * r * L * L := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNrL : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hstep : ∀ k, (fqMulXOps (List.range N) negF r (scr + k * (r * L)) (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
      fqScalarMulOps (List.range N) r (aOff + (r - 1 - k) * L) bOff (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
      fqAddOps (List.range N) r (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (k + 1) * (r * L)) (scr + (3 * r + 1) * (r * L)) K L).length ≤
      320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2) := fun k => by
    have h1 := fqMulXOps_length_le negF (xOff := scr + k * (r * L)) (dst := scr + (r + 1) * (r * L) + k * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hN hL hr
    have h2 := fqScalarMulOps_length_le (N := N) (r := r) (cOff := aOff + (r - 1 - k) * L) (bOff := bOff) (dst := scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hNrL
    have h3 := fqAddOps_length_le (N := N) (r := r) (aOff := scr + (r + 1) * (r * L) + k * (r * L)) (bOff := scr + (2 * r + 1) * (r * L) + k * (r * L)) (dst := scr + (k + 1) * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hNrL
    simp only [List.length_append]; omega
  have hcomp : (fqMulComp (List.range N) negF r aOff bOff scr K L).length ≤
      r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) := by
    dsimp [fqMulComp]; rw [rangeFuel_eq_range hNr, List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun k =>
        (fqMulXOps (List.range N) negF r (scr + k * (r * L)) (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
          fqScalarMulOps (List.range N) r (aOff + (r - 1 - k) * L) bOff (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
          fqAddOps (List.range N) r (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (k + 1) * (r * L)) (scr + (3 * r + 1) * (r * L)) K L).length).sum ≤
        (l.map fun _ => 320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := hstep hd; omega
    calc _ ≤ (List.map (fun _ => 320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) (List.range r)).sum := hs (List.range r)
      _ = r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) := by rw [list_sum_map_const, List.length_range]
  have hc : (cnotCopyOps (List.range N) (scr + r * (r * L)) dst (r * L)).length = r * L := by
    simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hrL2 : r * L ≤ r * r * L * L := by
    have h1 : r ≤ r * r := Nat.le_mul_of_pos_right r hr
    have h2 : L ≤ L * L := Nat.le_mul_of_pos_right L hL
    calc r * L ≤ (r * r) * (L * L) := Nat.mul_le_mul h1 h2
      _ = r * r * L * L := by ring
  have hbound : 2 * (r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2))) + r * L ≤ 950 * r * r * L * L := by
    have hrr : r * r ≤ r * r * L * L := by
      have : 1 ≤ L * L := Nat.mul_pos hL hL
      calc r * r = (r * r) * 1 := by ring
           _ ≤ (r * r) * (L * L) := Nat.mul_le_mul_left _ this
           _ = r * r * L * L := by ring
    have hrrL : r * r * L ≤ r * r * L * L := Nat.le_mul_of_pos_right _ hL
    have : 2 * (r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2))) =
        864 * (r * r * L * L) + 80 * (r * r * L) + 4 * (r * r) := by ring
    have h950 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
    omega
  simp only [fqMulOps, List.length_append, List.length_reverse]; omega

lemma fqPowOps_length_le {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqPowOps (List.range N) negF expBits r xOff dst scr K L).length ≤ 3810 * (expBits.length + 1) * r * r * L * L := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNmul : max (r * L) (max r L) ≤ N := max_le hNR (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  let E := expBits.length
  let R := r * L
  have hrrLL : R ≤ r * r * L * L := by
    calc R = r * L := rfl
      _ ≤ (r * r) * (L * L) := Nat.mul_le_mul (Nat.le_mul_of_pos_right r hr) (Nat.le_mul_of_pos_right L hL)
      _ = r * r * L * L := by ring
  have h1_rrLL : 1 ≤ r * r * L * L := le_trans (Nat.mul_pos hr hL) hrrLL
  have hstep : ∀ t, (fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
      (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
       else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length ≤ 1900 * r * r * L * L := fun t => by
    have hm1 := fqMulOps_length_le negF (aOff := scr + t * R) (bOff := scr + t * R) (dst := scr + (t + 1) * R) (scr := scr + 2 * (E + 1) * R) (K := K) hNmul hL hr
    have hm2 := fqMulOps_length_le negF (aOff := scr + (E + 1) * R + t * R) (bOff := scr + t * R) (dst := scr + (E + 1) * R + (t + 1) * R) (scr := scr + 2 * (E + 1) * R) (K := K) hNmul hL hr
    have hc : (cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R).length = R := by
      dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
    have h1900 : 1900 * r * r * L * L = 1900 * (r * r * L * L) := by ring
    have h950 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
    rw [List.length_append]
    split_ifs <;> omega
  have hflat : ((List.range E).flatMap fun t =>
      fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
      (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
       else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length ≤ E * (1900 * r * r * L * L) := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun t =>
        (fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
        (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
         else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length).sum ≤
        (l.map fun _ => 1900 * r * r * L * L).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := hstep hd; omega
    calc _ ≤ (List.map (fun _ => 1900 * r * r * L * L) (List.range E)).sum := hs (List.range E)
      _ = E * (1900 * r * r * L * L) := by rw [list_sum_map_const, List.length_range]
  have hc0 : (cnotCopyOps (List.range N) xOff scr R).length = R := by dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hc1 : (cnotCopyOps (List.range N) (scr + (E + 1 + E) * R) dst R).length = R := by dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hcomp : (fqPowComp (List.range N) negF expBits r xOff scr K L).length ≤ R + 1 + E * (1900 * r * r * L * L) := by
    simp only [fqPowComp, rangeFuel_eq_range hNE, List.length_append, List.length_singleton]
    dsimp only [R, E] at hc0 hflat ⊢
    omega
  simp only [fqPowOps, List.length_append, List.length_reverse]
  have h_final : 2 * (R + 1 + E * (1900 * r * r * L * L)) + R ≤ 3810 * (E + 1) * r * r * L * L := by
    have : 2 * (R + 1 + E * (1900 * r * r * L * L)) + R = 3800 * (E * (r * r * L * L)) + 3 * R + 2 := by ring
    have : E * (1900 * r * r * L * L) = 1900 * (E * (r * r * L * L)) := by ring
    have : 3810 * (E + 1) * r * r * L * L = 3810 * (E * (r * r * L * L)) + 3810 * (r * r * L * L) := by ring
    omega
  dsimp only [R, E] at hc1 hcomp h_final ⊢
  omega

lemma encClassOps_length_le {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r dW labW M K : ℕ}
    (hN : max (encOutW r labW) (max (r * (dW + 2)) expBits.length) ≤ N)
    (hr : 1 ≤ r) (hdW1 : 1 ≤ dW) :
    (encClassOps (List.range N) negF expBits r dW labW M K).length ≤
      29000 * (expBits.length + 1) * r * r * (dW + 2) * (dW + 2) + 3 * encOutW r labW := by
  let L := dW + 2
  let R := r * L
  let E := expBits.length
  have hL : 1 ≤ L := by omega
  have hdL : dW ≤ L := by omega
  have hNout : encOutW r labW ≤ N := le_trans (le_max_left _ _) hN
  have hNR : R ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNE : E ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNr : r ≤ N := le_trans (Nat.le_mul_of_pos_right r hL) hNR
  have hNdW : dW ≤ N := le_trans (le_trans hdL (Nat.le_mul_of_pos_left L hr)) hNR
  have hNrd : max r dW ≤ N := max_le hNr hNdW
  have hNrL : max r L ≤ N := max_le hNr (le_trans (Nat.le_mul_of_pos_left L hr) hNR)
  have hNmul : max R (max r L) ≤ N := max_le hNR hNrL
  have hNpow : max R (max (max r L) E) ≤ N := max_le hNR (max_le hNrL hNE)
  have hrrLL : R ≤ r * r * L * L := by
    calc R = r * L := rfl
      _ ≤ (r * r) * (L * L) := Nat.mul_le_mul (Nat.le_mul_of_pos_right r hr) (Nat.le_mul_of_pos_right L hL)
      _ = r * r * L * L := by ring
  have h1_rrLL : 1 ≤ r * r * L * L := le_trans (Nat.mul_pos hr hL) hrrLL
  have h_base_le : r * r * L * L ≤ (E + 1) * r * r * L * L := by
    have : 1 ≤ E + 1 := by omega
    calc r * r * L * L = 1 * (r * r * L * L) := (one_mul _).symm
      _ ≤ (E + 1) * (r * r * L * L) := Nat.mul_le_mul_right _ this
      _ = (E + 1) * r * r * L * L := by ring
  have h_rL_le : r * L ≤ (E + 1) * r * r * L * L := le_trans hrrLL h_base_le
  have h_rL2_le : r * L * L ≤ (E + 1) * r * r * L * L := by
    have : r * L * L ≤ r * r * L * L := by
      calc r * L * L = 1 * r * L * L := by ring
        _ ≤ r * r * L * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr))
    exact le_trans this h_base_le
  have h_rd_le : r * dW ≤ r * L := Nat.mul_le_mul_left r hdL
  have hcopyIn : ∀ e dst, (copyInRegOps (List.range N) e r dW dst L).length ≤ r * dW := fun e dst => by
    dsimp [copyInRegOps]; rw [rangeFuel_eq_range hNr, List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j => (cnotCopyOps (List.range N) ((e * r + j) * dW) (dst + j * L) dW).length).sum =
        (l.map fun _ => dW).sum := fun l => by
      induction l with | nil => simp | cons _ _ ih => simp [cnotCopyOps, rangeFuel_eq_range hNdW, ih]
    rw [hs, list_sum_map_const, List.length_range]
  have hcopyOutIn : ∀ e src, (copyOutInRegOps (List.range N) e r dW src L).length ≤ r * dW := fun e src => by
    dsimp [copyOutInRegOps]; rw [rangeFuel_eq_range hNr, List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j => (cnotCopyOps (List.range N) (src + j * L) ((e * r + j) * dW) dW).length).sum =
        (l.map fun _ => dW).sum := fun l => by
      induction l with | nil => simp | cons _ _ ih => simp [cnotCopyOps, rangeFuel_eq_range hNdW, ih]
    rw [hs, list_sum_map_const, List.length_range]
  have hcopyOutTag : ∀ src dstTag, (copyOutTagOps (List.range N) r dW labW src dstTag).length ≤ r * dW := fun src dstTag => by
    dsimp [copyOutTagOps]; rw [rangeFuel_eq_range hNr, List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j => (cnotCopyOps (List.range N) (src + j * L) (dstTag + (j + 1) * labW) dW).length).sum =
        (l.map fun _ => dW).sum := fun l => by
      induction l with | nil => simp | cons _ _ ih => simp [cnotCopyOps, rangeFuel_eq_range hNdW, ih]
    rw [hs, list_sum_map_const, List.length_range]
  have hcopyFromTag : ∀ srcTag dst, (copyFromOutTagOps (List.range N) r dW labW srcTag dst).length ≤ r * dW := fun srcTag dst => by
    dsimp [copyFromOutTagOps]; rw [rangeFuel_eq_range hNr, List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j => (cnotCopyOps (List.range N) (srcTag + (j + 1) * labW) (dst + j * L) dW).length).sum =
        (l.map fun _ => dW).sum := fun l => by
      induction l with | nil => simp | cons _ _ ih => simp [cnotCopyOps, rangeFuel_eq_range hNdW, ih]
    rw [hs, list_sum_map_const, List.length_range]
  have haz : (allZeroFlagOps (allZeroWiresFuel (List.range N) (encScrStart r dW labW + 2 * R) r dW L)
      (encScrStart r dW labW + 14 * R + 1) (encScrStart r dW labW + 14 * R)).length ≤ 4 * (r * dW) + 1 := by
    have := allZeroFlagOps_length (allZeroWiresFuel (List.range N) (encScrStart r dW labW + 2 * R) r dW L)
      (encScrStart r dW labW + 14 * R + 1) (encScrStart r dW labW + 14 * R)
    rwa [allZeroWiresFuel_length hNrd] at this
  have hpow : ∀ xOff dst, (fqPowOps (List.range N) negF expBits r xOff dst (encScrStart r dW labW + 14 * R + 1) K L).length ≤
      3810 * (E + 1) * r * r * L * L := fun _ _ => fqPowOps_length_le negF expBits hNpow hL hr
  have hmul : ∀ aOff bOff dst, (fqMulOps (List.range N) negF r aOff bOff dst (encScrStart r dW labW + 14 * R + 1) K L).length ≤
      950 * r * r * L * L := fun _ _ _ => fqMulOps_length_le negF hNmul hL hr
  have hadd : ∀ aOff bOff dst, (fqAddOps (List.range N) r aOff bOff dst (encScrStart r dW labW + 14 * R + 1) K L).length ≤
      r * (25 * L + 2) := fun _ _ _ => fqAddOps_length_le hNrL
  have hsub : ∀ aOff bOff dst, (fqSubOps (List.range N) r aOff bOff dst (encScrStart r dW labW + 14 * R + 1) M K L).length ≤
      r * (41 * L + 4) := fun _ _ _ => fqSubOps_length_le hNrL
  have hmux : ∀ c aOff bOff dst, (muxCopyOps (List.range N) c aOff bOff dst R).length ≤ 2 * R + 2 :=
    fun _ _ _ _ => muxCopyOps_length N _ _ _ _ R
  have hctrl : ∀ c src dst, (ctrlCopyOps (List.range N) c src dst R).length = R := fun _ _ _ => by
    simp [ctrlCopyOps, rangeFuel_eq_range hNR]
  have hswap : (swapRangeOps (List.range N) 0 (encOutStart r dW labW) (encOutW r labW)).length = 3 * encOutW r labW := by
    simp [swapRangeOps, rangeFuel_eq_range hNout, List.length_flatMap]; ring
  have hfwdComp : (fwdComp (List.range N) negF expBits r dW labW M K).length ≤ 10600 * (E + 1) * r * r * L * L := by
    dsimp only [fwdComp]; simp only [List.length_append, List.length_singleton]
    have h1 := hcopyIn 0 (encScrStart r dW labW)
    have h2 := hcopyIn 1 (encScrStart r dW labW + R)
    have h3 := hcopyIn 2 (encScrStart r dW labW + 2 * R)
    have h4 := hcopyIn 3 (encScrStart r dW labW + 3 * R)
    have hp1 := hpow (encScrStart r dW labW + 2 * R) (encScrStart r dW labW + 4 * R)
    have hm1 := hmul (encScrStart r dW labW) (encScrStart r dW labW + 4 * R) (encScrStart r dW labW + 6 * R)
    have hc1 := hctrl (encScrStart r dW labW + 14 * R) (encScrStart r dW labW + 6 * R) (encScrStart r dW labW + 5 * R)
    have hm2 := hmul (encScrStart r dW labW + 5 * R) (encScrStart r dW labW + 3 * R) (encScrStart r dW labW + 7 * R)
    have hs1 := hsub (encScrStart r dW labW + R) (encScrStart r dW labW + 7 * R) (encScrStart r dW labW + 8 * R)
    have hx1 := hmux (encScrStart r dW labW + 14 * R) (encScrStart r dW labW) (encScrStart r dW labW + 2 * R) (encScrStart r dW labW + 9 * R)
    have hx2 := hmux (encScrStart r dW labW + 14 * R) (encScrStart r dW labW + 3 * R) (encScrStart r dW labW + 8 * R) (encScrStart r dW labW + 10 * R)
    have hx3 := hmux (encScrStart r dW labW + 14 * R) (encScrStart r dW labW + R) (encScrStart r dW labW + 3 * R) (encScrStart r dW labW + 11 * R)
    have hp2 := hpow (encScrStart r dW labW + 10 * R) (encScrStart r dW labW + 12 * R)
    have hm3 := hmul (encScrStart r dW labW + 11 * R) (encScrStart r dW labW + 12 * R) (encScrStart r dW labW + 13 * R)
    have h41 : r * (41 * L + 4) ≤ 45 * (r * L) := by
      have : r * (41 * L + 4) = 41 * (r * L) + 4 * r := by ring
      have : r ≤ r * L := Nat.le_mul_of_pos_right r hL
      omega
    have hbnd : 4 * (r * dW) + (4 * (r * dW) + 1) + 3810 * (E + 1) * r * r * L * L + 950 * r * r * L * L +
        (1 + R + 1) + 950 * r * r * L * L + r * (41 * L + 4) + (2 * R + 2) + (2 * R + 2) + (2 * R + 2) +
        3810 * (E + 1) * r * r * L * L + 950 * r * r * L * L ≤ 10600 * (E + 1) * r * r * L * L := by
      have h76 : 2 * (3810 * ((E + 1) * r * r * L * L)) = 7620 * ((E + 1) * r * r * L * L) := by ring
      have h28 : 3 * (950 * (r * r * L * L)) ≤ 2850 * ((E + 1) * r * r * L * L) := by
        have := Nat.mul_le_mul_left 2850 h_base_le; ring_nf at this ⊢; omega
      have : 4 * (r * dW) + (4 * (r * dW) + 1) + (1 + R + 1) + 45 * R + 3 * (2 * R + 2) ≤ 100 * ((E + 1) * r * r * L * L) := by
        have := h_base_le; omega
      have h_assoc : 10600 * (E + 1) * r * r * L * L = 10600 * ((E + 1) * r * r * L * L) := by ring
      have h_assoc2 : 3810 * (E + 1) * r * r * L * L = 3810 * ((E + 1) * r * r * L * L) := by ring
      have h_assoc3 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
      omega
    dsimp only [R, L] at h1 h2 h3 h4 haz hp1 hm1 hc1 hm2 hs1 hx1 hx2 hx3 hp2 hm3 hbnd ⊢
    omega
  have hfwdCopy : (fwdCopyOut (List.range N) r dW labW).length ≤ 4 * (r * dW) + 3 := by
    dsimp only [fwdCopyOut]; simp only [List.length_append, List.length_cons, List.length_nil]
    have ht1 := hcopyOutTag (encScrStart r dW labW + 5 * R) (encOutStart r dW labW + 1)
    have ht2 := hcopyOutTag (encScrStart r dW labW + 9 * R) (encOutStart r dW labW + 1 + (r + 1) * labW)
    have ht3 := hcopyOutTag (encScrStart r dW labW + 10 * R) (encOutStart r dW labW + 1 + 2 * ((r + 1) * labW))
    have ht4 := hcopyOutTag (encScrStart r dW labW + 13 * R) (encOutStart r dW labW + 1 + 3 * ((r + 1) * labW))
    dsimp only [R, L] at ht1 ht2 ht3 ht4
    omega
  have hbwdComp : (bwdComp (List.range N) negF r dW labW K).length ≤ 3000 * (E + 1) * r * r * L * L := by
    dsimp only [bwdComp]; simp only [List.length_append, List.length_singleton]
    have hf1 := hcopyFromTag (encOutStart r dW labW + 1) (encScrStart r dW labW)
    have hf2 := hcopyFromTag (encOutStart r dW labW + 1 + (r + 1) * labW) (encScrStart r dW labW + R)
    have hf3 := hcopyFromTag (encOutStart r dW labW + 1 + 2 * ((r + 1) * labW)) (encScrStart r dW labW + 2 * R)
    have hf4 := hcopyFromTag (encOutStart r dW labW + 1 + 3 * ((r + 1) * labW)) (encScrStart r dW labW + 3 * R)
    have hm1 := hmul (encScrStart r dW labW + 3 * R) (encScrStart r dW labW + 2 * R) (encScrStart r dW labW + 4 * R)
    have hm2 := hmul (encScrStart r dW labW) (encScrStart r dW labW + R) (encScrStart r dW labW + 5 * R)
    have hm3 := hmul (encScrStart r dW labW) (encScrStart r dW labW + 4 * R) (encScrStart r dW labW + 6 * R)
    have ha1 := hadd (encScrStart r dW labW + 6 * R) (encScrStart r dW labW + 2 * R) (encScrStart r dW labW + 7 * R)
    have hx1 := hmux (encScrStart r dW labW + 14 * R) (encScrStart r dW labW + 5 * R) (encScrStart r dW labW + R) (encScrStart r dW labW + 8 * R)
    have hx2 := hmux (encScrStart r dW labW + 14 * R) (encScrStart r dW labW + 7 * R) (encScrStart r dW labW + 4 * R) (encScrStart r dW labW + 9 * R)
    have hc1 := hctrl (encScrStart r dW labW + 14 * R) (encScrStart r dW labW + R) (encScrStart r dW labW + 10 * R)
    have hx3 := hmux (encScrStart r dW labW + 14 * R) (encScrStart r dW labW + 4 * R) (encScrStart r dW labW + 2 * R) (encScrStart r dW labW + 11 * R)
    have h27 : r * (25 * L + 2) ≤ 27 * R := by
      have : r * (25 * L + 2) = 25 * (r * L) + 2 * r := by ring
      have : r ≤ r * L := Nat.le_mul_of_pos_right r hL
      omega
    have h_assoc : 3000 * (E + 1) * r * r * L * L = 3000 * ((E + 1) * r * r * L * L) := by ring
    have h_assoc2 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
    have h2850 : 3 * (950 * (r * r * L * L)) ≤ 2850 * ((E + 1) * r * r * L * L) := by
      have := Nat.mul_le_mul_left 2850 h_base_le; ring_nf at this ⊢; omega
    have h4rd : 4 * (r * dW) ≤ 4 * (r * L) := Nat.mul_le_mul_left 4 h_rd_le
    have h150 : 4 * (r * L) + 27 * R + 3 * (2 * R + 2) + 1 + R ≤ 150 * ((E + 1) * r * r * L * L) := by
      have := h_rL_le; have := h_base_le; omega
    dsimp only [R, L] at hf1 hf2 hf3 hf4 hm1 hm2 hm3 ha1 hx1 hx2 hc1 hx3 h27 h_assoc h_assoc2 h2850 h4rd h150 ⊢
    omega
  have hbwdCopy : (bwdCopyIn (List.range N) r dW labW).length ≤ 4 * (r * dW) := by
    dsimp only [bwdCopyIn]; simp only [List.length_append]
    have h1 := hcopyOutIn 0 (encScrStart r dW labW + 8 * R)
    have h2 := hcopyOutIn 1 (encScrStart r dW labW + 9 * R)
    have h3 := hcopyOutIn 2 (encScrStart r dW labW + 10 * R)
    have h4 := hcopyOutIn 3 (encScrStart r dW labW + 11 * R)
    dsimp only [R, L] at h1 h2 h3 h4
    omega
  simp only [encClassOps, fwdOps, bwdOps, List.length_append, List.length_reverse]
  have h_misc : 4 * (r * dW) + 3 + 4 * (r * dW) ≤ 1800 * ((E + 1) * r * r * L * L) := by
    have : 1 ≤ E + 1 := by omega
    omega
  have h1 : 2 * (10600 * (E + 1) * r * r * L * L) = 21200 * ((E + 1) * r * r * L * L) := by ring
  have h2 : 2 * (3000 * (E + 1) * r * r * L * L) = 6000 * ((E + 1) * r * r * L * L) := by ring
  have h3 : 29000 * (E + 1) * r * r * L * L = 29000 * ((E + 1) * r * r * L * L) := by ring
  dsimp only [L, E] at hfwdComp hbwdComp h_misc h1 h2 h3 ⊢
  omega

/-! ### Section 4: `Automatic.Poly` builders and combinator assembly -/


section PolyTimeBuilders
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def tokenEnds (xs : List Bool) : List ℕ :=
  (List.range xs.length).filter (fun i => !Nat.bodd i && !xs[i]?.getD true)

def tokenStarts (xs : List Bool) : List ℕ :=
  0 :: (tokenEnds xs).map (· + 2)

lemma poly_tokenStarts : Automatic.Poly tokenStarts := by
  unfold tokenStarts tokenEnds
  have hidx := poly_list_indices_comp (Automatic.Poly.identity : Automatic.Poly fun xs : List Bool => xs)
  have hpred : Automatic.Poly (fun x : List Bool × ℕ => !Nat.bodd x.2 && !x.1[x.2]?.getD true) :=
    poly_boolAnd_comp
      (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd))
      (poly_boolNot_comp (Automatic.Poly.list_getD_comp true Automatic.Poly.fst Automatic.Poly.snd))
  exact poly_cons_comp (Automatic.Poly.const 0)
    (Automatic.Poly.list_map
      (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 2))
      (Automatic.Poly.list_filter hpred hidx))

def encBinList (ms : List ℕ) : List Bool := ms.flatMap encBin

lemma encBinList_length_even (ms : List ℕ) : ∃ s, (encBinList ms).length = 2 * s := by
  induction ms with
  | nil => exact ⟨0, rfl⟩
  | cons m ms ih =>
    rcases ih with ⟨s, hs⟩
    dsimp only [encBinList] at hs
    refine ⟨m.bits.length + 1 + s, ?_⟩
    simp only [encBinList, List.flatMap_cons, List.length_append, encBin_length, hs]
    ring

lemma tokenEnds_encBin_append (m : ℕ) (rest : List Bool) :
    tokenEnds (encBin m ++ rest) = 2 * m.bits.length :: (tokenEnds rest).map (· + (encBin m).length) := by
  unfold tokenEnds
  have hlen : (encBin m ++ rest).length = 2 * m.bits.length + 2 + rest.length := by
    simp only [List.length_append, encBin_length]
  rw [hlen, List.range_add (n := 2 * m.bits.length + 2) (m := rest.length),
    List.range_add (n := 2 * m.bits.length) (m := 2), List.filter_append, List.filter_append]
  have hpre : (List.range (2 * m.bits.length)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    rw [List.mem_range] at hi
    by_cases hbi : Nat.bodd i = true
    · simp [hbi]
    · have hb_false : Nat.bodd i = false := Bool.eq_false_iff.mpr hbi
      have hdiv := Nat.bodd_add_div2 i
      rw [Nat.div2_val, hb_false] at hdiv
      have heq : i = 2 * (i / 2) := by simp at hdiv; exact hdiv.symm
      have hget : (encBin m ++ rest)[i]? = some true := by
        rw [List.getElem?_append_left (by rw [encBin_length]; omega), heq]
        exact encBin_getElem?_even (by omega)
      simp [hb_false, hget]
  have hmid : ((List.range 2).map (2 * m.bits.length + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [2 * m.bits.length] := by
    have h0 : Nat.bodd (2 * m.bits.length) = false := by simp [Nat.bodd_mul]
    have h1 : Nat.bodd (2 * m.bits.length + 1) = true := by simp [Nat.bodd_add, Nat.bodd_mul]
    have hg0 : (encBin m ++ rest)[2 * m.bits.length]? = some false := by
      rw [List.getElem?_append_left (by rw [encBin_length]; omega)]
      exact encBin_getElem?_end m
    simp [List.range_succ, h0, h1, hg0]
  have hrst : ((List.range rest.length).map (2 * m.bits.length + 2 + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) =
      ((List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true)).map (· + (encBin m).length) := by
    rw [List.filter_map]
    have hfilt_eq : (List.range rest.length).filter
        ((fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) ∘ fun x => 2 * m.bits.length + 2 + x) =
        (List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true) := by
      apply List.filter_congr; intro j hj
      have hbe : Nat.bodd (2 * m.bits.length + 2 + j) = Nat.bodd j := by
        rw [show 2 * m.bits.length + 2 + j = 2 * (m.bits.length + 1) + j by omega,
          Nat.bodd_add, Nat.bodd_mul]; simp
      have hget : (encBin m ++ rest)[2 * m.bits.length + 2 + j]? = rest[j]? := by
        rw [List.getElem?_append_right (by rw [encBin_length]; omega), encBin_length,
          show 2 * m.bits.length + 2 + j - (2 * m.bits.length + 2) = j by omega]
      simp [Function.comp, hbe, hget]
    rw [hfilt_eq]
    refine List.map_congr_left fun k _ => ?_
    rw [encBin_length]; omega
  rw [hpre, hmid, hrst, List.nil_append, List.singleton_append]

lemma tokenStarts_encBin_append_getElem? (m : ℕ) (rest : List Bool) (j : ℕ) :
    (tokenStarts (encBin m ++ rest))[j + 1]? = ((tokenStarts rest)[j]?).map (· + (encBin m).length) := by
  unfold tokenStarts
  rw [tokenEnds_encBin_append, List.map_cons, List.map_map]
  cases j with
  | zero => simp [encBin_length]
  | succ j =>
    simp only [List.getElem?_cons_succ, List.getElem?_map]
    cases (tokenEnds rest)[j]? with
    | none => simp
    | some v => simp [Function.comp, Nat.add_assoc, Nat.add_comm 2 (encBin m).length]

lemma tokenStarts_encBinList (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    (tokenStarts (encBinList ms ++ suf))[j]?.getD 0 = (encBinList (ms.take j)).length := by
  induction ms generalizing j with
  | nil => simp at hj
  | cons m ms ih =>
    cases j with
    | zero => simp [tokenStarts, encBinList]
    | succ j =>
      simp only [encBinList, List.flatMap_cons, List.append_assoc, List.take_succ_cons, List.length_append]
      rw [tokenStarts_encBin_append_getElem?]
      have hj' : j < ms.length := by simpa using hj
      have ihj := ih j hj'
      cases hg : (tokenStarts (encBinList ms ++ suf))[j]? with
      | none =>
        exfalso
        have hlen : j < (tokenStarts (encBinList ms ++ suf)).length := by
          clear hj ih ihj hg
          induction ms generalizing j with
          | nil => simp at hj'
          | cons m' ms' ih2 =>
            cases j with
            | zero => simp [tokenStarts]
            | succ j' =>
              have hj'' : j' < ms'.length := by simp at hj'; exact hj'
              have hlt' := ih2 j' hj''
              simp only [encBinList, List.flatMap_cons, List.append_assoc, tokenStarts,
                tokenEnds_encBin_append, List.map_cons, List.map_map, List.length_cons, List.length_map] at hlt' ⊢
              exact Nat.succ_lt_succ hlt'
        exact absurd hg (ne_of_eq_of_ne (List.getElem?_eq_getElem hlen) (Option.some_ne_none _))
      | some v =>
        dsimp only [encBinList] at hg ihj ⊢
        rw [hg, Option.getD_some] at ihj
        rw [hg]
        simp only [Option.map_some, Option.getD_some, ihj, Nat.add_comm]

lemma parseBinFrom_tokenStarts (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    parseBinFrom (encBinList ms ++ suf) ((tokenStarts (encBinList ms ++ suf))[j]?.getD 0) = ms[j] := by
  rw [tokenStarts_encBinList ms suf j hj]
  have hsplit : ms = ms.take j ++ [ms[j]] ++ ms.drop (j + 1) := by
    have h1 := List.take_append_drop j ms
    have h2 : ms.drop j = [ms[j]] ++ ms.drop (j + 1) := by simpa using List.drop_eq_getElem_cons hj
    exact h1.symm.trans (congrArg (ms.take j ++ ·) h2) |>.trans (List.append_assoc _ _ _).symm
  have hstr : encBinList ms ++ suf = encBinList (ms.take j) ++ encBin ms[j] ++ (encBinList (ms.drop (j + 1)) ++ suf) := by
    conv_lhs => rw [hsplit]
    simp only [encBinList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hstr]
  exact parseBinFrom_eq _ _ _ (encBinList_length_even _)

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def dWRaw (xs : List Bool) : ℕ := (pRaw xs - 1).bits.length

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

def expBitsRaw (xs : List Bool) : List Bool := (qRaw xs - 2).bits

def negFRaw (xs : List Bool) : List ℕ :=
  ((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map fun j =>
    if parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0) = 0 then 0
    else pRaw xs - parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0)

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))

lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)

lemma poly_dWRaw : Automatic.Poly dWRaw := by
  unfold dWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp poly_pRaw (Automatic.Poly.const 1)))

lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

lemma poly_expBitsRaw : Automatic.Poly expBitsRaw := by
  unfold expBitsRaw
  exact poly_natBits_comp (poly_natSub_comp poly_qRaw (Automatic.Poly.const 2))

lemma poly_negFRaw : Automatic.Poly negFRaw := by
  unfold negFRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  have hxs : Automatic.Poly (fun x : List Bool × ℕ => x.1) := Automatic.Poly.fst
  have hj : Automatic.Poly (fun x : List Bool × ℕ => x.2) := Automatic.Poly.snd
  have htok : Automatic.Poly (fun x : List Bool × ℕ => (tokenStarts x.1)[2 + x.2]?.getD 0) :=
    Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp poly_tokenStarts hxs)
      (poly_natAdd_comp (Automatic.Poly.const 2) hj)
  have hc : Automatic.Poly (fun x : List Bool × ℕ => parseBinFrom x.1 ((tokenStarts x.1)[2 + x.2]?.getD 0)) :=
    poly_parseBinFrom_comp hxs htok
  exact Automatic.Poly.list_map
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hc (Automatic.Poly.const 0))
      (Automatic.Poly.const 0)
      (poly_natSub_comp (Automatic.Poly.comp poly_pRaw hxs) hc))
    hfilt

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_eq_encBinList (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ suf := by
  unfold FieldData.encData encBinList
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]
  exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma dWRaw_encData (D : FieldData) (k : ℕ) : dWRaw (D.encData ++ encNat k) = D.digitW := by
  unfold dWRaw; rw [pRaw_encData]; exact (digitW_eq_bits_length D).symm

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega

lemma expBitsRaw_encData (D : FieldData) (k : ℕ) : expBitsRaw (D.encData ++ encNat k) = (D.q - 2).bits := by
  unfold expBitsRaw; rw [qRaw_encData]

lemma negFRaw_encData (D : FieldData) (k : ℕ) : negFRaw (D.encData ++ encNat k) = negFList D := by
  unfold negFRaw negFList
  rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  obtain ⟨suf, hsuf⟩ := encData_eq_encBinList D
  have hstr : D.encData ++ encNat k =
      encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ (suf ++ encNat k) := by
    rw [hsuf, List.append_assoc]
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range]
    rw [hstr]
    have hj_lt : 2 + j < ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val).length := by
      simp; omega
    have hget := parseBinFrom_tokenStarts ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)
      (suf ++ encNat k) (2 + j) hj_lt
    have hms : ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)[2 + j] = (D.f.coeff j).val := by
      rw [List.getElem_append_right (by simp)]
      simp [show j < D.r + 1 by omega]
    rw [hms] at hget
    rw [hget]
    have hc_lt : (D.f.coeff j).val < D.p := ZMod.val_lt _
    by_cases hc0 : (D.f.coeff j).val = 0
    · simp [hc0]
    · rw [if_neg hc0, Nat.mod_eq_of_lt (by omega)]

def fuelVec (xs : List Bool) : List ℕ :=
  let a := true :: true :: xs
  let b := a.flatMap fun _ => a
  let c := b.flatMap fun _ => b
  let d := c.flatMap fun _ => c
  d.flatMap fun _ => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64

def fuelIdx (xs : List Bool) : List ℕ := List.range (fuelVec xs).length

def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((fuelTake fuel n).map (fun _ => true)) ++ [false]

def pow2Fuel (fuel : List ℕ) (n : ℕ) : ℕ := ((fuelTake fuel n).map (fun _ => false)).foldl (fun acc _ => 2 * acc) 1

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma flatMap_const_length {α β : Type} (xs : List α) (c : List β) :
    (xs.flatMap (fun _ => c)).length = xs.length * c.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma fuelVec_length (xs : List Bool) :
    (fuelVec xs).length = 262144 * (xs.length + 2) ^ 8 := by
  unfold fuelVec
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma poly_fuelIdx : Automatic.Poly fuelIdx := by
  unfold fuelIdx fuelVec
  have hxs : Automatic.Poly (fun xs : List Bool => true :: true :: xs) :=
    poly_cons_comp (Automatic.Poly.const true) (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have ha : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hxs) hxs
  have hb : Automatic.Poly (fun xs : List Bool =>
      ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst ha) ha
  have hc : Automatic.Poly (fun xs : List Bool =>
      (((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
          (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hb) hb
  have h64 : Automatic.Poly (fun _ : List Bool => List.range 64) := Automatic.Poly.const (List.range 64)
  have hc2 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h64) h64
  have hc3 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hc2) h64
  exact poly_list_indices_comp (Automatic.Poly.list_flatMap (poly_comp_fst hc3) hc)

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake) (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel : Automatic.Poly (fun p : List ℕ × ℕ => pow2Fuel p.1 p.2) := by
  have hop : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1) :=
    poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst
  have hfold : Automatic.Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop false 1 fun acc a => ?_⟩
    have hle : (2 * acc).bits.length ≤ acc.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have h := natBits_length_le_iff.mp (le_refl acc.bits.length); omega
    exact hle.trans (by change _ ≤ acc.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  have hf1 : Automatic.Poly (fun p : List ℕ × ℕ => (fuelTake p.1 p.2).map (fun _ => false)) :=
    Automatic.Poly.list_map (Automatic.Poly.const false) poly_fuelTake
  have h1 : Automatic.Poly (fun _ : List ℕ × ℕ => (1 : ℕ)) := Automatic.Poly.const 1
  rcases hf1 with ⟨Pf⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pf.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => pow2Fuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_pow2Fuel with ⟨Pp⟩
  exact ⟨((Pf.fanout Pn).comp Pp).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h12 := poly_append_comp (poly_encNatFuel_comp hF hg1) (poly_encNatFuel_comp hF hg21)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 (poly_encNatFuel_comp hF hg22)) h12

lemma poly_encRawLayerFuel : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) : encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by apply List.ext_getElem <;> simp
  rw [hrep]

lemma pow2Fuel_eq {F n : ℕ} (hn : n ≤ F) : pow2Fuel (List.range F) n = 2 ^ n := by
  unfold pow2Fuel fuelTake
  rw [filter_range_lt_eq hn]
  have h : ∀ acc, ((List.range n).map (fun _ => false)).foldl (fun a _ => 2 * a) acc = acc * 2 ^ n := by
    intro acc; induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), pow_succ]; ring
  simpa using h 1

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4, encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]; rw [encNatFuel_eq hc, List.flatMap_map]; congr 1
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g, ih (by simp at hc; omega)]

def rawCcx3 : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 2, 0),
   (4, 0, 2), (2, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0),
   (2, 2, 0), (4, 0, 2), (2, 2, 0), (0, 2, 0), (2, 1, 0), (4, 0, 1),
   (2, 0, 0), (1, 1, 0), (1, 1, 0), (1, 1, 0), (2, 1, 0), (4, 0, 1)]

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1, if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

lemma poly_rawCcx_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx
  have ha : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst
  have hb : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hc : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hg1 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hs1 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 0)) ha
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 1)) hb hc)
  have hs2 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 0)) ha
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 1)) hb hc))
    (Automatic.Poly.const 0)
  exact Automatic.Poly.list_map (Automatic.Poly.pair hg1 (Automatic.Poly.pair hs1 hs2)) (Automatic.Poly.const rawCcx3)

lemma poly_rawCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawCcx (a x) (b x) (c x)) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩; rcases poly_rawCcx_pair with ⟨Pr⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

def rawExpandOp (op : Op) : List (ℕ × ℕ × ℕ) :=
  if op.1 = 0 then [(3, op.2.1, 0)]
  else if op.1 = 1 then [(4, op.2.1, op.2.2.1)]
  else if op.1 = 2 then rawCcx op.2.1 op.2.2.1 op.2.2.2
  else []

def rawCompileOps (ops : List Op) : List (ℕ × ℕ × ℕ) := ops.flatMap rawExpandOp

lemma poly_rawExpandOp : Automatic.Poly rawExpandOp := by
  unfold rawExpandOp
  have h0 : Automatic.Poly (fun op : Op => op.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun op : Op => op.2.1) := Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun op : Op => op.2.2.1) := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h3 : Automatic.Poly (fun op : Op => op.2.2.2) := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 0))
    (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 3) (Automatic.Poly.pair h1 (Automatic.Poly.const 0))) (Automatic.Poly.const []))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 1))
      (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 4) (Automatic.Poly.pair h1 h2)) (Automatic.Poly.const []))
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 2))
        (poly_rawCcx_comp h1 h2 h3) (Automatic.Poly.const [])))

lemma poly_rawCompileOps_comp {α : Type} [Automatic.Coding α] {ops : α → List Op} (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x => rawCompileOps (ops x)) := by
  have hraw : Automatic.Poly rawCompileOps :=
    Automatic.Poly.list_flatMap (Automatic.Poly.comp poly_rawExpandOp Automatic.Poly.snd) Automatic.Poly.identity
  rcases hops with ⟨Po⟩; rcases hraw with ⟨Pc⟩
  exact ⟨(Po.comp Pc).congr _ (fun _ => rfl)⟩

lemma expandOp_toRawInstr {W : ℕ} (op : Op) (hv : ValidOp W op) :
    (expandOp W op).map toRawInstr = rawExpandOp op := by
  by_cases h0 : op.1 = 0
  · have hlt : op.2.1 < W := by simpa [ValidOp, h0] using hv
    simp [expandOp, rawExpandOp, h0, hlt, toRawInstr]
  · by_cases h1 : op.1 = 1
    · rcases hv with ⟨h0', _⟩ | ⟨_, ha, hb, hne⟩ | ⟨h2', _⟩
      · exact absurd h0' h0
      · simp [expandOp, rawExpandOp, h0, h1, ha, hb, hne, toRawInstr]
      · omega
    · rcases hv with ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
      · exact absurd h0' h0
      · exact absurd h1' h1
      · simp [expandOp, rawExpandOp, h0, h1, h2, ha, hb, hc, h12, h13, h23,
          mapCirc, ccx3, ccx3Mid, tdg, rawCcx, rawCcx3, wire3, toRawInstr, mapInstr]
        repeat (first | exact rfl | constructor)

lemma compileOps_toRawInstr {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    (compileOps W ops).map toRawInstr = rawCompileOps ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [compileOps, rawCompileOps, List.flatMap_cons, List.map_append]
    dsimp only [compileOps] at ih
    rw [expandOp_toRawInstr op (hv op List.mem_cons_self),
      ih (fun g hg => hv g (List.mem_cons_of_mem op hg))]
    rfl

-- Poly combinators directly on Op builders

lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) :=
  Automatic.Poly.list_filter (f := fun x i => decide (i < n x))
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_comp_fst hn)) hf

lemma poly_opX_comp {α : Type} [Automatic.Coding α] {i : α → ℕ} (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => opX (i x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 0)
    (Automatic.Poly.pair hi (Automatic.Poly.pair (Automatic.Poly.const 0) (Automatic.Poly.const 0)))

lemma poly_opCnot_comp {α : Type} [Automatic.Coding α] {c t : α → ℕ} (hc : Automatic.Poly c) (ht : Automatic.Poly t) :
    Automatic.Poly (fun x => opCnot (c x) (t x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 1)
    (Automatic.Poly.pair hc (Automatic.Poly.pair ht (Automatic.Poly.const 0)))

lemma poly_opCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => opCcx (a x) (b x) (c x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 2) (Automatic.Poly.pair ha (Automatic.Poly.pair hb hc))

lemma poly_cnotCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => cnotCopyOps (fuel x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCnot_comp (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCcx_comp (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyInvOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyInvOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  poly_append_comp (poly_cons_comp (poly_opX_comp hc) (poly_ctrlCopyOps_comp hf hc hs hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_swapRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => swapRangeOps (fuel x) (a x) (b x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hbi)
      (poly_cons_comp (poly_opCnot_comp hbi hai)
        (poly_cons_comp (poly_opCnot_comp hai hbi) (Automatic.Poly.const []))))
    (poly_rangeFuel_comp hf hl)

lemma poly_initConstOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst val len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hv : Automatic.Poly val) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => initConstOps (fuel x) (dst x) (val x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (Automatic.Poly.list_filter (f := fun x i => (val x).bits[i]?.getD false)
      (Automatic.Poly.list_getD_comp false (poly_natBits_comp (poly_comp_fst hv)) Automatic.Poly.snd)
      (poly_rangeFuel_comp hf hl))

lemma poly_flipRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => flipRangeOps (fuel x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_rippleAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b d c len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b)
    (hd : Automatic.Poly d) (hc : Automatic.Poly c) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => rippleAddOps (fuel x) (a x) (b x) (d x) (c x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  have hdi : Automatic.Poly (fun p : α × ℕ => d p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd
  have hci : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hc) Automatic.Poly.snd
  have hci1 : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2 + 1) := poly_natAdd_comp hci (Automatic.Poly.const 1)
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hdi)
      (poly_cons_comp (poly_opCnot_comp hbi hdi)
        (poly_cons_comp (poly_opCcx_comp hai hbi hci1)
          (poly_cons_comp (poly_opCcx_comp hdi hci hci1)
            (poly_cons_comp (poly_opCnot_comp hci hdi) (Automatic.Poly.const []))))))
    (poly_rangeFuel_comp hf hl)

lemma poly_modReduceOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {xDst sOff scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hx : Automatic.Poly xDst) (hs : Automatic.Poly sOff)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modReduceOps (fuel x) (xDst x) (sOff x) (scr x) (K x) (L x)) := by
  have hcomp : Automatic.Poly (fun x => modReduceComp (fuel x) (sOff x) (scr x) (K x) (L x)) :=
    poly_append_comp (poly_initConstOps_comp hf hscr hK hL)
      (poly_rippleAddOps_comp hf hs hscr (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL)
  have hcopy : Automatic.Poly (fun x => modReduceCopy (fuel x) (xDst x) (sOff x) (scr x) (L x)) :=
    poly_append_comp
      (poly_ctrlCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (poly_natAdd_comp hscr hL) hx hL)
      (poly_ctrlCopyInvOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) hs hx hL)
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modAddOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hcomp := poly_rippleAddOps_comp hf ha hb hscr (poly_natAdd_comp hscr hL) hL
  have hcopy := poly_modReduceOps_comp hf hd hscr
    (poly_natAdd_comp hscr (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) hL) (Automatic.Poly.const 1))) hK hL
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modSubOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) := by
  have hs31 : Automatic.Poly (fun x => scr x + 3 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (Automatic.Poly.const 1)
  have hs51 : Automatic.Poly (fun x => scr x + 5 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 5) hL)) (Automatic.Poly.const 1)
  have hcomp := poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_initConstOps_comp hf hscr hM hL)
            (poly_rippleAddOps_comp hf hscr ha (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL))
          (poly_cnotCopyOps_comp hf hb hs31 hL))
        (poly_flipRangeOps_comp hf hs31 hL))
      (poly_cons_comp (poly_opX_comp hs51) (Automatic.Poly.const [])))
    (poly_rippleAddOps_comp hf (poly_natAdd_comp hscr hL) hs31
      (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1)) hs51 hL)
  have hred := poly_modReduceOps_comp hf hd
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1))
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 6) hL)) (Automatic.Poly.const 2)) hK hL
  exact poly_append_comp (poly_append_comp hcomp hred) (poly_listReverse_comp hcomp)

def allZeroInnerRaw (ws : List ℕ) (accStart : ℕ) : List Op :=
  if ws.length = 0 then []
  else
    ws.map opX ++ [opCnot (ws.head?.getD 0) accStart] ++
    ((List.range ws.length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart + (i - 1)) (ws[i]?.getD 0) (accStart + i))

def allZeroFlagOpsRaw (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  if ws.length = 0 then [opX flag]
  else
    let comp := allZeroInnerRaw ws accStart
    comp ++ [opCnot (accStart + (ws.length - 1)) flag] ++ comp.reverse

lemma allZeroLoop_eq_range (accStart idx : ℕ) (rest : List ℕ) :
    allZeroLoop accStart idx rest =
      (List.range rest.length).map (fun j => opCcx (accStart + idx + j) (rest[j]?.getD 0) (accStart + idx + j + 1)) := by
  induction rest generalizing idx with
  | nil => rfl
  | cons w ws ih =>
    simp only [allZeroLoop, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [ih (idx + 1)]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getElem?_cons_succ, show accStart + (idx + 1) + j = accStart + idx + (j + 1) by omega]

lemma allZeroFlagOpsRaw_eq (ws : List ℕ) (accStart flag : ℕ) :
    allZeroFlagOpsRaw ws accStart flag = allZeroFlagOps ws accStart flag := by
  cases ws with
  | nil => simp [allZeroFlagOpsRaw, allZeroFlagOps]
  | cons w rest =>
    have hcomp : allZeroInnerRaw (w :: rest) accStart = allZeroInner (w :: rest) accStart := by
      unfold allZeroInnerRaw allZeroInner
      rw [if_neg (by simp)]
      congr 1
      have hr : (List.range (rest.length + 1)).filter (fun i => decide (1 ≤ i)) =
          (List.range rest.length).map (· + 1) := by
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [decide_eq_false (by omega : ¬ 1 ≤ 0), Bool.false_eq_true, ↓reduceIte, List.filter_map,
          Function.comp_def]
        have htr : (List.range rest.length).filter (fun i => decide (1 ≤ i + 1)) = List.range rest.length := by
          rw [List.filter_eq_self]; intro i _; simp
        rw [htr]
      rw [List.length_cons, hr, List.map_map, allZeroLoop_eq_range accStart 0 rest]
      refine List.map_congr_left fun j _ => ?_
      simp [Function.comp, Nat.add_assoc]
    simp only [allZeroFlagOpsRaw, allZeroFlagOps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, hcomp]
    simp

lemma poly_allZeroFlagOpsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOpsRaw (ws x) (accStart x) (flag x)) := by
  have hlen : Automatic.Poly (fun x => (ws x).length) := Automatic.Poly.comp Automatic.Poly.list_length hws
  have hmapX : Automatic.Poly (fun x => (ws x).map opX) :=
    Automatic.Poly.list_map (poly_opX_comp Automatic.Poly.snd) hws
  have hhead : Automatic.Poly (fun x => (ws x).head?.getD 0) :=
    Automatic.Poly.list_head_comp 0 hws
  have hloop : Automatic.Poly (fun x => ((List.range (ws x).length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart x + (i - 1)) ((ws x)[i]?.getD 0) (accStart x + i))) :=
    Automatic.Poly.list_map
      (poly_opCcx_comp
        (poly_natAdd_comp (poly_comp_fst hacc) (poly_natSub_comp Automatic.Poly.snd (Automatic.Poly.const 1)))
        (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hws) Automatic.Poly.snd)
        (poly_natAdd_comp (poly_comp_fst hacc) Automatic.Poly.snd))
      (Automatic.Poly.list_filter (f := fun _ i => decide (1 ≤ i))
        (Automatic.Poly.nat_le_comp (Automatic.Poly.const 1) Automatic.Poly.snd)
        (poly_list_indices_comp hws))
  have hinner : Automatic.Poly (fun x => allZeroInnerRaw (ws x) (accStart x)) :=
    Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
      (Automatic.Poly.const [])
      (poly_append_comp (poly_append_comp hmapX (poly_cons_comp (poly_opCnot_comp hhead hacc) (Automatic.Poly.const []))) hloop)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
    (poly_cons_comp (poly_opX_comp hflag) (Automatic.Poly.const []))
    (poly_append_comp
      (poly_append_comp hinner
        (poly_cons_comp
          (poly_opCnot_comp (poly_natAdd_comp hacc (poly_natSub_comp hlen (Automatic.Poly.const 1))) hflag)
          (Automatic.Poly.const [])))
      (poly_listReverse_comp hinner))

lemma poly_allZeroFlagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOps (ws x) (accStart x) (flag x)) := by
  rcases poly_allZeroFlagOpsRaw_comp hws hacc hflag with ⟨P⟩
  exact ⟨P.congr _ fun x => allZeroFlagOpsRaw_eq (ws x) (accStart x) (flag x)⟩

lemma poly_muxCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl aOff bOff dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => muxCopyOps (fuel x) (ctrl x) (aOff x) (bOff x) (dst x) (len x)) :=
  poly_append_comp
    (poly_append_comp
      (poly_append_comp (poly_ctrlCopyOps_comp hf hc ha hd hl) (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const [])))
      (poly_ctrlCopyOps_comp hf hc hb hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_modMulPOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modMulPOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hf' : Automatic.Poly (fun p : α × ℕ => fuel p.1) := poly_comp_fst hf
  have ha' : Automatic.Poly (fun p : α × ℕ => aOff p.1) := poly_comp_fst ha
  have hs' : Automatic.Poly (fun p : α × ℕ => scr p.1) := poly_comp_fst hscr
  have hK' : Automatic.Poly (fun p : α × ℕ => K p.1) := poly_comp_fst hK
  have hL' : Automatic.Poly (fun p : α × ℕ => L p.1) := poly_comp_fst hL
  have hj : Automatic.Poly (fun p : α × ℕ => p.2) := Automatic.Poly.snd
  have hjL := poly_natMul_comp hj hL'
  have hj1L := poly_natMul_comp (poly_natAdd_comp hj (Automatic.Poly.const 1)) hL'
  have hacc := poly_natAdd_comp hs' hjL
  have hacc1 := poly_natAdd_comp hs' hj1L
  have hdblBase := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hL' (Automatic.Poly.const 1)) hL')
  have hdbl := poly_natAdd_comp hdblBase hjL
  have hdbl1 := poly_natAdd_comp hdblBase hj1L
  have hsum := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hL' (Automatic.Poly.const 1))) hL')) hjL
  have htmp := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 2)) hL')
  have hmScr := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 3)) hL')
  have hstep : Automatic.Poly (fun p : α × ℕ => modMulStepOps (fuel p.1) (aOff p.1) (scr p.1) (K p.1) (L p.1) p.2) :=
    poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_modAddOps_comp hf' hacc hdbl hsum hmScr hK' hL')
            (poly_muxCopyOps_comp hf' (poly_natAdd_comp ha' hj) hsum hacc hacc1 hL'))
          (poly_cnotCopyOps_comp hf' hdbl htmp hL'))
        (poly_modAddOps_comp hf' hdbl htmp hdbl1 hmScr hK' hL'))
      (poly_cnotCopyOps_comp hf' hdbl htmp hL')
  have hcomp : Automatic.Poly (fun x => modMulPComp (fuel x) (aOff x) (bOff x) (scr x) (K x) (L x)) :=
    poly_append_comp
      (poly_cnotCopyOps_comp hf hb (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hL (Automatic.Poly.const 1)) hL)) hL)
      (Automatic.Poly.list_flatMap hstep (poly_rangeFuel_comp hf hL))
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hL hL)) hd hL))
    (poly_listReverse_comp hcomp)

lemma poly_fqAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqAddOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqSubOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modSubOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hM) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqScalarMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r cOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hc : Automatic.Poly cOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqScalarMulOps (fuel x) (r x) (cOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modMulPOps_comp (poly_comp_fst hf) (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqMulXOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (hx : Automatic.Poly xOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulXOps (fuel x) (negF x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hp1 := Automatic.Poly.list_flatMap
    (f := fun x j => initConstOps (fuel x) (scr x + j * L x) ((negF x)[j]?.getD 0) (L x))
    (poly_initConstOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hnf) Automatic.Poly.snd)
      (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)
  have hp2 := poly_fqScalarMulOps_comp hf hr
    (poly_natAdd_comp hx (poly_natMul_comp (poly_natSub_comp hr (Automatic.Poly.const 1)) hL))
    hscr (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hR)) hK hL
  have hp3 := poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hL
  have hp4 := Automatic.Poly.list_flatMap
    (f := fun x j => modAddOps (fuel x) (xOff x + j * L x) (scr x + (r x * L x) + (j + 1) * L x)
      (scr x + 2 * (r x * L x) + (j + 1) * L x) (scr x + 3 * (r x * L x)) (K x) (L x))
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hx) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_comp_fst hR))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hR)))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hR)))
      (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf (poly_natSub_comp hr (Automatic.Poly.const 1)))
  have hcomp := poly_append_comp (poly_append_comp (poly_append_comp hp1 hp2) hp3) hp4
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulOps (fuel x) (negF x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hR' := poly_comp_fst (β := ℕ) hR
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hacc := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hacc1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hshift := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hterm := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hsub := poly_natAdd_comp hs'
    (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR')
  have hstep := poly_append_comp
    (poly_append_comp
      (poly_fqMulXOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hacc hshift hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_fqScalarMulOps_comp (poly_comp_fst hf) (poly_comp_fst hr)
        (poly_natAdd_comp (poly_comp_fst ha)
          (poly_natMul_comp (poly_natSub_comp (poly_natSub_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) Automatic.Poly.snd) (poly_comp_fst hL)))
        (poly_comp_fst hb) hterm hsub (poly_comp_fst hK) (poly_comp_fst hL)))
    (poly_fqAddOps_comp (poly_comp_fst hf) (poly_comp_fst hr) hshift hterm hacc1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
  have hcomp := Automatic.Poly.list_flatMap
    (f := fun x k =>
      fqMulXOps (fuel x) (negF x) (r x) (scr x + k * (r x * L x)) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqScalarMulOps (fuel x) (r x) (aOff x + (r x - 1 - k) * L x) (bOff x)
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqAddOps (fuel x) (r x) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (k + 1) * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x))
    hstep (poly_rangeFuel_comp hf hr)
  exact poly_append_comp (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hr hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqPowOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {expBits : α → List Bool} {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (he : Automatic.Poly expBits)
    (hr : Automatic.Poly r) (hx : Automatic.Poly xOff) (hd : Automatic.Poly dst)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqPowOps (fuel x) (negF x) (expBits x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hE : Automatic.Poly (fun x => (expBits x).length) := Automatic.Poly.comp Automatic.Poly.list_length he
  have hR' := poly_comp_fst (β := ℕ) hR
  have hE' := poly_comp_fst (β := ℕ) hE
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hsq := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hsq1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hres := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp Automatic.Poly.snd hR')
  have hres1 := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hsub := poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hE' (Automatic.Poly.const 1))) hR')
  have hbit := Automatic.Poly.list_getD_comp false (poly_comp_fst he) Automatic.Poly.snd
  have hstep := poly_append_comp
    (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hsq hsq hsq1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
    (Automatic.Poly.ite hbit
      (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hres hsq hres1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_cnotCopyOps_comp (poly_comp_fst hf) hres hres1 hR'))
  have hcomp : Automatic.Poly (fun x => fqPowComp (fuel x) (negF x) (expBits x) (r x) (xOff x) (scr x) (K x) (L x)) := poly_append_comp
    (poly_append_comp (poly_cnotCopyOps_comp hf hx hscr hR)
      (poly_cons_comp (poly_opX_comp (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hR))) (Automatic.Poly.const [])))
    (Automatic.Poly.list_flatMap
      (f := fun x t =>
        fqMulOps (fuel x) (negF x) (r x) (scr x + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x) ++
        (if (expBits x)[t]?.getD false then
          fqMulOps (fuel x) (negF x) (r x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x)
         else cnotCopyOps (fuel x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (r x * L x)))
      hstep (poly_rangeFuel_comp hf hE))
  exact poly_append_comp
    (poly_append_comp hcomp
      (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hE) hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_copyInRegOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {e r dW dst L : α → ℕ}
    (hf : Automatic.Poly fuel) (he : Automatic.Poly e) (hr : Automatic.Poly r)
    (hdW : Automatic.Poly dW) (hdst : Automatic.Poly dst) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => copyInRegOps (fuel x) (e x) (r x) (dW x) (dst x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_cnotCopyOps_comp (poly_comp_fst hf)
      (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (poly_comp_fst he) (poly_comp_fst hr)) Automatic.Poly.snd) (poly_comp_fst hdW))
      (poly_natAdd_comp (poly_comp_fst hdst) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hdW))
    (poly_rangeFuel_comp hf hr)

lemma poly_copyOutInRegOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {e r dW src L : α → ℕ}
    (hf : Automatic.Poly fuel) (he : Automatic.Poly e) (hr : Automatic.Poly r)
    (hdW : Automatic.Poly dW) (hsrc : Automatic.Poly src) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => copyOutInRegOps (fuel x) (e x) (r x) (dW x) (src x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_cnotCopyOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hsrc) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (poly_comp_fst he) (poly_comp_fst hr)) Automatic.Poly.snd) (poly_comp_fst hdW))
      (poly_comp_fst hdW))
    (poly_rangeFuel_comp hf hr)

lemma poly_copyOutTagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r dW labW src dstTag : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW)
    (hsrc : Automatic.Poly src) (hdst : Automatic.Poly dstTag) :
    Automatic.Poly (fun x => copyOutTagOps (fuel x) (r x) (dW x) (labW x) (src x) (dstTag x)) :=
  Automatic.Poly.list_flatMap
    (poly_cnotCopyOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hsrc) (poly_natMul_comp Automatic.Poly.snd (poly_natAdd_comp (poly_comp_fst hdW) (Automatic.Poly.const 2))))
      (poly_natAdd_comp (poly_comp_fst hdst) (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hlabW)))
      (poly_comp_fst hdW))
    (poly_rangeFuel_comp hf hr)

lemma poly_copyFromOutTagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r dW labW srcTag dst : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW)
    (hsrc : Automatic.Poly srcTag) (hdst : Automatic.Poly dst) :
    Automatic.Poly (fun x => copyFromOutTagOps (fuel x) (r x) (dW x) (labW x) (srcTag x) (dst x)) :=
  Automatic.Poly.list_flatMap
    (poly_cnotCopyOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hsrc) (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hlabW)))
      (poly_natAdd_comp (poly_comp_fst hdst) (poly_natMul_comp Automatic.Poly.snd (poly_natAdd_comp (poly_comp_fst hdW) (Automatic.Poly.const 2))))
      (poly_comp_fst hdW))
    (poly_rangeFuel_comp hf hr)

lemma poly_encTotalW_comp {α : Type} [Automatic.Coding α] {E r dW labW : α → ℕ}
    (hE : Automatic.Poly E) (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => encTotalW (E x) (r x) (dW x) (labW x)) := by
  have hL := poly_natAdd_comp hdW (Automatic.Poly.const 2)
  have hR := poly_natMul_comp hr hL
  have hinW := poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 4) hr) hdW
  have houtW := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 4) (poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW))
  have hout := Automatic.Poly.ite_prop (Automatic.Poly.nat_le_comp hinW houtW) houtW hinW
  have hscr := poly_natAdd_comp hout houtW
  have hfqMulXScr := poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hR)
    (poly_natAdd_comp (poly_natAdd_comp (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 3) hL) hL) (poly_natMul_comp (Automatic.Poly.const 8) hL)) (Automatic.Poly.const 2))
  have hfqMulScr := poly_natAdd_comp (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hr) (Automatic.Poly.const 1)) hR) hfqMulXScr
  have hfqPowScr := poly_natAdd_comp (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hE (Automatic.Poly.const 1))) hR) hfqMulScr
  have htot := poly_natAdd_comp (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 15) hR)) hfqPowScr) (Automatic.Poly.const 1)
  rcases htot with ⟨P⟩
  exact ⟨P.congr _ fun x => by dsimp [encTotalW, encScrStart, encOutStart, encInW, encOutW, fqPowScrW, fqMulScrW, fqMulXScrW, modMulScrW]; rw [Nat.max_def]⟩

lemma poly_allZeroWiresFuel_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {cOff r dW L : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly cOff) (hr : Automatic.Poly r)
    (hdW : Automatic.Poly dW) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => allZeroWiresFuel (fuel x) (cOff x) (r x) (dW x) (L x)) :=
  Automatic.Poly.list_flatMap
    (Automatic.Poly.list_map
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst (poly_comp_fst hc)) (poly_natMul_comp (poly_comp_fst Automatic.Poly.snd) (poly_comp_fst (poly_comp_fst hL)))) Automatic.Poly.snd)
      (poly_rangeFuel_comp (poly_comp_fst hf) (poly_comp_fst hdW)))
    (poly_rangeFuel_comp hf hr)

lemma poly_encOutStart_comp {α : Type} [Automatic.Coding α] {r dW labW : α → ℕ}
    (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => encOutStart (r x) (dW x) (labW x)) := by
  have hinW := poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 4) hr) hdW
  have hT := poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW
  have houtW := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 4) hT)
  rcases Automatic.Poly.ite_prop (Automatic.Poly.nat_le_comp hinW houtW) houtW hinW with ⟨P⟩
  exact ⟨P.congr _ fun x => by simp only [encOutStart, encInW, encOutW, Nat.max_def]⟩

lemma poly_fwdComp_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α → List ℕ} {negF : α → List ℕ} {expBits : α → List Bool} {r dW labW M K : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (he : Automatic.Poly expBits)
    (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW)
    (hM : Automatic.Poly M) (hK : Automatic.Poly K) :
    Automatic.Poly (fun x => fwdComp (fuel x) (negF x) (expBits x) (r x) (dW x) (labW x) (M x) (K x)) := by
  have hL := poly_natAdd_comp hdW (Automatic.Poly.const 2)
  have hR := poly_natMul_comp hr hL
  have hT := poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW
  have houtW := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 4) hT)
  have hout := poly_encOutStart_comp hr hdW hlabW
  have hscr : Automatic.Poly (fun x => encScrStart (r x) (dW x) (labW x)) := poly_natAdd_comp hout houtW
  have hz := poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 14) hR)
  have hwk := poly_natAdd_comp hz (Automatic.Poly.const 1)
  have hreg1 := poly_natAdd_comp hscr hR
  have hreg := fun m => poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const m) hR)
  have ha1 := poly_append_comp (poly_copyInRegOps_comp hf (Automatic.Poly.const 0) hr hdW hscr hL)
    (poly_copyInRegOps_comp hf (Automatic.Poly.const 1) hr hdW hreg1 hL)
  have ha2 := poly_append_comp (poly_append_comp ha1 (poly_copyInRegOps_comp hf (Automatic.Poly.const 2) hr hdW (hreg 2) hL))
    (poly_copyInRegOps_comp hf (Automatic.Poly.const 3) hr hdW (hreg 3) hL)
  have ha3 := poly_append_comp ha2 (poly_allZeroFlagOps_comp (poly_allZeroWiresFuel_comp hf (hreg 2) hr hdW hL) hwk hz)
  have ha4 := poly_append_comp ha3 (poly_fqPowOps_comp hf hnf he hr (hreg 2) (hreg 4) hwk hK hL)
  have ha5 := poly_append_comp ha4 (poly_fqMulOps_comp hf hnf hr hscr (hreg 4) (hreg 6) hwk hK hL)
  have ha6 := poly_append_comp ha5 (poly_append_comp (poly_cons_comp (poly_opX_comp hz) (poly_ctrlCopyOps_comp hf hz (hreg 6) (hreg 5) hR)) (poly_cons_comp (poly_opX_comp hz) (Automatic.Poly.const [])))
  have ha7 := poly_append_comp ha6 (poly_fqMulOps_comp hf hnf hr (hreg 5) (hreg 3) (hreg 7) hwk hK hL)
  have ha8 := poly_append_comp ha7 (poly_fqSubOps_comp hf hr hreg1 (hreg 7) (hreg 8) hwk hM hK hL)
  have ha9 := poly_append_comp ha8 (poly_muxCopyOps_comp hf hz hscr (hreg 2) (hreg 9) hR)
  have ha10 := poly_append_comp ha9 (poly_muxCopyOps_comp hf hz (hreg 3) (hreg 8) (hreg 10) hR)
  have ha11 := poly_append_comp ha10 (poly_muxCopyOps_comp hf hz hreg1 (hreg 3) (hreg 11) hR)
  have ha12 := poly_append_comp ha11 (poly_fqPowOps_comp hf hnf he hr (hreg 10) (hreg 12) hwk hK hL)
  exact poly_append_comp ha12 (poly_fqMulOps_comp hf hnf hr (hreg 11) (hreg 12) (hreg 13) hwk hK hL)

lemma poly_fwdCopyOut_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α → List ℕ} {r dW labW : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => fwdCopyOut (fuel x) (r x) (dW x) (labW x)) := by
  have hL := poly_natAdd_comp hdW (Automatic.Poly.const 2)
  have hR := poly_natMul_comp hr hL
  have hT := poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW
  have houtW := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 4) hT)
  have hout := poly_encOutStart_comp hr hdW hlabW
  have hscr : Automatic.Poly (fun x => encScrStart (r x) (dW x) (labW x)) := poly_natAdd_comp hout houtW
  have hz := poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 14) hR)
  have hreg := fun m => poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const m) hR)
  have hout1 := poly_natAdd_comp hout (Automatic.Poly.const 1)
  have hb0 := poly_cons_comp (poly_opX_comp hz) (poly_cons_comp (poly_opCnot_comp hz hout) (poly_cons_comp (poly_opX_comp hz) (Automatic.Poly.const [])))
  have hb1 := poly_append_comp hb0 (poly_copyOutTagOps_comp hf hr hdW hlabW (hreg 5) hout1)
  have hb2 := poly_append_comp hb1 (poly_copyOutTagOps_comp hf hr hdW hlabW (hreg 9) (poly_natAdd_comp hout1 hT))
  have hb3 := poly_append_comp hb2 (poly_copyOutTagOps_comp hf hr hdW hlabW (hreg 10) (poly_natAdd_comp hout1 (poly_natMul_comp (Automatic.Poly.const 2) hT)))
  exact poly_append_comp hb3 (poly_copyOutTagOps_comp hf hr hdW hlabW (hreg 13) (poly_natAdd_comp hout1 (poly_natMul_comp (Automatic.Poly.const 3) hT)))

lemma poly_bwdComp_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α → List ℕ} {negF : α → List ℕ} {r dW labW K : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF)
    (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW) (hK : Automatic.Poly K) :
    Automatic.Poly (fun x => bwdComp (fuel x) (negF x) (r x) (dW x) (labW x) (K x)) := by
  have hL := poly_natAdd_comp hdW (Automatic.Poly.const 2)
  have hR := poly_natMul_comp hr hL
  have hT := poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW
  have houtW := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 4) hT)
  have hout := poly_encOutStart_comp hr hdW hlabW
  have hscr : Automatic.Poly (fun x => encScrStart (r x) (dW x) (labW x)) := poly_natAdd_comp hout houtW
  have hz := poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 14) hR)
  have hwk := poly_natAdd_comp hz (Automatic.Poly.const 1)
  have hreg1 := poly_natAdd_comp hscr hR
  have hreg := fun m => poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const m) hR)
  have hout1 := poly_natAdd_comp hout (Automatic.Poly.const 1)
  have hc0 := poly_cons_comp (poly_opCnot_comp hout hz) (Automatic.Poly.const [])
  have hc1 := poly_append_comp hc0 (poly_copyFromOutTagOps_comp hf hr hdW hlabW hout1 hscr)
  have hc2 := poly_append_comp hc1 (poly_copyFromOutTagOps_comp hf hr hdW hlabW (poly_natAdd_comp hout1 hT) hreg1)
  have hc3 := poly_append_comp hc2 (poly_copyFromOutTagOps_comp hf hr hdW hlabW (poly_natAdd_comp hout1 (poly_natMul_comp (Automatic.Poly.const 2) hT)) (hreg 2))
  have hc4 := poly_append_comp hc3 (poly_copyFromOutTagOps_comp hf hr hdW hlabW (poly_natAdd_comp hout1 (poly_natMul_comp (Automatic.Poly.const 3) hT)) (hreg 3))
  have hc5 := poly_append_comp hc4 (poly_fqMulOps_comp hf hnf hr (hreg 3) (hreg 2) (hreg 4) hwk hK hL)
  have hc6 := poly_append_comp hc5 (poly_fqMulOps_comp hf hnf hr hscr hreg1 (hreg 5) hwk hK hL)
  have hc7 := poly_append_comp hc6 (poly_fqMulOps_comp hf hnf hr hscr (hreg 4) (hreg 6) hwk hK hL)
  have hc8 := poly_append_comp hc7 (poly_fqAddOps_comp hf hr (hreg 6) (hreg 2) (hreg 7) hwk hK hL)
  have hc9 := poly_append_comp hc8 (poly_muxCopyOps_comp hf hz (hreg 5) hreg1 (hreg 8) hR)
  have hc10 := poly_append_comp hc9 (poly_muxCopyOps_comp hf hz (hreg 7) (hreg 4) (hreg 9) hR)
  have hc11 := poly_append_comp hc10 (poly_ctrlCopyOps_comp hf hz hreg1 (hreg 10) hR)
  exact poly_append_comp hc11 (poly_muxCopyOps_comp hf hz (hreg 4) (hreg 2) (hreg 11) hR)

lemma poly_bwdCopyIn_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α → List ℕ} {r dW labW : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW) :
    Automatic.Poly (fun x => bwdCopyIn (fuel x) (r x) (dW x) (labW x)) := by
  have hL := poly_natAdd_comp hdW (Automatic.Poly.const 2)
  have hR := poly_natMul_comp hr hL
  have hT := poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW
  have houtW := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 4) hT)
  have hscr : Automatic.Poly (fun x => encScrStart (r x) (dW x) (labW x)) := poly_natAdd_comp (poly_encOutStart_comp hr hdW hlabW) houtW
  have hreg := fun m => poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const m) hR)
  have hd0 := poly_append_comp (poly_copyOutInRegOps_comp hf (Automatic.Poly.const 0) hr hdW (hreg 8) hL)
    (poly_copyOutInRegOps_comp hf (Automatic.Poly.const 1) hr hdW (hreg 9) hL)
  have hd1 := poly_append_comp hd0 (poly_copyOutInRegOps_comp hf (Automatic.Poly.const 2) hr hdW (hreg 10) hL)
  exact poly_append_comp hd1 (poly_copyOutInRegOps_comp hf (Automatic.Poly.const 3) hr hdW (hreg 11) hL)

lemma poly_encClassOps_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α → List ℕ} {negF : α → List ℕ} {expBits : α → List Bool} {r dW labW M K : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (he : Automatic.Poly expBits)
    (hr : Automatic.Poly r) (hdW : Automatic.Poly dW) (hlabW : Automatic.Poly labW)
    (hM : Automatic.Poly M) (hK : Automatic.Poly K) :
    Automatic.Poly (fun x => encClassOps (fuel x) (negF x) (expBits x) (r x) (dW x) (labW x) (M x) (K x)) := by
  have hT := poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hlabW
  have houtW := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 4) hT)
  have hout := poly_encOutStart_comp hr hdW hlabW
  have hfwdComp := poly_fwdComp_comp hf hnf he hr hdW hlabW hM hK
  have hfwdCopy := poly_fwdCopyOut_comp hf hr hdW hlabW
  have hfwd : Automatic.Poly (fun x => fwdOps (fuel x) (negF x) (expBits x) (r x) (dW x) (labW x) (M x) (K x)) :=
    poly_append_comp (poly_append_comp hfwdComp hfwdCopy) (poly_listReverse_comp hfwdComp)
  have hbwdComp := poly_bwdComp_comp hf hnf hr hdW hlabW hK
  have hbwdCopy := poly_bwdCopyIn_comp hf hr hdW hlabW
  have hbwd : Automatic.Poly (fun x => bwdOps (fuel x) (negF x) (r x) (dW x) (labW x) (K x)) :=
    poly_append_comp (poly_append_comp hbwdComp hbwdCopy) (poly_listReverse_comp hbwdComp)
  exact poly_append_comp (poly_append_comp hfwd (poly_listReverse_comp hbwd))
    (poly_swapRangeOps_comp hf (Automatic.Poly.const 0) hout houtW)

def encClassBuilder (xs : List Bool) : List Bool :=
  let F := fuelIdx xs
  let r := rRaw xs
  let dW := dWRaw xs
  let labW := labWRaw xs
  let M := pRaw xs
  let L := dW + 2
  let K := pow2Fuel F L - M
  let expBits := expBitsRaw xs
  let negF := negFRaw xs
  let W := encTotalW expBits.length r dW labW
  let ops := encClassOps F negF expBits r dW labW M K
  encNatFuel F W ++ encRawLayerFuel F (rawCompileOps ops)

lemma poly_encClassBuilder : Automatic.Poly encClassBuilder := by
  unfold encClassBuilder; dsimp only
  have hF := poly_fuelIdx
  have hr := poly_rRaw
  have hdW := poly_dWRaw
  have hlabW := poly_labWRaw
  have hM := poly_pRaw
  have hL := poly_natAdd_comp hdW (Automatic.Poly.const 2)
  have hK := poly_natSub_comp (poly_pow2Fuel_comp hF hL) hM
  have hexp := poly_expBitsRaw
  have hnegF := poly_negFRaw
  have hW := poly_encTotalW_comp (Automatic.Poly.comp Automatic.Poly.list_length hexp) hr hdW hlabW
  have hops := poly_encClassOps_comp hF hnegF hexp hr hdW hlabW hM hK
  exact poly_append_comp (poly_encNatFuel_comp hF hW)
    (poly_encRawLayerFuel_comp hF (poly_rawCompileOps_comp hops))

lemma digitW_le_encData (D : FieldData) : D.digitW ≤ D.encData.length := by
  rw [digitW_eq_bits_length]
  have hp : (D.p - 1).bits.length ≤ D.p.bits.length := by
    rw [natBits_length_le_iff]
    have hlt := natBits_length_le_iff.mp (le_refl D.p.bits.length)
    omega
  exact le_trans hp (encData_length_ge_p_bits D)

lemma labW_le_two_encData_sq (D : FieldData) : D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]; exact le_of_lt hq2
  have hmul_len := Nat.mul_le_mul (encData_length_ge_p_bits D) (encData_length_ge_r D)
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ = 2 * (D.p.bits.length * D.r) := Nat.mul_assoc 2 _ _
    _ ≤ 2 * (D.encData.length * D.encData.length) := Nat.mul_le_mul_left 2 hmul_len
    _ = 2 * D.encData.length ^ 2 := by rw [sq]

lemma q_sub_two_bits_le_labW (D : FieldData) : (D.q - 2).bits.length ≤ D.labW := by
  rw [natBits_length_le_iff]
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
  change D.q ^ 2 ≤ 2 ^ D.labW at h1
  have hq : 2 ≤ D.q := D.one_lt_q
  have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  omega

lemma enc_fuel_sufficient (D : FieldData) (k : ℕ) :
    let F := (fuelVec (D.encData ++ encNat k)).length
    let dW := D.digitW
    let labW := D.labW
    let L := dW + 2
    let expBits := (D.q - 2).bits
    let W := encTotalW expBits.length D.r dW labW
    4 ≤ F ∧ max (encOutW D.r labW) (max (D.r * L) expBits.length) ≤ F ∧ W ≤ F ∧
      (compileOps W (encClassOps (List.range F) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p))).length ≤ F := by
  intro F dW labW L expBits W
  have hF : F = 262144 * ((D.encData ++ encNat k).length + 2) ^ 8 := fuelVec_length _
  set N := (D.encData ++ encNat k).length
  have hN_ge : D.encData.length ≤ N := by simp [N]
  have hN4 : 4 ≤ N := by
    obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
    have h4 : 4 ≤ D.encData.length := by
      rw [hsuf, List.length_append, List.length_append, encBin_length, encBin_length]; omega
    omega
  have hr_bnd : D.r ≤ N + 2 := by have := encData_length_ge_r D; omega
  have hr1_bnd : D.r + 1 ≤ N + 2 := by have := encData_length_ge_r D; omega
  have hdW_bnd : dW ≤ N + 2 := by have := digitW_le_encData D; omega
  have hL_bnd : L ≤ 2 * (N + 2) := by omega
  have hlabW_bnd : labW ≤ 2 * (N + 2) ^ 2 := by
    have h1 := labW_le_two_encData_sq D
    have h2 : D.encData.length ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hE_bnd : expBits.length ≤ 2 * (N + 2) ^ 2 := le_trans (q_sub_two_bits_le_labW D) hlabW_bnd
  have hN6 : 6 ≤ N + 2 := by omega
  have h1_pow2 : 1 ≤ (N + 2) ^ 2 := Nat.one_le_pow 2 (N + 2) (by omega)
  have h1_pow3 : 1 ≤ (N + 2) ^ 3 := Nat.one_le_pow 3 (N + 2) (by omega)
  have h1_pow6 : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow 6 (N + 2) (by omega)
  have h36 : 36 ≤ (N + 2) ^ 2 := by have := Nat.mul_le_mul hN6 hN6; simpa [sq] using this
  have hp8 : 36 * (N + 2) ^ 6 ≤ (N + 2) ^ 8 := by
    calc 36 * (N + 2) ^ 6 ≤ (N + 2) ^ 2 * (N + 2) ^ 6 := Nat.mul_le_mul_right _ h36
      _ = (N + 2) ^ 8 := by ring
  have hR_bnd : D.r * L ≤ 2 * (N + 2) ^ 2 := by
    calc D.r * L ≤ (N + 2) * (2 * (N + 2)) := Nat.mul_le_mul hr_bnd hL_bnd
      _ = 2 * (N + 2) ^ 2 := by ring
  have houtW_bnd : encOutW D.r labW ≤ 9 * (N + 2) ^ 3 := by
    have h1 : (D.r + 1) * labW ≤ (N + 2) * (2 * (N + 2) ^ 2) := Nat.mul_le_mul hr1_bnd hlabW_bnd
    have h2 : 4 * ((D.r + 1) * labW) ≤ 8 * (N + 2) ^ 3 := by
      calc 4 * ((D.r + 1) * labW) ≤ 4 * ((N + 2) * (2 * (N + 2) ^ 2)) := Nat.mul_le_mul_left 4 h1
        _ = 8 * (N + 2) ^ 3 := by ring
    dsimp [encOutW]; omega
  have hinW_bnd : encInW D.r dW ≤ 4 * (N + 2) ^ 2 := by
    have : D.r * dW ≤ (N + 2) * (N + 2) := Nat.mul_le_mul hr_bnd hdW_bnd
    dsimp [encInW]; calc 4 * D.r * dW = 4 * (D.r * dW) := by ring
                         _ ≤ 4 * ((N + 2) * (N + 2)) := Nat.mul_le_mul_left 4 this
                         _ = 4 * (N + 2) ^ 2 := by ring
  have hN2_le_N3 : (N + 2) ^ 2 ≤ (N + 2) ^ 3 := by
    calc (N + 2) ^ 2 = (N + 2) ^ 2 * 1 := by ring
         _ ≤ (N + 2) ^ 2 * (N + 2) := Nat.mul_le_mul_left _ (by omega)
         _ = (N + 2) ^ 3 := by ring
  have hN3_le_N6 : (N + 2) ^ 3 ≤ (N + 2) ^ 6 := by
    calc (N + 2) ^ 3 = (N + 2) ^ 3 * 1 := by ring
         _ ≤ (N + 2) ^ 3 * (N + 2) ^ 3 := Nat.mul_le_mul_left _ h1_pow3
         _ = (N + 2) ^ 6 := by ring
  have hN2_le_N6 : (N + 2) ^ 2 ≤ (N + 2) ^ 6 := le_trans hN2_le_N3 hN3_le_N6
  have hW_bnd : W ≤ 200 * (N + 2) ^ 6 := by
    have hpow : fqPowScrW expBits.length D.r L ≤ 100 * (N + 2) ^ 6 := by
      have hL2 : L * L ≤ 4 * (N + 2) ^ 2 := by
        calc L * L ≤ (2 * (N + 2)) * (2 * (N + 2)) := Nat.mul_le_mul hL_bnd hL_bnd
             _ = 4 * (N + 2) ^ 2 := by ring
      have hE1 : expBits.length + 1 ≤ 3 * (N + 2) ^ 2 := by omega
      have hER : 2 * (expBits.length + 1) * (D.r * L) ≤ 12 * (N + 2) ^ 4 := by
        calc 2 * (expBits.length + 1) * (D.r * L) ≤ 2 * (3 * (N + 2) ^ 2) * (2 * (N + 2) ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hE1) hR_bnd
          _ = 12 * (N + 2) ^ 4 := by ring
      have hN4_6 : (N + 2) ^ 4 ≤ (N + 2) ^ 6 := by
        calc (N + 2) ^ 4 = (N + 2) ^ 4 * 1 := by ring
             _ ≤ (N + 2) ^ 4 * (N + 2) ^ 2 := Nat.mul_le_mul_left _ h1_pow2
             _ = (N + 2) ^ 6 := by ring
      have h3r : (3 * D.r + 1) * (D.r * L) ≤ 8 * (N + 2) ^ 3 := by
        have : 3 * D.r + 1 ≤ 4 * (N + 2) := by omega
        calc (3 * D.r + 1) * (D.r * L) ≤ 4 * (N + 2) * (2 * (N + 2) ^ 2) := Nat.mul_le_mul this hR_bnd
          _ = 8 * (N + 2) ^ 3 := by ring
      have h3LL : 3 * L * L ≤ 12 * (N + 2) ^ 6 := by
        calc 3 * L * L = 3 * (L * L) := by ring
          _ ≤ 3 * (4 * (N + 2) ^ 2) := Nat.mul_le_mul_left 3 hL2
          _ ≤ 12 * (N + 2) ^ 6 := by have := Nat.mul_le_mul_left 12 hN2_le_N6; omega
      have h8L : 8 * L ≤ 16 * (N + 2) ^ 6 := by
        calc 8 * L ≤ 16 * (N + 2) := by omega
          _ ≤ 16 * (N + 2) ^ 2 := Nat.mul_le_mul_left 16 (by nlinarith)
          _ ≤ 16 * (N + 2) ^ 6 := Nat.mul_le_mul_left 16 hN2_le_N6
      have h3r6 : (3 * D.r + 1) * (D.r * L) ≤ 8 * (N + 2) ^ 6 := le_trans h3r (Nat.mul_le_mul_left 8 hN3_le_N6)
      have hER6 : 2 * (expBits.length + 1) * (D.r * L) ≤ 12 * (N + 2) ^ 6 := le_trans hER (Nat.mul_le_mul_left 12 hN4_6)
      have hR6 : 3 * (D.r * L) ≤ 6 * (N + 2) ^ 6 := by
        calc 3 * (D.r * L) ≤ 3 * (2 * (N + 2) ^ 2) := Nat.mul_le_mul_left 3 hR_bnd
          _ ≤ 6 * (N + 2) ^ 6 := by have := Nat.mul_le_mul_left 6 hN2_le_N6; omega
      have h2_6 : 2 ≤ 2 * (N + 2) ^ 6 := by have := h1_pow6; omega
      dsimp [fqPowScrW, fqMulScrW, fqMulXScrW, modMulScrW]
      calc 2 * (expBits.length + 1) * (D.r * L) + ((3 * D.r + 1) * (D.r * L) + (3 * (D.r * L) + (3 * L * L + 8 * L + 2)))
          ≤ 12 * (N + 2) ^ 6 + (8 * (N + 2) ^ 6 + (6 * (N + 2) ^ 6 + (12 * (N + 2) ^ 6 + 16 * (N + 2) ^ 6 + 2 * (N + 2) ^ 6))) := by omega
        _ = 56 * (N + 2) ^ 6 := by ring
        _ ≤ 100 * (N + 2) ^ 6 := Nat.mul_le_mul_right _ (by decide)
    have hscr : encScrStart D.r dW labW ≤ 18 * (N + 2) ^ 6 := by
      dsimp [encScrStart, encOutStart]
      have hmax9 : max (encInW D.r dW) (encOutW D.r labW) ≤ 9 * (N + 2) ^ 3 := max_le (by omega) houtW_bnd
      calc max (encInW D.r dW) (encOutW D.r labW) + encOutW D.r labW ≤ 9 * (N + 2) ^ 3 + 9 * (N + 2) ^ 3 := Nat.add_le_add hmax9 houtW_bnd
        _ = 18 * (N + 2) ^ 3 := by ring
        _ ≤ 18 * (N + 2) ^ 6 := Nat.mul_le_mul_left 18 hN3_le_N6
    dsimp [W, encTotalW]
    have h15R : 15 * (D.r * (dW + 2)) ≤ 30 * (N + 2) ^ 6 := by
      change 15 * (D.r * L) ≤ 30 * (N + 2) ^ 6
      calc 15 * (D.r * L) ≤ 15 * (2 * (N + 2) ^ 2) := Nat.mul_le_mul_left 15 hR_bnd
        _ ≤ 30 * (N + 2) ^ 6 := by have := Nat.mul_le_mul_left 30 hN2_le_N6; omega
    have hpow' : fqPowScrW expBits.length D.r (dW + 2) ≤ 100 * (N + 2) ^ 6 := hpow
    have h1_6 : 1 ≤ (N + 2) ^ 6 := h1_pow6
    omega
  have hmax : max (encOutW D.r labW) (max (D.r * L) expBits.length) ≤ F := by
    rw [hF]; apply max_le
    · calc encOutW D.r labW ≤ 9 * (N + 2) ^ 3 := houtW_bnd
        _ ≤ 9 * (N + 2) ^ 6 := Nat.mul_le_mul_left 9 hN3_le_N6
        _ ≤ 262144 * (N + 2) ^ 8 := by omega
    · apply max_le
      · calc D.r * L ≤ 2 * (N + 2) ^ 2 := hR_bnd
             _ ≤ 2 * (N + 2) ^ 6 := Nat.mul_le_mul_left 2 hN2_le_N6
             _ ≤ 262144 * (N + 2) ^ 8 := by omega
      · calc expBits.length ≤ 2 * (N + 2) ^ 2 := hE_bnd
             _ ≤ 2 * (N + 2) ^ 6 := Nat.mul_le_mul_left 2 hN2_le_N6
             _ ≤ 262144 * (N + 2) ^ 8 := by omega
  refine ⟨by rw [hF]; omega, hmax, by rw [hF]; omega, ?_⟩
  have hc := compileOps_length_le W (encClassOps (List.range F) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p))
  have hl := encClassOps_length_le (negFList D) expBits (M := D.p) (K := 2 ^ L - D.p) hmax D.hr (digitW_pos D)
  have hE1 : expBits.length + 1 ≤ 3 * (N + 2) ^ 2 := by omega
  have hr2 : D.r * D.r ≤ (N + 2) ^ 2 := by
    calc D.r * D.r ≤ (N + 2) * (N + 2) := Nat.mul_le_mul hr_bnd hr_bnd
         _ = (N + 2) ^ 2 := by ring
  have hL2 : L * L ≤ 4 * (N + 2) ^ 2 := by
    calc L * L ≤ (2 * (N + 2)) * (2 * (N + 2)) := Nat.mul_le_mul hL_bnd hL_bnd
         _ = 4 * (N + 2) ^ 2 := by ring
  have hprod : (expBits.length + 1) * D.r * D.r * L * L ≤ 12 * (N + 2) ^ 6 := by
    calc (expBits.length + 1) * D.r * D.r * L * L
        = (expBits.length + 1) * (D.r * D.r) * (L * L) := by ring
      _ ≤ (3 * (N + 2) ^ 2) * ((N + 2) ^ 2) * (4 * (N + 2) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hE1 hr2) hL2
      _ = 12 * (N + 2) ^ 6 := by ring
  have h24 : (compileOps W (encClassOps (List.range F) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p))).length ≤
      8500000 * (N + 2) ^ 6 := by
    have hmul : 29000 * (expBits.length + 1) * D.r * D.r * L * L ≤ 348000 * (N + 2) ^ 6 := by
      calc 29000 * (expBits.length + 1) * D.r * D.r * L * L
          = 29000 * ((expBits.length + 1) * D.r * D.r * L * L) := by ring
        _ ≤ 29000 * (12 * (N + 2) ^ 6) := Nat.mul_le_mul_left 29000 hprod
        _ = 348000 * (N + 2) ^ 6 := by ring
    dsimp only [L] at hmul
    calc (compileOps W (encClassOps (List.range F) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p))).length
        ≤ 24 * (encClassOps (List.range F) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)).length := hc
      _ ≤ 24 * (29000 * (expBits.length + 1) * D.r * D.r * (dW + 2) * (dW + 2) + 3 * encOutW D.r labW) :=
          Nat.mul_le_mul_left 24 hl
      _ ≤ 24 * (348000 * (N + 2) ^ 6 + 3 * (9 * (N + 2) ^ 3)) := by omega
      _ ≤ 24 * (348000 * (N + 2) ^ 6 + 27 * (N + 2) ^ 6) := by omega
      _ = 8352648 * (N + 2) ^ 6 := by ring
      _ ≤ 8500000 * (N + 2) ^ 6 := Nat.mul_le_mul_right _ (by decide)
  rw [hF]
  calc (compileOps W (encClassOps (List.range (262144 * (N + 2) ^ 8)) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p))).length
      ≤ 8500000 * (N + 2) ^ 6 := by rw [← hF]; exact h24
    _ ≤ 262144 * (36 * (N + 2) ^ 6) := by omega
    _ ≤ 262144 * (N + 2) ^ 8 := Nat.mul_le_mul_left 262144 hp8

lemma encClassBuilder_eq (D : FieldData) (k : ℕ) :
    encClassBuilder (D.encData ++ encNat k) =
      encNat (encTotalW (D.q - 2).bits.length D.r D.digitW D.labW) ++
        encLayer (compileOps (encTotalW (D.q - 2).bits.length D.r D.digitW D.labW)
          (encClassOps (List.range (fuelVec (D.encData ++ encNat k)).length)
            (negFList D) (D.q - 2).bits D.r D.digitW D.labW D.p (2 ^ (D.digitW + 2) - D.p))) := by
  have hsuf := enc_fuel_sufficient D k
  set F := (fuelVec (D.encData ++ encNat k)).length
  set dW := D.digitW
  set labW := D.labW
  set L := dW + 2
  set expBits := (D.q - 2).bits
  set W := encTotalW expBits.length D.r dW labW
  set ops := encClassOps (List.range F) (negFList D) expBits D.r dW labW D.p (2 ^ L - D.p)
  set C := compileOps W ops
  have h4 : 4 ≤ F := hsuf.1
  have hmax : max (encOutW D.r labW) (max (D.r * L) expBits.length) ≤ F := hsuf.2.1
  have hW : W ≤ F := hsuf.2.2.1
  have hC : C.length ≤ F := hsuf.2.2.2
  have hL_le_F : L ≤ F := by
    have hL_le_R : L ≤ D.r * L := Nat.le_mul_of_pos_left L D.hr
    exact le_trans hL_le_R (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmax))
  have hv : ∀ op ∈ ops, ValidOp W op := encClassOps_valid D hmax
  unfold encClassBuilder
  dsimp only [fuelIdx]
  rw [rRaw_encData, dWRaw_encData, labWRaw_encData, pRaw_encData, expBitsRaw_encData, negFRaw_encData,
    pow2Fuel_eq hL_le_F, encNatFuel_eq hW, ← compileOps_toRawInstr ops hv,
    encRawLayerFuel_eq h4 hW C hC]

lemma hEncClass_uniform :
    UniformlyImplementsOn (fun _ => True)
      (fun D => D.inCode)
      (fun D => preMidCode D)
      (fun D => permMat (encClassMap D)) := by
  let F0 : FieldData → ℕ → ℕ := fun D k => (fuelVec (D.encData ++ encNat k)).length
  let W0 : FieldData → ℕ := fun D => encTotalW (D.q - 2).bits.length D.r D.digitW D.labW
  let ops0 : FieldData → ℕ → List Op := fun D k =>
    encClassOps (List.range (F0 D k)) (negFList D) (D.q - 2).bits D.r D.digitW D.labW D.p (2 ^ (D.digitW + 2) - D.p)
  let C0 : ∀ (D : FieldData) (k : ℕ), List (Instr (W0 D)) := fun D k => compileOps (W0 D) (ops0 D k)
  refine ⟨fun D _ => W0 D, C0, encClassBuilder, 28, polyTime_of_automatic_str poly_encClassBuilder,
    fun D _ k => encClassBuilder_eq D k, fun D _ k => ?_, fun D _ k => ?_⟩
  · set B := Nat.log 2 D.q + k + 2
    have hB : 2 ≤ B := by omega
    have hrB : D.r ≤ B := by
      have hp2 : 2 ≤ D.p := D.hp.two_le
      have hpow : 2 ^ D.r ≤ D.q := Nat.pow_le_pow_left hp2 D.r
      have hq0 : D.q ≠ 0 := by have := D.one_lt_q; omega
      have hr_log : D.r ≤ Nat.log 2 D.q := by
        rw [← Nat.log2_eq_log_two]
        exact (Nat.le_log2 hq0).mpr hpow
      omega
    have hdWB : D.digitW ≤ B := by
      have hpq : D.p ≤ D.q := by change D.p ≤ D.p ^ D.r; exact Nat.le_self_pow D.hr.ne' D.p
      have hclog : D.digitW ≤ Nat.clog 2 D.q := Nat.clog_mono_right 2 hpq
      have hq_lt : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
      have hq_clog : Nat.clog 2 D.q ≤ Nat.log 2 D.q + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hq_lt)
      omega
    have hlabB : D.labW ≤ 2 * B := by
      have hq_lt : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
      have hq2 : D.q ^ 2 < 2 ^ (2 * Nat.log 2 D.q + 2) := by
        calc D.q ^ 2 = D.q * D.q := sq D.q
          _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq_lt hq_lt
          _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf
      have hclog : D.labW ≤ 2 * Nat.log 2 D.q + 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hq2)
      omega
    have hEB : (D.q - 2).bits.length ≤ 2 * B := le_trans (q_sub_two_bits_le_labW D) hlabB
    have hL_B : D.digitW + 2 ≤ 2 * B := by omega
    have hsuf := enc_fuel_sufficient D k
    have hc := compileOps_length_le (W0 D) (ops0 D k)
    have hl := encClassOps_length_le (negFList D) (D.q - 2).bits (M := D.p) (K := 2 ^ (D.digitW + 2) - D.p) hsuf.2.1 D.hr (digitW_pos D)
    have hE1 : (D.q - 2).bits.length + 1 ≤ 3 * B := by omega
    have hr2 : D.r * D.r ≤ B ^ 2 := by calc D.r * D.r ≤ B * B := Nat.mul_le_mul hrB hrB
                                            _ = B ^ 2 := by ring
    have hL2 : (D.digitW + 2) * (D.digitW + 2) ≤ 4 * B ^ 2 := by
      calc (D.digitW + 2) * (D.digitW + 2) ≤ (2 * B) * (2 * B) := Nat.mul_le_mul hL_B hL_B
           _ = 4 * B ^ 2 := by ring
    have houtW : encOutW D.r D.labW ≤ 17 * B ^ 2 := by
      have hrl : (D.r + 1) * D.labW ≤ (2 * B) * (2 * B) := Nat.mul_le_mul (by omega) hlabB
      have hrl2 : (D.r + 1) * D.labW ≤ 4 * B ^ 2 := by
        calc (D.r + 1) * D.labW ≤ (2 * B) * (2 * B) := hrl
             _ = 4 * B ^ 2 := by ring
      dsimp [encOutW]; have h1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega); omega
    have hprod : ((D.q - 2).bits.length + 1) * D.r * D.r * (D.digitW + 2) * (D.digitW + 2) ≤ 12 * B ^ 5 := by
      calc ((D.q - 2).bits.length + 1) * D.r * D.r * (D.digitW + 2) * (D.digitW + 2)
          = ((D.q - 2).bits.length + 1) * (D.r * D.r) * ((D.digitW + 2) * (D.digitW + 2)) := by ring
        _ ≤ (3 * B) * B ^ 2 * (4 * B ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul hE1 hr2) hL2
        _ = 12 * B ^ 5 := by ring
    have h24 : (C0 D k).length ≤ 8500000 * B ^ 5 := by
      have hB2_5 : B ^ 2 ≤ B ^ 5 := by
        have h1 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B (by omega)
        calc B ^ 2 = B ^ 2 * 1 := by ring
             _ ≤ B ^ 2 * B ^ 3 := Nat.mul_le_mul_left _ h1
             _ = B ^ 5 := by ring
      have hmul : 29000 * ((D.q - 2).bits.length + 1) * D.r * D.r * (D.digitW + 2) * (D.digitW + 2) ≤ 348000 * B ^ 5 := by
        calc 29000 * ((D.q - 2).bits.length + 1) * D.r * D.r * (D.digitW + 2) * (D.digitW + 2)
            = 29000 * (((D.q - 2).bits.length + 1) * D.r * D.r * (D.digitW + 2) * (D.digitW + 2)) := by ring
          _ ≤ 29000 * (12 * B ^ 5) := Nat.mul_le_mul_left 29000 hprod
          _ = 348000 * B ^ 5 := by ring
      change (C0 D k).length ≤ 24 * (ops0 D k).length at hc
      change (ops0 D k).length ≤ _ at hl
      calc (C0 D k).length ≤ 24 * (ops0 D k).length := hc
        _ ≤ 24 * (29000 * ((D.q - 2).bits.length + 1) * D.r * D.r * (D.digitW + 2) * (D.digitW + 2) + 3 * encOutW D.r D.labW) :=
            Nat.mul_le_mul_left 24 hl
        _ ≤ 24 * (348000 * B ^ 5 + 3 * (17 * B ^ 2)) := by omega
        _ ≤ 24 * (348000 * B ^ 5 + 51 * B ^ 5) := by omega
        _ = 8353224 * B ^ 5 := by ring
        _ ≤ 8500000 * B ^ 5 := Nat.mul_le_mul_right _ (by decide)
    have hpow23 : 2 ^ 23 ≤ B ^ 23 := Nat.pow_le_pow_left hB 23
    have hB23 : 8500000 ≤ 28 * B ^ 23 := by norm_num at hpow23; omega
    calc (C0 D k).length ≤ 8500000 * B ^ 5 := h24
      _ ≤ (28 * B ^ 23) * B ^ 5 := Nat.mul_le_mul_right (B ^ 5) hB23
      _ = 28 * B ^ 28 := by ring
  · have hsuf := enc_fuel_sufficient D k
    have hinW : 4 * D.r * D.digitW ≤ W0 D := by
      change encInW D.r D.digitW ≤ W0 D
      have h1 : encInW D.r D.digitW ≤ encOutStart D.r D.digitW D.labW := le_max_left _ _
      have h2 : encOutStart D.r D.digitW D.labW ≤ encScrStart D.r D.digitW D.labW := Nat.le_add_right _ _
      dsimp [W0, encTotalW]; omega
    have houtW : 1 + (D.r + 1) * D.labW + ((D.r + 1) * D.labW + (D.r + 1) * D.labW + (D.r + 1) * D.labW) ≤ W0 D := by
      have h1 : 1 + (D.r + 1) * D.labW + ((D.r + 1) * D.labW + (D.r + 1) * D.labW + (D.r + 1) * D.labW) = encOutW D.r D.labW := by
        dsimp [encOutW]; ring
      have h2 : encOutW D.r D.labW ≤ encOutStart D.r D.digitW D.labW := le_max_right _ _
      have h3 : encOutStart D.r D.digitW D.labW ≤ encScrStart D.r D.digitW D.labW := Nat.le_add_right _ _
      dsimp [W0, encTotalW]; omega
    refine ⟨hinW, houtW, ?_⟩
    refine implements_of_act_ket_perm _ _ _ _ ((1 / 2 : ℝ) ^ k) (by positivity) fun g => ?_
    have hv : ∀ op ∈ ops0 D k, ValidOp (W0 D) op := encClassOps_valid D hsuf.2.1
    have hcu := circUnitary_compileOps (ops0 D k) hv
    change act (circUnitary (C0 D k)) (ket (padTo (W0 D) (D.inCode g))) = ket (padTo (W0 D) (preMidCode D (encClassMap D g)))
    rw [hcu, act_permMat, encClassOps_eval D hsuf.2.1 g]

end PolyTimeBuilders
end GL2QFT_MackeyEnc_Aux
open Classical GL2QFT GL2QFT.Circuits QAlgorithms

theorem solution :
    UniformlyImplementsOn (fun _ => True) (fun D => D.inCode)
      (fun D => appendCode (cosetCode D)
        (appendCode (appendCode (fun a : D.Fq => D.tagCode (.inl a))
          (fun d : D.Fq => D.tagCode (.inl d))) (fun u : D.Fq => D.tagCode (.inl u))))
      (fun D => permMat (fun g : D.G =>
        let M : Matrix (Fin 2) (Fin 2) D.Fq := g
        let a := M 0 0
        let b := M 0 1
        let c := M 1 0
        let d := M 1 1
        if c = 0 then (Sum.inl (), ((a, d), b * d⁻¹))
        else
          let x := a * c⁻¹
          let v := b - x * d
          (Sum.inr x, ((c, v), d * v⁻¹)))) := GL2QFT_MackeyEnc_Aux.hEncClass_uniform

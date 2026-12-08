-- Prove2me | solution 1 for StabExtentRank.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-08T01:20:38.644153+00:00
-- url     : https://prove2.me/submissions/301a41de-bee7-44f5-8eed-779dc5d580fd

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Formalizes `StabExtentRank.lemma_2_4` (10d073a7-6fb1-547a-9882-6d08cef45954).

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

private lemma zmod2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmod2_0_ne_1 : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_1_add_1 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_val_0 : ZMod.val (0 : ZMod 2) = 0 := rfl
private lemma zmod2_val_1 : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod2_eq_0_or_1 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩; match v, hv with | 0, _ => left; rfl | 1, _ => right; rfl

private def toBits {n : ℕ} (f : Fin n → ZMod 2) : Bits n := fun i => decide (f i = 1)

private lemma bit_decide_eq (a : ZMod 2) : bit (decide (a = 1)) = a := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;> simp [bit, zmod2_0_ne_1]

private lemma decide_bit_eq (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> simp [bit, zmod2_0_ne_1]

private lemma I_pow_mod_four (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma prod_ite_neg_one {α : Type*} [Fintype α] (p : α → Bool) :
    (∏ i : α, if p i then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (Finset.univ.filter fun i => p i).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma prod_ite_eq_zero {n : ℕ} (y z : Bits n) (f : Fin n → ℂ) :
    (∏ i : Fin n, if y i = z i then f i else 0) = if y = z then ∏ i : Fin n, f i else 0 := by
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin n, y i ≠ z i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma sigma1_factor (a b : ZMod 2) (y x : Bool) :
    sigma1 a b y x =
      Complex.I ^ (a.val * b.val) *
        (if y = xor (decide (a = 1)) x then (if decide (b = 1) && x then (-1 : ℂ) else 1) else 0) := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_eq_smul_pauliMatrix {n : ℕ} (p : PBar n) :
    ∃ c : Fin 4, pauliW p = Complex.I ^ c.val • pauliMatrix (toBits p.1) (toBits p.2) := by
  let k := (∑ i : Fin n, (p.1 i).val * (p.2 i).val) % 4
  refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext y x
  simp only [pauliW, pauliMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simp_rw [sigma1_factor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, I_pow_mod_four]
  congr 1
  change (∏ i : Fin n, if y i = xor (toBits p.1 i) (x i) then (if toBits p.2 i && x i then (-1 : ℂ) else 1) else 0) = _
  rw [prod_ite_eq_zero y (fun i => xor (toBits p.1 i) (x i))]
  by_cases h : y = fun i => xor (toBits p.1 i) (x i)
  · rw [if_pos h, if_pos h]; exact prod_ite_neg_one (fun i => toBits p.2 i && x i)
  · rw [if_neg h, if_neg h]

private lemma pauliW_mem_pauliGroupSet {n : ℕ} (p : PBar n) :
    pauliW p ∈ pauliGroupSet n := by
  obtain ⟨c, hc⟩ := pauliW_eq_smul_pauliMatrix p
  exact ⟨c, toBits p.1, toBits p.2, hc⟩

private lemma pauliGroupSet_eq_pauliGroup (n : ℕ) : pauliGroupSet n = pauliGroup n := by
  ext P
  constructor
  · rintro ⟨c, a, b, rfl⟩
    let p : PBar n := (bitVec a, bitVec b)
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    have ha : toBits p.1 = a := funext fun i => decide_bit_eq (a i)
    have hb : toBits p.2 = b := funext fun i => decide_bit_eq (b i)
    rw [ha, hb] at hd
    let e : Fin 4 := ⟨(c.val + (4 - d.val)) % 4, Nat.mod_lt _ (by omega)⟩
    refine ⟨e, p, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four (e.val + d.val)]
    congr 1
    have hmod : (e.val + d.val) % 4 = c.val % 4 := by
      change ((c.val + (4 - d.val)) % 4 + d.val) % 4 = c.val % 4
      omega
    rw [hmod, ← I_pow_mod_four]
  · rintro ⟨c, p, rfl⟩
    obtain ⟨d, hd⟩ := pauliW_eq_smul_pauliMatrix p
    refine ⟨⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, toBits p.1, toBits p.2, ?_⟩
    rw [hd, smul_smul, ← pow_add, I_pow_mod_four]

private lemma sigma1_conj (a b : ZMod 2) (y x : Bool) :
    conj (sigma1 a b x y) = sigma1 a b y x := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  cases y <;> cases x <;>
    simp [sigma1, bit, zmod2_val_0, zmod2_val_1, zmod2_1_ne_0, zmod2_0_ne_1, zmod2_1_add_1]

private lemma pauliW_conjTranspose {n : ℕ} (p : PBar n) : (pauliW p)ᴴ = pauliW p := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Complex.star_def, pauliW, Matrix.of_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => sigma1_conj (p.1 i) (p.2 i) (y i) (x i)

private lemma pauliW_ne_zero {n : ℕ} (p : PBar n) : pauliW p ≠ 0 := by
  intro h
  have h0 : pauliW p (toBits p.1) (fun _ => false) = 0 := by rw [h]; rfl
  simp only [pauliW, Matrix.of_apply, toBits] at h0
  have hnz : (∏ i : Fin n, sigma1 (p.1 i) (p.2 i) (decide (p.1 i = 1)) false) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [sigma1_factor]
    simp [Complex.I_ne_zero]
  exact hnz h0

private lemma isCliffordUnitary_one (n : ℕ) : IsCliffordUnitary (1 : Op n) := by
  refine ⟨OneMemClass.one_mem _, fun P hP => ?_⟩
  simpa using hP

private lemma isCliffordUnitary_mul {n : ℕ} {U V : Op n}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) :
    IsCliffordUnitary (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 : U * V * P * star (U * V) = U * (V * P * star V) * star U := by
    simp [star_mul, Matrix.mul_assoc]
  rw [h1]
  exact hU.2 _ (hV.2 P hP)

private lemma pauliGroupSet_finite (n : ℕ) : (pauliGroupSet n).Finite := by
  have hsub : pauliGroupSet n ⊆
      Set.range (fun t : Fin 4 × Bits n × Bits n => Complex.I ^ (t.1 : ℕ) • pauliMatrix t.2.1 t.2.2) := by
    rintro P ⟨c, a, b, rfl⟩
    exact ⟨(c, a, b), rfl⟩
  exact (Set.finite_range _).subset hsub

private lemma isCliffordUnitary_star {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) :
    IsCliffordUnitary (star U) := by
  have hU_mem := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hU_mem' := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hstar_unitary : star U ∈ Matrix.unitaryGroup (Bits n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_star] using hU_mem'
  refine ⟨hstar_unitary, fun Q hQ => ?_⟩
  haveI : Finite (pauliGroupSet n) := (pauliGroupSet_finite n).to_subtype
  let f : pauliGroupSet n → pauliGroupSet n := fun P => ⟨U * P.1 * star U, hU.2 P.1 P.2⟩
  have hinj : Function.Injective f := by
    intro P₁ P₂ h
    have heq : U * P₁.1 * star U = U * P₂.1 * star U := congrArg Subtype.val h
    apply Subtype.ext
    have h1 := congrArg (fun M => star U * M * U) heq
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul] at h1
    simpa only [Matrix.mul_assoc, hU_mem', Matrix.mul_one] using h1
  obtain ⟨P, hP⟩ := Finite.surjective_of_injective hinj ⟨Q, hQ⟩
  have hQeq : U * P.1 * star U = Q := congrArg Subtype.val hP
  have hres : star U * Q * star (star U) = P.1 := by
    rw [← hQeq, star_star]
    simp only [← Matrix.mul_assoc, hU_mem', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU_mem', Matrix.mul_one]
  rw [hres]
  exact P.2

private lemma isSignedPauli_conj {n : ℕ} {U g : Op n}
    (hU : IsCliffordUnitary U) (hg : IsSignedPauli g) :
    IsSignedPauli (Uᴴ * g * U) := by
  obtain ⟨p, hp⟩ := hg
  have hg_mem : g ∈ pauliGroupSet n := by
    rw [pauliGroupSet_eq_pauliGroup]
    rcases hp with rfl | rfl
    · exact ⟨0, p, by simp⟩
    · exact ⟨2, p, by simp [Complex.I_sq]⟩
  have hg_herm : gᴴ = g := by
    rcases hp with rfl | rfl
    · exact pauliW_conjTranspose p
    · rw [Matrix.conjTranspose_neg, pauliW_conjTranspose]
  have hstar := isCliffordUnitary_star hU
  have hconj_mem : Uᴴ * g * U ∈ pauliGroup n := by
    rw [← pauliGroupSet_eq_pauliGroup]
    simpa [Matrix.star_eq_conjTranspose, star_star] using hstar.2 g hg_mem
  obtain ⟨c, q, hcq⟩ := hconj_mem
  have hconj_herm : (Uᴴ * g * U)ᴴ = Uᴴ * g * U := by
    simp [Matrix.conjTranspose_mul, hg_herm, Matrix.mul_assoc]
  have hphase : conj (Complex.I ^ c.val) = Complex.I ^ c.val := by
    have h1 : conj (Complex.I ^ c.val) • pauliW q = Complex.I ^ c.val • pauliW q := by
      calc conj (Complex.I ^ c.val) • pauliW q
          = (Complex.I ^ c.val • pauliW q)ᴴ := by rw [Matrix.conjTranspose_smul, pauliW_conjTranspose]; rfl
        _ = (Uᴴ * g * U)ᴴ := by rw [← hcq]
        _ = Uᴴ * g * U := hconj_herm
        _ = Complex.I ^ c.val • pauliW q := hcq
    have hne : ∃ y x, pauliW q y x ≠ 0 := by
      by_contra hall; push Not at hall
      exact pauliW_ne_zero q (Matrix.ext hall)
    rcases hne with ⟨y, x, hyx⟩
    have h2 : conj (Complex.I ^ c.val) * pauliW q y x = Complex.I ^ c.val * pauliW q y x := by
      simpa using congrArg (fun M : Op n => M y x) h1
    exact mul_right_cancel₀ hyx h2
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨q, Or.inl (by simpa using hcq)⟩
  | 1, _ =>
    exfalso
    simp only [pow_one, Complex.conj_I] at hphase
    have := congrArg Complex.im hphase; norm_num at this
  | 2, _ => exact ⟨q, Or.inr (by simpa [Complex.I_sq] using hcq)⟩
  | 3, _ =>
    exfalso
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
    rw [h3, map_neg, Complex.conj_I, neg_neg] at hphase
    have := congrArg Complex.im hphase; norm_num at this

/-! ### Elementary Clifford gates: `H_gate`, `S_gate`, `fanoutCNOT` -/

private lemma sum_bits_update {n : ℕ} (i₀ : Fin n) (x : Bits n) (f : Bits n → ℂ)
    (hf : ∀ z : Bits n, (¬ ∀ j, j ≠ i₀ → z j = x j) → f z = 0) :
    (∑ z : Bits n, f z) = f (Function.update x i₀ false) + f (Function.update x i₀ true) := by
  have hne : Function.update x i₀ false ≠ Function.update x i₀ true := by
    intro h; have := congrFun h i₀; simp at this
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update x i₀ false, Function.update x i₀ true} : Finset (Bits n)))]
  · rw [Finset.sum_pair hne]
  · intro z _ hz
    apply hf
    intro hall
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hz0 : z i₀
    · left; ext j; by_cases hj : j = i₀
      · subst hj; simp [hz0]
      · simp [hj, hall j hj]
    · right; ext j; by_cases hj : j = i₀
      · subst hj; simp [hz0]
      · simp [hj, hall j hj]

private noncomputable def hGate {n : ℕ} (i₀ : Fin n) : Op n :=
  Matrix.of fun y x =>
    if ∀ j, j ≠ i₀ → y j = x j then
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if y i₀ && x i₀ then -1 else 1)
    else 0

private lemma hGate_conjTranspose {n : ℕ} (i₀ : Fin n) : (hGate i₀)ᴴ = hGate i₀ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, hGate, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i₀ → x j = y j
  · have h' : ∀ j, j ≠ i₀ → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h, if_pos h']
    cases y i₀ <;> cases x i₀ <;> simp
  · have h' : ¬ ∀ j, j ≠ i₀ → y j = x j := fun hh => h fun j hj => (hh j hj).symm
    rw [if_neg h, if_neg h', star_zero]

private lemma hGate_unitary {n : ℕ} (i₀ : Fin n) : hGate i₀ ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose, hGate_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply]
  by_cases hother : ∀ j, j ≠ i₀ → y j = x j
  · rw [sum_bits_update i₀ x _ (fun z hz => by
      simp only [hGate, Matrix.of_apply]
      rw [if_neg hz, mul_zero])]
    have hf1 : ∀ j, j ≠ i₀ → y j = Function.update x i₀ false j := fun j hj => by simp [hj, hother j hj]
    have hf2 : ∀ j, j ≠ i₀ → Function.update x i₀ false j = x j := fun j hj => by simp [hj]
    have ht1 : ∀ j, j ≠ i₀ → y j = Function.update x i₀ true j := fun j hj => by simp [hj, hother j hj]
    have ht2 : ∀ j, j ≠ i₀ → Function.update x i₀ true j = x j := fun j hj => by simp [hj]
    simp only [hGate, Matrix.of_apply, Function.update_self]
    rw [if_pos hf1, if_pos hf2, if_pos ht1, if_pos ht2]
    have hsq : (Complex.ofReal ((Real.sqrt 2)⁻¹)) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    by_cases hbit : y i₀ = x i₀
    · have heq : y = x := funext fun j => by by_cases hj : j = i₀; { subst hj; exact hbit }; exact hother j hj
      rw [if_pos heq, hbit]
      cases x i₀ <;>
        (simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_div];
         ring_nf; rw [hsq]; norm_num)
    · have hne : y ≠ x := fun h => hbit (congrFun h i₀)
      rw [if_neg hne]
      cases hy : y i₀ <;> cases hx : x i₀ <;> simp_all
  · have hne : y ≠ x := fun h => hother (fun j _ => congrFun h j)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro z _
    simp only [hGate, Matrix.of_apply]
    by_cases hz : ∀ j, j ≠ i₀ → y j = z j
    · have hz' : ¬ ∀ j, j ≠ i₀ → z j = x j := fun hzx => hother (fun j hj => (hz j hj).trans (hzx j hj))
      rw [if_neg hz', mul_zero]
    · rw [if_neg hz, zero_mul]

private lemma hGate_conj_pauliMatrix {n : ℕ} (i₀ : Fin n) (a b : Bits n) :
    hGate i₀ * pauliMatrix a b * (hGate i₀)ᴴ =
      (if a i₀ && b i₀ then (-1 : ℂ) else 1) •
        pauliMatrix (Function.update a i₀ (b i₀)) (Function.update b i₀ (a i₀)) := by
  rw [hGate_conjTranspose]
  let a' : Bits n := Function.update a i₀ (b i₀)
  let b' : Bits n := Function.update b i₀ (a i₀)
  show hGate i₀ * pauliMatrix a b * hGate i₀ = (if a i₀ && b i₀ then (-1 : ℂ) else 1) • pauliMatrix a' b'
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hother : ∀ j, j ≠ i₀ → y j = xor (a j) (x j)
  · have hsum1 :
        ∑ z : Bits n, (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w z) * hGate i₀ z x =
        (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ false)) *
          hGate i₀ (Function.update x i₀ false) x +
        (∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ true)) *
          hGate i₀ (Function.update x i₀ true) x := by
      exact sum_bits_update i₀ x _ (fun z hz => by
        simp only [hGate, Matrix.of_apply]
        rw [if_neg hz, mul_zero])
    rw [hsum1]
    have hinner : ∀ bx : Bool,
        ∑ w : Bits n, hGate i₀ y w * pauliMatrix a b w (Function.update x i₀ bx) =
          hGate i₀ y (Function.update y i₀ false) * pauliMatrix a b (Function.update y i₀ false) (Function.update x i₀ bx) +
          hGate i₀ y (Function.update y i₀ true) * pauliMatrix a b (Function.update y i₀ true) (Function.update x i₀ bx) := by
      intro bx
      exact sum_bits_update i₀ y _ (fun w hw => by
        simp only [hGate, Matrix.of_apply]
        rw [if_neg (fun h => hw fun j hj => (h j hj).symm), zero_mul])
    rw [hinner false, hinner true]
    have hP_eval : ∀ by_ bx : Bool,
        pauliMatrix a b (Function.update y i₀ by_) (Function.update x i₀ bx) =
          (if by_ = xor (a i₀) bx then (if b i₀ && bx then (-1 : ℂ) else 1) else 0) *
          (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) := by
      intro by_ bx
      simp only [pauliMatrix, Matrix.of_apply]
      have hcond : (Function.update y i₀ by_ = fun i => xor (a i) (Function.update x i₀ bx i)) ↔
          by_ = xor (a i₀) bx := by
        constructor
        · intro h; simpa using congrFun h i₀
        · intro h; ext j; by_cases hj : j = i₀
          · subst hj; simpa using h
          · simp [hj, hother j hj]
      rw [← prod_ite_neg_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      by_cases hc : by_ = xor (a i₀) bx
      · rw [if_pos (hcond.mpr hc), if_pos hc, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul]
    rw [hP_eval false false, hP_eval true false, hP_eval false true, hP_eval true true]
    have hR : pauliMatrix a' b' y x =
        (if y i₀ = xor (b i₀) (x i₀) then (if a i₀ && x i₀ then (-1 : ℂ) else 1) else 0) *
        (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) := by
      simp only [pauliMatrix, Matrix.of_apply, a', b']
      have hcond : (y = fun i => xor (Function.update a i₀ (b i₀) i) (x i)) ↔ y i₀ = xor (b i₀) (x i₀) := by
        constructor
        · intro h; simpa using congrFun h i₀
        · intro h; ext j; by_cases hj : j = i₀
          · subst hj; simpa using h
          · simp [hj, hother j hj]
      rw [← prod_ite_neg_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      by_cases hc : y i₀ = xor (b i₀) (x i₀)
      · rw [if_pos (hcond.mpr hc), if_pos hc, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul]
    rw [hR]
    have hyf : ∀ j, j ≠ i₀ → y j = Function.update y i₀ false j := fun j hj => by simp [hj]
    have hyt : ∀ j, j ≠ i₀ → y j = Function.update y i₀ true j := fun j hj => by simp [hj]
    have hxf : ∀ j, j ≠ i₀ → Function.update x i₀ false j = x j := fun j hj => by simp [hj]
    have hxt : ∀ j, j ≠ i₀ → Function.update x i₀ true j = x j := fun j hj => by simp [hj]
    simp only [hGate, Matrix.of_apply, Function.update_self, one_div]
    rw [if_pos hyf, if_pos hyt, if_pos hxf, if_pos hxt]
    have hsq : (Complex.ofReal ((Real.sqrt 2)⁻¹)) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    cases ha : a i₀ <;> cases hb : b i₀ <;> cases hy : y i₀ <;> cases hx : x i₀ <;>
      (simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
        mul_neg, neg_mul];
       ring_nf;
       try rw [hsq];
       try ring)
  · have hR0 : pauliMatrix a' b' y x = 0 := by
      simp only [pauliMatrix, Matrix.of_apply, a', b']
      rw [if_neg]
      intro h; apply hother; intro j hj
      simpa [hj] using congrFun h j
    rw [hR0, mul_zero]
    apply Finset.sum_eq_zero; intro z _
    by_cases hzx : ∀ j, j ≠ i₀ → z j = x j
    · rw [Finset.sum_eq_zero, zero_mul]; intro w _
      by_cases hyw : ∀ j, j ≠ i₀ → y j = w j
      · have hpw : pauliMatrix a b w z = 0 := by
          simp only [pauliMatrix, Matrix.of_apply]; rw [if_neg]
          intro h; apply hother; intro j hj
          rw [hyw j hj, congrFun h j, hzx j hj]
        rw [hpw, mul_zero]
      · simp only [hGate, Matrix.of_apply, if_neg hyw, zero_mul]
    · simp only [hGate, Matrix.of_apply, if_neg hzx, mul_zero]

private noncomputable def sGate {n : ℕ} (i₀ : Fin n) (d : Fin 4) : Op n :=
  Matrix.of fun y x => if y = x then (if x i₀ then Complex.I ^ d.val else 1) else 0

private lemma sGate_conjTranspose {n : ℕ} (i₀ : Fin n) (d : Fin 4) :
    (sGate i₀ d)ᴴ = Matrix.of fun y x => if y = x then (if x i₀ then conj (Complex.I ^ d.val) else 1) else 0 := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Complex.star_def, sGate, Matrix.of_apply]
  by_cases h : x = y
  · subst h; cases x i₀ <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

private lemma I_pow_mul_conj (k : ℕ) : Complex.I ^ k * conj (Complex.I ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, Complex.conj_I]
    calc Complex.I ^ k * Complex.I * (conj (Complex.I ^ k) * -Complex.I)
        = (Complex.I ^ k * conj (Complex.I ^ k)) * -(Complex.I * Complex.I) := by ring
      _ = 1 * -(-1) := by rw [ih, Complex.I_mul_I]
      _ = 1 := by norm_num

private lemma sGate_unitary {n : ℕ} (i₀ : Fin n) (d : Fin 4) : sGate i₀ d ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, sGate_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, sGate, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x
    · subst h; cases hy0 : y i₀
      · simp
      · simp only [↓reduceIte]; exact I_pow_mul_conj d.val
    · rw [if_neg h, if_neg h, zero_mul]
  · intro z _ hzx; rw [if_neg hzx, mul_zero]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

private lemma sGate_conj_pauliMatrix {n : ℕ} (i₀ : Fin n) (d : Fin 4) (a b : Bits n) :
    sGate i₀ d * pauliMatrix a b * (sGate i₀ d)ᴴ =
      (if a i₀ = true then Complex.I ^ d.val else 1) •
        pauliMatrix a (if a i₀ = true ∧ d.val % 2 = 1 then Function.update b i₀ (!b i₀) else b) := by
  rw [sGate_conjTranspose]
  by_cases ha : a i₀ = true
  · simp only [ha, true_and, ↓reduceIte]
    let b' : Bits n := if d.val % 2 = 1 then Function.update b i₀ (!b i₀) else b
    show sGate i₀ d * pauliMatrix a b * (Matrix.of fun y x => if y = x then (if x i₀ then conj (Complex.I ^ d.val) else 1) else 0) = Complex.I ^ d.val • pauliMatrix a b'
    ext y x
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sGate, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, pauliMatrix, Matrix.of_apply]
        by_cases hyx : y = fun i => xor (a i) (x i)
        · rw [if_pos hyx, if_pos hyx]
          have hyi : y i₀ = !x i₀ := by have := congrFun hyx i₀; simpa [ha] using this
          rw [hyi, ← prod_ite_neg_one, ← prod_ite_neg_one]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hrest : (∏ j ∈ Finset.univ.erase i₀, if b j && x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if b' j && x j then (-1 : ℂ) else 1) := by
            apply Finset.prod_congr rfl; intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            have hbj : b' j = b j := by dsimp only [b']; split_ifs; { exact Function.update_of_ne hne _ _ }; rfl
            rw [hbj]
          have hb'i : b' i₀ = if d.val % 2 = 1 then !b i₀ else b i₀ := by
            dsimp only [b']; split_ifs; { exact Function.update_self _ _ _ }; rfl
          rw [hrest, hb'i]
          rcases d with ⟨dv, hdv⟩
          have hc1 : conj (Complex.I ^ 1) = -Complex.I := by simp
          have hc2 : conj (Complex.I ^ 2) = -1 := by simp [Complex.I_sq]
          have h3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
          have hc3 : conj (Complex.I ^ 3) = Complex.I := by rw [h3, map_neg, Complex.conj_I, neg_neg]
          match dv, hdv with
          | 0, _ => cases hx0 : x i₀ <;> simp
          | 1, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [hc1] <;> ring
          | 2, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [Complex.I_sq] <;> ring
          | 3, _ => cases hx0 : x i₀ <;> cases hb0 : b i₀ <;> simp [h3, hc3] <;> ring
        · rw [if_neg hyx, if_neg hyx]; ring
      · intro w _ hwy; rw [if_neg (Ne.symm hwy), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro z _ hzx; rw [if_neg hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  · have haf : a i₀ = false := by cases h : a i₀ <;> simp_all
    simp only [haf, Bool.false_eq_true, false_and, ↓reduceIte, one_smul]
    ext y x
    simp only [Matrix.mul_apply, sGate, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, pauliMatrix, Matrix.of_apply]
        by_cases hyx : y = fun i => xor (a i) (x i)
        · rw [if_pos hyx]
          have hyi : y i₀ = x i₀ := by have := congrFun hyx i₀; simpa [haf] using this
          rw [hyi]
          cases hx0 : x i₀
          · simp
          · simp only [↓reduceIte]
            calc Complex.I ^ d.val * (-1) ^ (Finset.univ.filter fun i => b i && x i).card * conj (Complex.I ^ d.val)
                = (Complex.I ^ d.val * conj (Complex.I ^ d.val)) * (-1) ^ (Finset.univ.filter fun i => b i && x i).card := by ring
              _ = (-1) ^ (Finset.univ.filter fun i => b i && x i).card := by rw [I_pow_mul_conj, one_mul]
        · rw [if_neg hyx, mul_zero, zero_mul]
      · intro w _ hwy; rw [if_neg (Ne.symm hwy), zero_mul]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro z _ hzx; rw [if_neg hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim

private def fanoutMap {n : ℕ} (i₀ : Fin n) (mask : Bits n) (x : Bits n) : Bits n :=
  fun j => if j = i₀ then x j else xor (x j) (x i₀ && mask j)

private lemma fanoutMap_invol {n : ℕ} (i₀ : Fin n) (mask x : Bits n) :
    fanoutMap i₀ mask (fanoutMap i₀ mask x) = x := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp [fanoutMap]
  · simp only [fanoutMap, hj, ↓reduceIte]
    cases x i₀ <;> cases mask j <;> cases x j <;> rfl

private lemma fanoutMap_xor {n : ℕ} (i₀ : Fin n) (mask u v : Bits n) :
    fanoutMap i₀ mask (fun j => xor (u j) (v j)) =
      fun j => xor (fanoutMap i₀ mask u j) (fanoutMap i₀ mask v j) := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp [fanoutMap]
  · simp only [fanoutMap, hj, ↓reduceIte]
    cases u i₀ <;> cases v i₀ <;> cases mask j <;> cases u j <;> cases v j <;> rfl

private noncomputable def fanoutCNOT {n : ℕ} (i₀ : Fin n) (mask : Bits n) : Op n :=
  Matrix.of fun y x => if y = fanoutMap i₀ mask x then 1 else 0

private lemma fanoutCNOT_conjTranspose {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    (fanoutCNOT i₀ mask)ᴴ = fanoutCNOT i₀ mask := by
  ext y x
  simp only [Matrix.conjTranspose_apply, fanoutCNOT, Matrix.of_apply]
  have hiff : x = fanoutMap i₀ mask y ↔ y = fanoutMap i₀ mask x := by
    constructor <;> (intro h; rw [h, fanoutMap_invol])
  by_cases h : x = fanoutMap i₀ mask y
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private lemma fanoutCNOT_unitary {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    fanoutCNOT i₀ mask ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, fanoutCNOT_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, fanoutCNOT, Matrix.of_apply]
  rw [Finset.sum_eq_single (fanoutMap i₀ mask x)]
  · rw [if_pos rfl, mul_one, fanoutMap_invol]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma fanoutCNOT_conj_pauliMatrix {n : ℕ} (i₀ : Fin n) (mask u v : Bits n) :
    fanoutCNOT i₀ mask * pauliMatrix u v * (fanoutCNOT i₀ mask)ᴴ =
      pauliMatrix (fanoutMap i₀ mask u)
        (Function.update v i₀ (xor (v i₀) (decide ((Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card % 2 = 1)))) := by
  rw [fanoutCNOT_conjTranspose]
  let par : Bool := decide ((Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card % 2 = 1)
  let v' : Bits n := Function.update v i₀ (xor (v i₀) par)
  show fanoutCNOT i₀ mask * pauliMatrix u v * fanoutCNOT i₀ mask = pauliMatrix (fanoutMap i₀ mask u) v'
  ext y x
  simp only [Matrix.mul_apply, fanoutCNOT, Matrix.of_apply]
  rw [Finset.sum_eq_single (fanoutMap i₀ mask x)]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (fanoutMap i₀ mask y)]
    · rw [if_pos (fanoutMap_invol i₀ mask y).symm, one_mul]
      simp only [pauliMatrix, Matrix.of_apply]
      have hcond : (fanoutMap i₀ mask y = fun i => xor (u i) (fanoutMap i₀ mask x i)) ↔
          y = fun i => xor (fanoutMap i₀ mask u i) (x i) := by
        constructor
        · intro h
          have h1 := congrArg (fanoutMap i₀ mask) h
          rw [fanoutMap_invol, fanoutMap_xor, fanoutMap_invol] at h1
          exact h1
        · intro h
          rw [h, fanoutMap_xor, fanoutMap_invol]
      by_cases hc : y = fun i => xor (fanoutMap i₀ mask u i) (x i)
      · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one]
        cases hx0 : x i₀
        · apply Finset.prod_congr rfl; intro j _
          by_cases hj : j = i₀
          · subst hj; simp [fanoutMap, hx0, v']
          · simp [fanoutMap, hj, hx0, v']
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hsplit : (∏ j ∈ Finset.univ.erase i₀, if v j && fanoutMap i₀ mask x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if v j && x j then (-1 : ℂ) else 1) *
              (∏ j ∈ Finset.univ.erase i₀, if v j && mask j then (-1 : ℂ) else 1) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            simp only [fanoutMap, hne, ↓reduceIte, hx0, Bool.true_and]
            cases v j <;> cases x j <;> cases mask j <;> norm_num
          rw [hsplit]
          have hpar_eq : (∏ j ∈ Finset.univ.erase i₀, if v j && mask j then (-1 : ℂ) else 1) =
              if par then (-1 : ℂ) else 1 := by
            have hfilt : (Finset.univ.erase i₀).filter (fun j => v j && mask j) =
                Finset.univ.filter (fun j : Fin n => j ≠ i₀ ∧ v j && mask j) := by
              ext j; simp [and_comm]
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt]
            set m := (Finset.univ.filter fun j : Fin n => j ≠ i₀ ∧ v j && mask j).card
            change (-1 : ℂ) ^ m = if decide (m % 2 = 1) = true then -1 else 1
            rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
            · rw [if_neg (by simp [h0]), ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
            · rw [if_pos (by simp [h1]), ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
          have hrest : (∏ j ∈ Finset.univ.erase i₀, if v' j && x j then (-1 : ℂ) else 1) =
              (∏ j ∈ Finset.univ.erase i₀, if v j && x j then (-1 : ℂ) else 1) := by
            apply Finset.prod_congr rfl; intro j hj
            simp [v', (Finset.mem_erase.mp hj).1]
          rw [hpar_eq, hrest]
          simp only [fanoutMap, ↓reduceIte, hx0, v', Function.update_self, Bool.and_true]
          cases v i₀ <;> cases par <;> simp <;> ring
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    · intro w _ hw
      rw [if_neg (fun h => hw (by rw [h, fanoutMap_invol])), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim


/-! ### Exact Clifford-conjugation algebra & proof of Lemma 2.4 -/

private lemma hGate_isClifford {n : ℕ} (i₀ : Fin n) : IsCliffordUnitary (hGate i₀) := by
  refine ⟨hGate_unitary i₀, ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, hGate_conj_pauliMatrix, smul_smul]
  refine ⟨⟨(c.val + (if a i₀ && b i₀ then 2 else 0)) % 4, Nat.mod_lt _ (by omega)⟩,
    Function.update a i₀ (b i₀), Function.update b i₀ (a i₀), ?_⟩
  congr 1
  rw [← I_pow_mod_four, pow_add]
  cases a i₀ <;> cases b i₀ <;> simp [Complex.I_sq]

private lemma sGate_isClifford {n : ℕ} (i₀ : Fin n) (d : Fin 4) : IsCliffordUnitary (sGate i₀ d) := by
  refine ⟨sGate_unitary i₀ d, ?_⟩
  rintro P ⟨c, a, b, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, sGate_conj_pauliMatrix, smul_smul]
  by_cases ha : a i₀ = true
  · simp only [ha, true_and, ↓reduceIte]
    refine ⟨⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩, a,
      (if d.val % 2 = 1 then Function.update b i₀ (!b i₀) else b), ?_⟩
    congr 1; rw [← I_pow_mod_four, pow_add]
  · have haf : a i₀ = false := by cases h : a i₀ <;> simp_all
    simp only [haf, Bool.false_eq_true, false_and, ↓reduceIte, mul_one]
    exact ⟨c, a, b, rfl⟩

private lemma fanoutCNOT_isClifford {n : ℕ} (i₀ : Fin n) (mask : Bits n) :
    IsCliffordUnitary (fanoutCNOT i₀ mask) := by
  refine ⟨fanoutCNOT_unitary i₀ mask, ?_⟩
  rintro P ⟨c, u, v, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, fanoutCNOT_conj_pauliMatrix]
  exact ⟨c, _, _, rfl⟩

private lemma conjClass_one {n : ℕ} (p : PBar n) : ConjClass (1 : Op n) p p :=
  ⟨0, by simp⟩

private lemma conjClass_mul {n : ℕ} {U V : Op n} {p q r : PBar n}
    (h1 : ConjClass U p q) (h2 : ConjClass V q r) : ConjClass (V * U) p r := by
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  refine ⟨⟨(c₁.val + c₂.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
  calc (V * U) * pauliW p * (V * U)ᴴ
      = V * (U * pauliW p * Uᴴ) * Vᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = V * (Complex.I ^ c₁.val • pauliW q) * Vᴴ := by rw [hc₁]
    _ = Complex.I ^ c₁.val • (V * pauliW q * Vᴴ) := by simp [Matrix.mul_smul, Matrix.smul_mul]
    _ = Complex.I ^ c₁.val • (Complex.I ^ c₂.val • pauliW r) := by rw [hc₂]
    _ = Complex.I ^ ((c₁.val + c₂.val) % 4) • pauliW r := by
          rw [smul_smul, ← pow_add, I_pow_mod_four]

private lemma conjClass_star {n : ℕ} {U : Op n} {p q : PBar n}
    (hU : IsCliffordUnitary U) (h : ConjClass U p q) : ConjClass (star U) q p := by
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨(4 - c.val) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have h1 : star U * (U * pauliW p * Uᴴ) * U = Complex.I ^ c.val • (star U * pauliW q * U) := by
    rw [hc, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : star U * (U * pauliW p * Uᴴ) * U = pauliW p := by
    rw [← Matrix.star_eq_conjTranspose]
    simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
  rw [h2] at h1
  have h3 := congrArg (fun M : Op n => Complex.I ^ ((4 - c.val) % 4) • M) h1.symm
  rw [smul_smul, ← pow_add, I_pow_mod_four] at h3
  have hmod : ((4 - c.val) % 4 + c.val) % 4 = 0 := by omega
  rw [hmod, pow_zero, one_smul] at h3
  simpa [Matrix.star_eq_conjTranspose] using h3

private lemma pauliW_eq_smul_iff {n : ℕ} (c₁ c₂ : Fin 4) (p q : PBar n)
    (h : Complex.I ^ c₁.val • pauliW p = Complex.I ^ c₂.val • pauliW q) : p = q := by
  -- Compare column `0` to get `p.1 = q.1`
  have ha : toBits p.1 = toBits q.1 := by
    by_contra hne
    have hval := congrArg (fun M : Op n => M (toBits p.1) (fun _ => false)) h
    simp only [Matrix.smul_apply, smul_eq_mul, pauliW, Matrix.of_apply] at hval
    have hL : Complex.I ^ c₁.val * ∏ i : Fin n, sigma1 (p.1 i) (p.2 i) (toBits p.1 i) false ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
      rw [Finset.prod_ne_zero_iff]; intro i _
      rw [sigma1_factor]; simp [toBits, Complex.I_ne_zero]
    have hR : ∏ i : Fin n, sigma1 (q.1 i) (q.2 i) (toBits p.1 i) false = 0 := by
      have hex : ∃ i : Fin n, toBits p.1 i ≠ toBits q.1 i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨i, hi⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [sigma1_factor]; simp only [Bool.xor_false]
      change Complex.I ^ ((q.1 i).val * (q.2 i).val) * (if toBits p.1 i = toBits q.1 i then _ else 0) = 0
      rw [if_neg hi, mul_zero]
    rw [hR, mul_zero] at hval
    exact hL hval
  have hp1 : p.1 = q.1 := by
    ext i; have := congrFun ha i
    rw [← bit_decide_eq (p.1 i), ← bit_decide_eq (q.1 i)]; exact congrArg bit this
  -- Now compare ratio on `x = 0` vs `x = e_j` to get `p.2 = q.2`!
  have hp2 : p.2 = q.2 := by
    ext j
    let e_j : Bits n := Function.update (fun _ => false) j true
    let y0 : Bits n := toBits p.1
    let yj : Bits n := fun i => xor (y0 i) (e_j i)
    have h0 := congrArg (fun M : Op n => M y0 (fun _ => false)) h
    have hj := congrArg (fun M : Op n => M yj e_j) h
    have heval : ∀ (r : PBar n) (x : Bits n), r.1 = p.1 →
        pauliW r (fun i => xor (y0 i) (x i)) x =
          (∏ i : Fin n, Complex.I ^ ((r.1 i).val * (r.2 i).val)) *
          (∏ i : Fin n, if decide (r.2 i = 1) && x i then (-1 : ℂ) else 1) := by
      intro r x hr1
      simp only [pauliW, Matrix.of_apply]
      simp_rw [sigma1_factor]
      rw [Finset.prod_mul_distrib]
      congr 1; apply Finset.prod_congr rfl; intro i _
      simp [y0, toBits, hr1]
    have h0p := heval p (fun _ => false) rfl
    have h0q := heval q (fun _ => false) hp1.symm
    have hjp := heval p e_j rfl
    have hjq := heval q e_j hp1.symm
    have hy0_eq : (fun i => xor (y0 i) false) = y0 := funext fun i => Bool.xor_false _
    rw [hy0_eq] at h0p h0q
    simp only [Matrix.smul_apply, smul_eq_mul] at h0 hj
    rw [h0p, h0q] at h0
    rw [hjp, hjq] at hj
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one] at h0
    have hprod_ej : ∀ (b : Fin n → ZMod 2),
        (∏ i : Fin n, if decide (b i = 1) && e_j i then (-1 : ℂ) else 1) =
          if b j = 1 then (-1 : ℂ) else 1 := by
      intro b
      rw [Finset.prod_eq_single j]
      · simp [e_j]
      · intro i _ hij; simp [e_j, hij]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    rw [hprod_ej p.2, hprod_ej q.2] at hj
    rw [← mul_assoc, ← mul_assoc, h0] at hj
    have hnz : Complex.I ^ c₂.val * ∏ i : Fin n, Complex.I ^ ((q.1 i).val * (q.2 i).val) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ Complex.I_ne_zero)
    have hsign := mul_left_cancel₀ hnz hj
    rcases zmod2_eq_0_or_1 (p.2 j) with hpj | hpj <;>
    rcases zmod2_eq_0_or_1 (q.2 j) with hqj | hqj <;>
      simp [hpj, hqj, zmod2_0_ne_1] at hsign ⊢
    · norm_num at hsign
    · norm_num at hsign
  exact Prod.ext hp1 hp2

private lemma conjClass_unique {n : ℕ} {U : Op n} {p q₁ q₂ : PBar n}
    (h1 : ConjClass U p q₁) (h2 : ConjClass U p q₂) : q₁ = q₂ := by
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  exact pauliW_eq_smul_iff c₁ c₂ q₁ q₂ (hc₁.symm.trans hc₂)

private lemma pauliMatrix_mul_exists {n : ℕ} (a₁ b₁ a₂ b₂ : Bits n) :
    ∃ s : Fin 4, pauliMatrix a₁ b₁ * pauliMatrix a₂ b₂ =
      Complex.I ^ s.val • pauliMatrix (fun i => xor (a₁ i) (a₂ i)) (fun i => xor (b₁ i) (b₂ i)) := by
  let m := (Finset.univ.filter fun i : Fin n => b₁ i && a₂ i).card
  let s : Fin 4 := if m % 2 = 1 then 2 else 0
  refine ⟨s, ?_⟩
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => xor (a₂ i) (x i))]
  · simp only [↓reduceIte]
    have hcond : (y = fun i => xor (a₁ i) (xor (a₂ i) (x i))) ↔ (y = fun i => xor (xor (a₁ i) (a₂ i)) (x i)) := by
      constructor <;> (intro h; rw [h]; ext i; exact (Bool.xor_assoc _ _ _).symm ▸ rfl)
    by_cases hc : y = fun i => xor (xor (a₁ i) (a₂ i)) (x i)
    · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one, ← prod_ite_neg_one]
      rw [← Finset.prod_mul_distrib]
      have hs : Complex.I ^ s.val = (-1 : ℂ) ^ m := by
        dsimp only [s]
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · rw [if_neg (by omega), Fin.val_zero, pow_zero, ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
        · rw [if_pos h1, show (2 : Fin 4).val = 2 by rfl, Complex.I_sq, ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
      rw [hs, ← prod_ite_neg_one, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      cases b₁ i <;> cases b₂ i <;> cases a₂ i <;> cases x i <;> norm_num
    · rw [if_neg (mt hcond.mp hc), if_neg hc, zero_mul, mul_zero]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliW_mul_exists {n : ℕ} (p q : PBar n) :
    ∃ c : Fin 4, pauliW p * pauliW q = Complex.I ^ c.val • pauliW (p + q) := by
  obtain ⟨c₁, hc₁⟩ := pauliW_eq_smul_pauliMatrix p
  obtain ⟨c₂, hc₂⟩ := pauliW_eq_smul_pauliMatrix q
  obtain ⟨s, hs⟩ := pauliMatrix_mul_exists (toBits p.1) (toBits p.2) (toBits q.1) (toBits q.2)
  obtain ⟨c₃, hc₃⟩ := pauliW_eq_smul_pauliMatrix (p + q)
  have h1 : toBits (p + q).1 = fun i => xor (toBits p.1 i) (toBits q.1 i) := by
    ext i; dsimp [toBits]
    rcases zmod2_eq_0_or_1 (p.1 i) with h | h <;> rcases zmod2_eq_0_or_1 (q.1 i) with h' | h' <;>
      simp [h, h', zmod2_1_add_1, zmod2_0_ne_1]
  have h2 : toBits (p + q).2 = fun i => xor (toBits p.2 i) (toBits q.2 i) := by
    ext i; dsimp [toBits]
    rcases zmod2_eq_0_or_1 (p.2 i) with h | h <;> rcases zmod2_eq_0_or_1 (q.2 i) with h' | h' <;>
      simp [h, h', zmod2_1_add_1, zmod2_0_ne_1]
  rw [h1, h2] at hc₃
  let e : Fin 4 := ⟨(c₁.val + c₂.val + s.val + (4 - c₃.val)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, ?_⟩
  rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, hs, hc₃]
  simp only [smul_smul, ← pow_add]
  congr 1
  rw [I_pow_mod_four, I_pow_mod_four (e.val + c₃.val)]
  congr 1; dsimp only [e]; omega

private lemma conjClass_exists {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) (p : PBar n) :
    ∃ q : PBar n, ConjClass U p q := by
  have hmem : U * pauliW p * Uᴴ ∈ pauliGroup n := by
    rw [← pauliGroupSet_eq_pauliGroup, ← Matrix.star_eq_conjTranspose]
    exact hU.2 _ (pauliW_mem_pauliGroupSet p)
  obtain ⟨c, q, hcq⟩ := hmem
  exact ⟨q, c, hcq⟩

private lemma conjClass_zero {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) : ConjClass U 0 0 := by
  have hW0 : pauliW (0 : PBar n) = 1 := by
    ext y x; simp only [pauliW, Matrix.of_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    simp_rw [sigma1_factor]
    simp only [zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [prod_ite_eq_zero y x]; simp
  refine ⟨0, ?_⟩
  rw [Fin.val_zero, pow_zero, one_smul, hW0, Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU.1

private lemma conjClass_add {n : ℕ} {U : Op n} {p₁ p₂ q₁ q₂ : PBar n}
    (hU : IsCliffordUnitary U) (h1 : ConjClass U p₁ q₁) (h2 : ConjClass U p₂ q₂) :
    ConjClass U (p₁ + p₂) (q₁ + q₂) := by
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  obtain ⟨d₁, hd₁⟩ := pauliW_mul_exists p₁ p₂
  obtain ⟨d₂, hd₂⟩ := pauliW_mul_exists q₁ q₂
  have hprod : U * (pauliW p₁ * pauliW p₂) * Uᴴ = (U * pauliW p₁ * Uᴴ) * (U * pauliW p₂ * Uᴴ) := by
    calc U * (pauliW p₁ * pauliW p₂) * Uᴴ
        = U * pauliW p₁ * (1 * (pauliW p₂ * Uᴴ)) := by simp [Matrix.mul_assoc]
      _ = U * pauliW p₁ * ((Uᴴ * U) * (pauliW p₂ * Uᴴ)) := by rw [hU1]
      _ = (U * pauliW p₁ * Uᴴ) * (U * pauliW p₂ * Uᴴ) := by simp [Matrix.mul_assoc]
  rw [hd₁, Matrix.mul_smul, Matrix.smul_mul, hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, hd₂, smul_smul, smul_smul] at hprod
  let e : Fin 4 := ⟨(c₁.val + c₂.val + d₂.val + (4 - d₁.val)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, ?_⟩
  have h3 := congrArg (fun M : Op n => Complex.I ^ ((4 - d₁.val) % 4) • M) hprod
  simp only [smul_smul, ← pow_add] at h3
  rw [I_pow_mod_four ((4 - d₁.val) % 4 + d₁.val)] at h3
  have h0 : ((4 - d₁.val) % 4 + d₁.val) % 4 = 0 := by omega
  rw [h0, pow_zero, one_smul] at h3
  rw [h3]; congr 1
  rw [I_pow_mod_four, I_pow_mod_four e.val]; congr 1; dsimp only [e]; omega

private lemma conjClass_commute {n : ℕ} {U : Op n} {p₁ p₂ q₁ q₂ : PBar n}
    (hU : IsCliffordUnitary U) (h1 : ConjClass U p₁ q₁) (h2 : ConjClass U p₂ q₂)
    (hcomm : PauliCommute p₁ p₂) : PauliCommute q₁ q₂ := by
  have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  have hmul : ∀ a b : PBar n, U * (pauliW a * pauliW b) * Uᴴ = (U * pauliW a * Uᴴ) * (U * pauliW b * Uᴴ) := by
    intro a b
    calc U * (pauliW a * pauliW b) * Uᴴ
        = U * pauliW a * ((Uᴴ * U) * (pauliW b * Uᴴ)) := by rw [hU1]; simp [Matrix.mul_assoc]
      _ = (U * pauliW a * Uᴴ) * (U * pauliW b * Uᴴ) := by simp [Matrix.mul_assoc]
  have hEq : (U * pauliW p₁ * Uᴴ) * (U * pauliW p₂ * Uᴴ) = (U * pauliW p₂ * Uᴴ) * (U * pauliW p₁ * Uᴴ) := by
    rw [← hmul, ← hmul, hcomm]
  rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm (Complex.I ^ c₂.val)] at hEq
  exact smul_right_injective (Op n) (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero)) hEq

private lemma conjClass_of_pauliMatrix {n : ℕ} {U : Op n} (p : PBar n) {c : Fin 4} {a' b' : Bits n}
    (h : U * pauliMatrix (toBits p.1) (toBits p.2) * Uᴴ = Complex.I ^ c.val • pauliMatrix a' b') :
    ConjClass U p (bitVec a', bitVec b') := by
  obtain ⟨c₁, hc₁⟩ := pauliW_eq_smul_pauliMatrix p
  obtain ⟨c₂, hc₂⟩ := pauliW_eq_smul_pauliMatrix (bitVec a', bitVec b')
  have ha : toBits (bitVec a') = a' := funext fun i => decide_bit_eq (a' i)
  have hb : toBits (bitVec b') = b' := funext fun i => decide_bit_eq (b' i)
  rw [ha, hb] at hc₂
  let e : Fin 4 := ⟨(c₁.val + c.val + (4 - c₂.val)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, ?_⟩
  rw [hc₁, Matrix.mul_smul, Matrix.smul_mul, h, hc₂, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 1; rw [I_pow_mod_four, I_pow_mod_four (e.val + c₂.val)]; congr 1; dsimp only [e]; omega

private lemma hGate_conjClass {n : ℕ} (i₀ : Fin n) (p : PBar n) :
    ConjClass (hGate i₀) p (Function.update p.1 i₀ (p.2 i₀), Function.update p.2 i₀ (p.1 i₀)) := by
  have hm := hGate_conj_pauliMatrix i₀ (toBits p.1) (toBits p.2)
  have h1 : bitVec (Function.update (toBits p.1) i₀ (toBits p.2 i₀)) = Function.update p.1 i₀ (p.2 i₀) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [bitVec, toBits, bit_decide_eq]
    · simp [bitVec, toBits, hj, bit_decide_eq]
  have h2 : bitVec (Function.update (toBits p.2) i₀ (toBits p.1 i₀)) = Function.update p.2 i₀ (p.1 i₀) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [bitVec, toBits, bit_decide_eq]
    · simp [bitVec, toBits, hj, bit_decide_eq]
  rw [← h1, ← h2]
  refine conjClass_of_pauliMatrix p (c := if toBits p.1 i₀ && toBits p.2 i₀ then 2 else 0) ?_
  rw [hm]; congr 1
  cases toBits p.1 i₀ <;> cases toBits p.2 i₀ <;> simp [Complex.I_sq]

private lemma sGate1_conjClass {n : ℕ} (i₀ : Fin n) (p : PBar n) :
    ConjClass (sGate i₀ 1) p (p.1, Function.update p.2 i₀ (p.2 i₀ + p.1 i₀)) := by
  have hm := sGate_conj_pauliMatrix i₀ 1 (toBits p.1) (toBits p.2)
  have h1 : bitVec (toBits p.1) = p.1 := funext fun j => bit_decide_eq (p.1 j)
  have h2 : bitVec (if toBits p.1 i₀ = true ∧ (1 : Fin 4).val % 2 = 1 then
      Function.update (toBits p.2) i₀ (!(toBits p.2 i₀)) else toBits p.2) =
      Function.update p.2 i₀ (p.2 i₀ + p.1 i₀) := by
    ext j; by_cases hj : j = i₀
    · subst hj
      rcases zmod2_eq_0_or_1 (p.1 j) with ha | ha <;> rcases zmod2_eq_0_or_1 (p.2 j) with hb | hb <;>
        simp [bitVec, toBits, bit, ha, hb, zmod2_0_ne_1, zmod2_1_add_1]
    · split_ifs <;> simp [bitVec, toBits, hj, bit_decide_eq]
  rw [← h2, ← h1]
  refine conjClass_of_pauliMatrix p (c := if toBits p.1 i₀ = true then 1 else 0) ?_
  rw [hm, h1]; congr 1; by_cases ht : toBits p.1 i₀ = true <;> simp [ht]

private noncomputable def cnotGate {n : ℕ} (ctrl tgt : Fin n) : Op n :=
  fanoutCNOT ctrl (Function.update (fun _ => false) tgt true)

private lemma cnotGate_isClifford {n : ℕ} (ctrl tgt : Fin n) : IsCliffordUnitary (cnotGate ctrl tgt) :=
  fanoutCNOT_isClifford ctrl _

private lemma cnotGate_conjClass {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (p : PBar n) :
    ConjClass (cnotGate ctrl tgt) p
      (Function.update p.1 tgt (p.1 tgt + p.1 ctrl), Function.update p.2 ctrl (p.2 ctrl + p.2 tgt)) := by
  have hm := fanoutCNOT_conj_pauliMatrix ctrl (Function.update (fun _ => false) tgt true) (toBits p.1) (toBits p.2)
  have h1 : bitVec (fanoutMap ctrl (Function.update (fun _ => false) tgt true) (toBits p.1)) =
      Function.update p.1 tgt (p.1 tgt + p.1 ctrl) := by
    ext j; by_cases hj : j = tgt
    · subst hj
      have hne' : j ≠ ctrl := hne.symm
      rcases zmod2_eq_0_or_1 (p.1 j) with h1 | h1 <;> rcases zmod2_eq_0_or_1 (p.1 ctrl) with h2 | h2 <;>
        simp [bitVec, fanoutMap, toBits, bit, hne', h1, h2, zmod2_0_ne_1, zmod2_1_add_1]
    · by_cases hc : j = ctrl
      · subst hc; simp [bitVec, fanoutMap, toBits, hne, bit_decide_eq]
      · simp [bitVec, fanoutMap, toBits, hj, hc, bit_decide_eq]
  have hpar : decide ((Finset.univ.filter fun j : Fin n =>
      j ≠ ctrl ∧ toBits p.2 j && Function.update (fun _ => false) tgt true j).card % 2 = 1) = toBits p.2 tgt := by
    have hfilt : (Finset.univ.filter fun j : Fin n =>
        j ≠ ctrl ∧ toBits p.2 j && Function.update (fun _ => false) tgt true j) =
        if toBits p.2 tgt then {tgt} else ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = tgt
      · subst hj; cases h : toBits p.2 j <;> simp [hne.symm, h]
      · cases h : toBits p.2 tgt <;> simp [hj]
    rw [hfilt]; cases toBits p.2 tgt <;> simp
  have h2 : bitVec (Function.update (toBits p.2) ctrl (xor (toBits p.2 ctrl)
      (decide ((Finset.univ.filter fun j : Fin n =>
        j ≠ ctrl ∧ toBits p.2 j && Function.update (fun _ => false) tgt true j).card % 2 = 1)))) =
      Function.update p.2 ctrl (p.2 ctrl + p.2 tgt) := by
    rw [hpar]
    ext j; by_cases hj : j = ctrl
    · subst hj
      rcases zmod2_eq_0_or_1 (p.2 j) with h1 | h1 <;> rcases zmod2_eq_0_or_1 (p.2 tgt) with h2 | h2 <;>
        simp [bitVec, toBits, bit, h1, h2, zmod2_0_ne_1, zmod2_1_add_1]
    · simp [bitVec, toBits, hj, bit_decide_eq]
  rw [← h1, ← h2]
  refine conjClass_of_pauliMatrix p (c := 0) ?_
  simpa [cnotGate] using hm

private lemma pauliCommute_zSingle_iff {n : ℕ} (i₀ : Fin n) (p : PBar n) :
    PauliCommute (zSingle i₀) p ↔ p.1 i₀ = 0 := by
  have hZ : pauliW (zSingle i₀) = pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true) := by
    ext y x
    simp only [pauliW, pauliMatrix, Matrix.of_apply, zSingle]
    simp_rw [sigma1_factor]
    simp only [Pi.zero_apply, zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor]
    rw [prod_ite_eq_zero y x]
    by_cases hyx : y = x
    · rw [if_pos hyx, if_pos hyx, prod_ite_neg_one]
      congr 1; congr 1; ext j; by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj, Pi.single_eq_of_ne hj, zmod2_0_ne_1]
    · rw [if_neg hyx, if_neg hyx]
  obtain ⟨c, hc⟩ := pauliW_eq_smul_pauliMatrix p
  have hcomm_iff : PauliCommute (zSingle i₀) p ↔
      pauliW (zSingle i₀) * pauliMatrix (toBits p.1) (toBits p.2) =
        pauliMatrix (toBits p.1) (toBits p.2) * pauliW (zSingle i₀) := by
    unfold PauliCommute; rw [hc, Matrix.mul_smul, Matrix.smul_mul]
    exact ⟨fun h => smul_right_injective (Op n) (pow_ne_zero _ Complex.I_ne_zero) h, fun h => by rw [h]⟩
  rw [hcomm_iff, hZ]
  have hmul : ∀ (u v : Bits n),
      pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true) * pauliMatrix u v =
      (if u i₀ then (-1 : ℂ) else 1) • (pauliMatrix u v * pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true)) := by
    intro u v; ext y x
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · simp only [Bool.false_xor, ↓reduceIte]
      by_cases hyx : y = fun i => xor (u i) (x i)
      · rw [if_pos hyx, ← prod_ite_neg_one, ← prod_ite_neg_one, ← prod_ite_neg_one]
        have hpy : (∏ i : Fin n, if Function.update (fun _ => false) i₀ true i && y i then (-1 : ℂ) else 1) =
            if y i₀ then (-1 : ℂ) else 1 := by
          rw [Finset.prod_eq_single i₀] <;> simp +contextual
        have hpx : (∏ i : Fin n, if Function.update (fun _ => false) i₀ true i && x i then (-1 : ℂ) else 1) =
            if x i₀ then (-1 : ℂ) else 1 := by
          rw [Finset.prod_eq_single i₀] <;> simp +contextual
        rw [hpy, hpx]
        have hyi : y i₀ = xor (u i₀) (x i₀) := congrFun hyx i₀
        rw [hyi]
        cases u i₀ <;> cases x i₀ <;> simp <;> ring
      · rw [if_neg hyx, mul_zero, zero_mul, mul_zero]
    · intro z _ hzx; simp only [Bool.false_xor]
      have hzx' : z ≠ (fun i => x i) := hzx; rw [if_neg hzx', mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
    · intro z _ hzy; simp only [Bool.false_xor]
      have hzy' : y ≠ (fun i => z i) := Ne.symm hzy; rw [if_neg hzy', zero_mul]
    · intro h; exact (h (Finset.mem_univ y)).elim
  rw [hmul]
  constructor
  · intro heq
    rcases zmod2_eq_0_or_1 (p.1 i₀) with h0 | h1
    · exact h0
    · exfalso
      have ht : toBits p.1 i₀ = true := by simp [toBits, h1]
      rw [if_pos ht, neg_one_smul] at heq
      have h2 : (2 : ℂ) • (pauliMatrix (toBits p.1) (toBits p.2) *
          pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true)) = 0 := by
        ext r s
        have hrs := congrArg (fun M : Op n => M r s) heq
        simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hrs ⊢
        linear_combination -hrs
      have hzero : pauliMatrix (toBits p.1) (toBits p.2) *
          pauliMatrix (fun _ => false) (Function.update (fun _ => false) i₀ true) = 0 :=
        (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hent := congrArg (fun M : Op n => M (toBits p.1) (fun _ => false)) hzero
      simp only [Matrix.mul_apply, Matrix.zero_apply, pauliMatrix, Matrix.of_apply] at hent
      rw [Finset.sum_eq_single (fun _ => false)] at hent
      · simp at hent
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h0
    have hf : toBits p.1 i₀ = false := by simp [toBits, h0, zmod2_0_ne_1]
    rw [if_neg (by simp [hf]), one_smul]

/-- Helper: given `S : Finset (Fin n)`, `i₀ ∉ S`, and `p` with `p.1|_S = 0` and `(p.1 i₀, p.2 i₀) ≠ (0, 0)`,
there is a Clifford `U` fixing every `zSingle s` (`s ∈ S`) such that `ConjClass U p (zSingle i₀)`. -/
private lemma reduce_to_zSingle_outside {n : ℕ} (S : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∉ S)
    (p : PBar n) (hpS : ∀ s ∈ S, p.1 s = 0) (hpi₀ : p.1 i₀ ≠ 0 ∨ p.2 i₀ ≠ 0) :
    ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
      ConjClass U p (zSingle i₀) := by
  -- Step 1: Make `p.1 j = 0` for all `j` in a subset `T` disjoint from `S`, keeping `p.2 i₀ = 1`!
  have step1 : ∀ (T : Finset (Fin n)), (∀ j ∈ T, j ∉ S) → ∀ q : PBar n,
      (∀ s ∈ S, q.1 s = 0) → (q.1 i₀ ≠ 0 ∨ q.2 i₀ ≠ 0) →
      ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
        ∃ q' : PBar n, ConjClass U q q' ∧ (∀ s ∈ S, q'.1 s = 0) ∧
          (∀ j ∈ T, q'.1 j = 0) ∧ (∀ j ∉ T, q'.1 j = q.1 j ∧ q'.2 j = q.2 j) ∧
          (i₀ ∈ T → q'.2 i₀ = 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ q hqS _
      exact ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, q, conjClass_one _, hqS,
        by simp, fun _ _ => ⟨rfl, rfl⟩, by simp⟩
    | insert a T ha ih =>
      intro hTS q hqS hqi₀
      have haS : a ∉ S := hTS a (Finset.mem_insert_self a T)
      obtain ⟨U₁, hU₁, hfix₁, q₁, hq₁, hq₁S, hq₁T, hq₁out, hq₁i₀⟩ :=
        ih (fun j hj => hTS j (Finset.mem_insert_of_mem hj)) q hqS hqi₀
      have hq₁a : q₁.1 a = q.1 a ∧ q₁.2 a = q.2 a := hq₁out a ha
      -- Choose local Clifford `G` on qubit `a` (`a ∉ S`) to clear `q₁.1 a` to `0` (and set `q₂.2 a = 1` if `(q₁.1 a, q₁.2 a) ≠ (0,0)`)
      have hloc : ∃ G : Op n, IsCliffordUnitary G ∧ (∀ s ∈ S, ConjClass G (zSingle s) (zSingle s)) ∧
          ∃ q₂ : PBar n, ConjClass G q₁ q₂ ∧ q₂.1 a = 0 ∧
            (∀ j ≠ a, q₂.1 j = q₁.1 j ∧ q₂.2 j = q₁.2 j) ∧
            ((q₁.1 a ≠ 0 ∨ q₁.2 a ≠ 0) → q₂.2 a = 1) := by
        rcases zmod2_eq_0_or_1 (q₁.1 a) with hxa | hxa
        · refine ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, q₁, conjClass_one _, hxa,
            fun _ _ => ⟨rfl, rfl⟩, fun hne => ?_⟩
          rcases zmod2_eq_0_or_1 (q₁.2 a) with hza | hza
          · exact (hne.elim (fun h => h hxa) (fun h => h hza)).elim
          · exact hza
        · rcases zmod2_eq_0_or_1 (q₁.2 a) with hza | hza
          · refine ⟨hGate a, hGate_isClifford a, ?_, _, hGate_conjClass a q₁, by simp [hza], ?_, by simp [hxa]⟩
            · intro s hs; have hsa : s ≠ a := fun h => haS (h ▸ hs)
              have hupd : Function.update (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a 0 = Pi.single s (1 : ZMod 2) := by
                ext j; by_cases hj : j = a; { subst hj; simp [Pi.single_eq_of_ne hsa.symm] }; simp [hj]
              simpa [zSingle, hsa, Pi.single_eq_of_ne hsa.symm, hupd] using hGate_conjClass a (zSingle s)
            · intro j hj; simp [hj]
          · refine ⟨hGate a * sGate a 1, isCliffordUnitary_mul (hGate_isClifford a) (sGate_isClifford a 1), ?_,
              _, conjClass_mul (sGate1_conjClass a q₁) (hGate_conjClass a _),
              by simp [hxa, hza, zmod2_1_add_1], ?_, by simp [hxa]⟩
            · intro s hs; have hsa : s ≠ a := fun h => haS (h ▸ hs)
              have hupd : Function.update (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a 0 = Pi.single s (1 : ZMod 2) := by
                ext j; by_cases hj : j = a; { subst hj; simp [Pi.single_eq_of_ne hsa.symm] }; simp [hj]
              have hs1 : ConjClass (sGate a 1) (zSingle s) (zSingle s) := by
                simpa [zSingle, hsa, Pi.single_eq_of_ne hsa.symm, hupd] using sGate1_conjClass a (zSingle s)
              have hs2 : ConjClass (hGate a) (zSingle s) (zSingle s) := by
                simpa [zSingle, hsa, Pi.single_eq_of_ne hsa.symm, hupd] using hGate_conjClass a (zSingle s)
              exact conjClass_mul hs1 hs2
            · intro j hj; simp [hj]
      obtain ⟨G, hG, hGfix, q₂, hq₂, hq₂a, hq₂other, hq₂nz⟩ := hloc
      refine ⟨G * U₁, isCliffordUnitary_mul hG hU₁, fun s hs => conjClass_mul (hfix₁ s hs) (hGfix s hs),
        q₂, conjClass_mul hq₁ hq₂, ?_, ?_, ?_, ?_⟩
      · intro s hs; have hsa : s ≠ a := fun h => haS (h ▸ hs); rw [(hq₂other s hsa).1]; exact hq₁S s hs
      · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjT
        · exact hq₂a
        · have hja : j ≠ a := fun h => ha (h ▸ hjT); rw [(hq₂other j hja).1]; exact hq₁T j hjT
      · intro j hj; have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a T)
        have hjT : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
        exact ⟨(hq₂other j hja).1.trans (hq₁out j hjT).1, (hq₂other j hja).2.trans (hq₁out j hjT).2⟩
      · intro hiT; rcases Finset.mem_insert.mp hiT with rfl | hiT'
        · exact hq₂nz (by rw [hq₁a.1, hq₁a.2]; exact hqi₀)
        · have hia : i₀ ≠ a := fun h => ha (h ▸ hiT'); rw [(hq₂other i₀ hia).2]; exact hq₁i₀ hiT'
  obtain ⟨U₁, hU₁, hfix₁, q₁, hq₁, hq₁S, hq₁X, _, hq₁i₀⟩ :=
    step1 Sᶜ (fun j hj => Finset.mem_compl.mp hj) p hpS hpi₀
  have hq₁_x0 : q₁.1 = 0 := by
    ext j; by_cases hj : j ∈ S
    · exact hq₁S j hj
    · exact hq₁X j (Finset.mem_compl.mpr hj)
  have hq₁_zi₀ : q₁.2 i₀ = 1 := hq₁i₀ (Finset.mem_compl.mpr hi₀)
  -- Step 2: Clear `q₁.2 j` for every `j ∈ Finset.univ.erase i₀` using `cnotGate j i₀`!
  -- Notice `cnotGate j i₀` fixes `zSingle s` for ALL `s ∈ S` (since `i₀ ∉ S`, so `(zSingle s).2 i₀ = 0`!)
  have step2 : ∀ (R : Finset (Fin n)), i₀ ∉ R → ∀ q : PBar n, q.1 = 0 → q.2 i₀ = 1 →
      ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
        ∃ q' : PBar n, ConjClass U q q' ∧ q'.1 = 0 ∧ q'.2 i₀ = 1 ∧
          (∀ j ∈ R, q'.2 j = 0) ∧ (∀ j ∉ R, q'.2 j = q.2 j) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _ q hx hz
      exact ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, q, conjClass_one _, hx, hz,
        by simp, fun _ _ => rfl⟩
    | insert a R ha ih =>
      intro hiR q hx hz
      have hai₀ : a ≠ i₀ := fun h => hiR (h ▸ Finset.mem_insert_self a R)
      have hiR' : i₀ ∉ R := fun h => hiR (Finset.mem_insert_of_mem h)
      obtain ⟨U, hU, hfix, q', hq', hq'x, hq'z, hq'R, hq'out⟩ := ih hiR' q hx hz
      rcases zmod2_eq_0_or_1 (q'.2 a) with h0 | h1
      · refine ⟨U, hU, hfix, q', hq', hq'x, hq'z, ?_, ?_⟩
        · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjR; { exact h0 }; exact hq'R j hjR
        · intro j hj; exact hq'out j (fun h => hj (Finset.mem_insert_of_mem h))
      · let G := cnotGate a i₀
        have hG : IsCliffordUnitary G := cnotGate_isClifford a i₀
        have hGfix : ∀ s ∈ S, ConjClass G (zSingle s) (zSingle s) := by
          intro s hs
          have hsi₀ : i₀ ≠ s := fun h => hi₀ (h ▸ hs)
          have h := cnotGate_conjClass a i₀ hai₀ (zSingle s)
          have h1' : Function.update (0 : Fin n → ZMod 2) i₀ ((0 : Fin n → ZMod 2) i₀ + (0 : Fin n → ZMod 2) a) = 0 := by
            ext j; by_cases hj : j = i₀ <;> simp [hj]
          have h2' : Function.update (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a ((Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) a + (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) i₀) =
              (Pi.single s (1 : ZMod 2) : Fin n → ZMod 2) := by
            ext j; by_cases hj : j = a
            · subst hj; simp [Pi.single_eq_of_ne hsi₀]
            · simp [hj]
          simpa [G, zSingle, h1', h2'] using h
        let q'' : PBar n := (0, Function.update q'.2 a 0)
        have hGq' : ConjClass G q' q'' := by
          have h := cnotGate_conjClass a i₀ hai₀ q'
          have h1' : Function.update q'.1 i₀ (q'.1 i₀ + q'.1 a) = 0 := by
            ext j; by_cases hj : j = i₀ <;> simp [hj, hq'x]
          have h2' : Function.update q'.2 a (q'.2 a + q'.2 i₀) = Function.update q'.2 a 0 := by
            rw [h1, hq'z, zmod2_1_add_1]
          simpa [G, q'', h1', h2'] using h
        refine ⟨G * U, isCliffordUnitary_mul hG hU, fun s hs => conjClass_mul (hfix s hs) (hGfix s hs),
          q'', conjClass_mul hq' hGq', rfl, by simp [q'', hai₀.symm, hq'z], ?_, ?_⟩
        · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hjR
          · simp [q'']
          · have hja : j ≠ a := fun h => ha (h ▸ hjR); simp [q'', hja, hq'R j hjR]
        · intro j hj
          have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a R)
          have hjR : j ∉ R := fun h => hj (Finset.mem_insert_of_mem h)
          simp [q'', hja, hq'out j hjR]
  obtain ⟨U₂, hU₂, hfix₂, q₂, hq₂, hq₂x, hq₂z, hq₂R, _⟩ :=
    step2 (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _) q₁ hq₁_x0 hq₁_zi₀
  have hq₂_eq : q₂ = zSingle i₀ := by
    refine Prod.ext hq₂x ?_
    ext j; by_cases hj : j = i₀
    · subst hj; simp [zSingle, hq₂z]
    · simp [zSingle, Pi.single_eq_of_ne hj, hq₂R j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
  rw [hq₂_eq] at hq₂
  exact ⟨U₂ * U₁, isCliffordUnitary_mul hU₂ hU₁, fun s hs => conjClass_mul (hfix₁ s hs) (hfix₂ s hs),
    conjClass_mul hq₁ hq₂⟩

private lemma swapGate_zSingle {n : ℕ} (i j : Fin n) :
    ∃ U : Op n, IsCliffordUnitary U ∧ ConjClass U (zSingle i) (zSingle j) := by
  by_cases hij : i = j
  · subst hij; exact ⟨1, isCliffordUnitary_one n, conjClass_one _⟩
  · let U := cnotGate i j * (cnotGate j i * cnotGate i j)
    refine ⟨U, isCliffordUnitary_mul (cnotGate_isClifford i j)
      (isCliffordUnitary_mul (cnotGate_isClifford j i) (cnotGate_isClifford i j)), ?_⟩
    have h1 : ConjClass (cnotGate i j) (zSingle i) (zSingle i) := by
      have h := cnotGate_conjClass i j hij (zSingle i)
      have heq : (Function.update (zSingle i).1 j ((zSingle i).1 j + (zSingle i).1 i),
          Function.update (zSingle i).2 i ((zSingle i).2 i + (zSingle i).2 j)) = zSingle i := by
        refine Prod.ext ?_ ?_
        · ext m; by_cases hm : m = j <;> simp [hm, zSingle]
        · ext m; by_cases hm : m = i
          · subst hm; simp [zSingle, Pi.single_eq_of_ne (Ne.symm hij)]
          · simp [hm, zSingle]
      rwa [heq] at h
    have h2 : ConjClass (cnotGate j i) (zSingle i) (zSingle i + zSingle j) := by
      have h := cnotGate_conjClass j i (Ne.symm hij) (zSingle i)
      have heq : (Function.update (zSingle i).1 i ((zSingle i).1 i + (zSingle i).1 j),
          Function.update (zSingle i).2 j ((zSingle i).2 j + (zSingle i).2 i)) = zSingle i + zSingle j := by
        refine Prod.ext ?_ ?_
        · ext m; by_cases hm : m = i <;> simp [hm, zSingle]
        · ext m; by_cases hm : m = j
          · subst hm; simp [zSingle, Pi.single_eq_of_ne (Ne.symm hij)]
          · by_cases hmi : m = i
            · subst hmi; simp [zSingle, hij]
            · simp [zSingle, hm, hmi, Pi.single_eq_of_ne hmi, Pi.single_eq_of_ne hm]
      rwa [heq] at h
    have h3 : ConjClass (cnotGate i j) (zSingle i + zSingle j) (zSingle j) := by
      have h := cnotGate_conjClass i j hij (zSingle i + zSingle j)
      have heq : (Function.update (zSingle i + zSingle j).1 j ((zSingle i + zSingle j).1 j + (zSingle i + zSingle j).1 i),
          Function.update (zSingle i + zSingle j).2 i ((zSingle i + zSingle j).2 i + (zSingle i + zSingle j).2 j)) = zSingle j := by
        refine Prod.ext ?_ ?_
        · ext m; by_cases hm : m = j <;> simp [hm, zSingle]
        · ext m; by_cases hm : m = i
          · subst hm; simp [zSingle, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij), zmod2_1_add_1]
          · simp [zSingle, hm, Pi.single_eq_of_ne hm]
      rwa [heq] at h
    exact conjClass_mul (conjClass_mul h1 h2) h3

private lemma lemma_2_4_part2_aux {n : ℕ} : ∀ (k : ℕ) (S : Finset (Fin n)) (p : Fin k → PBar n),
    (∀ i, ∀ s ∈ S, (p i).1 s = 0) →
    (∀ i j, PauliCommute (p i) (p j)) →
    (∀ c : Fin k → ZMod 2, (∀ j ∉ S, (∑ i, c i • p i).1 j = 0 ∧ (∑ i, c i • p i).2 j = 0) → c = 0) →
    ∃ U : Op n, IsCliffordUnitary U ∧ (∀ s ∈ S, ConjClass U (zSingle s) (zSingle s)) ∧
      ∃ σ : Fin k → Fin n, Function.Injective σ ∧ (∀ i, σ i ∉ S) ∧
        ∀ i, ConjClass U (p i) (zSingle (σ i)) := by
  intro k
  induction k with
  | zero =>
    intro S p _ _ _
    exact ⟨1, isCliffordUnitary_one n, fun s _ => conjClass_one _, Fin.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro S p hpS hcomm hlin
    -- Find `i₀ ∉ S` where `p 0` is nonzero
    have hi₀_ex : ∃ i₀ : Fin n, i₀ ∉ S ∧ ((p 0).1 i₀ ≠ 0 ∨ (p 0).2 i₀ ≠ 0) := by
      by_contra hall; push Not at hall
      have hc0 := hlin (Pi.single 0 1) (fun j hj => by
        have hsum : (∑ i : Fin (k + 1), (Pi.single (0 : Fin (k + 1)) (1 : ZMod 2) : Fin (k + 1) → ZMod 2) i • p i) = p 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact (h (Finset.mem_univ 0)).elim
        rw [hsum]; exact hall j hj)
      have := congrFun hc0 0; simp at this
    rcases hi₀_ex with ⟨i₀, hi₀S, hpi₀⟩
    obtain ⟨U₁, hU₁, hfix₁, hp0⟩ := reduce_to_zSingle_outside S i₀ hi₀S (p 0) (hpS 0) hpi₀
    -- Image `p' i` of `p i` under `U₁`
    have hex' : ∀ i : Fin (k + 1), ∃ q : PBar n, ConjClass U₁ (p i) q := fun i => conjClass_exists hU₁ (p i)
    let p' : Fin (k + 1) → PBar n := fun i => Classical.choose (hex' i)
    have hp'_conj : ∀ i, ConjClass U₁ (p i) (p' i) := fun i => Classical.choose_spec (hex' i)
    have hp'0 : p' 0 = zSingle i₀ := conjClass_unique (hp'_conj 0) hp0
    let S' : Finset (Fin n) := insert i₀ S
    have hp'_S' : ∀ i : Fin k, ∀ s ∈ S', (p' i.succ).1 s = 0 := by
      intro i s hs
      rw [← pauliCommute_zSingle_iff]
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · rw [← hp'0]; exact conjClass_commute hU₁ (hp'_conj 0) (hp'_conj i.succ) (hcomm 0 i.succ)
      · have hps : PauliCommute (zSingle s) (p i.succ) := (pauliCommute_zSingle_iff s _).mpr (hpS i.succ s hsS)
        exact conjClass_commute hU₁ (hfix₁ s hsS) (hp'_conj i.succ) hps
    have hp'_comm : ∀ i j : Fin k, PauliCommute (p' i.succ) (p' j.succ) := fun i j =>
      conjClass_commute hU₁ (hp'_conj i.succ) (hp'_conj j.succ) (hcomm i.succ j.succ)
    -- Show linear combinations of `p'` are the `U₁`-images of linear combinations of `p`
    have hconj_sum : ∀ {m : ℕ} (f g : Fin m → PBar n) (c : Fin m → ZMod 2),
        (∀ i, ConjClass U₁ (f i) (g i)) → ConjClass U₁ (∑ i, c i • f i) (∑ i, c i • g i) := by
      intro m f g c hfg
      have hT : ∀ (A : Finset (Fin m)), ConjClass U₁ (∑ i ∈ A, c i • f i) (∑ i ∈ A, c i • g i) := by
        intro A; induction A using Finset.induction_on with
        | empty => simp [conjClass_zero hU₁]
        | insert a A ha ihA =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hca : ConjClass U₁ (c a • f a) (c a • g a) := by
            rcases zmod2_eq_0_or_1 (c a) with h0 | h1
            · simp [h0, conjClass_zero hU₁]
            · simp [h1, hfg a]
          exact conjClass_add hU₁ hca ihA
      exact hT Finset.univ
    have hp'_lin : ∀ c : Fin k → ZMod 2,
        (∀ j ∉ S', (∑ i, c i • p' i.succ).1 j = 0 ∧ (∑ i, c i • p' i.succ).2 j = 0) → c = 0 := by
      intro c hc
      let qsum := ∑ i : Fin k, c i • p' i.succ
      -- Since `qsum.1|_S' = 0` and `qsum` is `0` outside `S'`, `qsum` is a sum of `zSingle s` for `s ∈ S'`!
      have hqsum_x : qsum.1 = 0 := by
        ext j; by_cases hj : j ∈ S'
        · show (∑ i : Fin k, c i • p' i.succ).1 j = 0
          have : ∀ A : Finset (Fin k), (∑ i ∈ A, c i • p' i.succ).1 j = 0 := by
            intro A; induction A using Finset.induction_on with
            | empty => simp
            | insert a A ha ihA =>
              rw [Finset.sum_insert ha]; simp [hp'_S' a j hj, ihA]
          exact this Finset.univ
        · exact (hc j hj).1
      -- Write `qsum = qsum.2 i₀ • zSingle i₀ + ∑_{s ∈ S} qsum.2 s • zSingle s`
      let zS : PBar n := ∑ s ∈ S, qsum.2 s • zSingle s
      have hqsum_eq : qsum = qsum.2 i₀ • zSingle i₀ + zS := by
        refine Prod.ext ?_ ?_
        · rw [hqsum_x]; ext j
          have hzSx : zS.1 j = 0 := by
            dsimp only [zS]
            have : ∀ A : Finset (Fin n), (∑ s ∈ A, qsum.2 s • zSingle s).1 j = 0 := by
              intro A; induction A using Finset.induction_on with
              | empty => simp
              | insert a A ha ihA => rw [Finset.sum_insert ha]; simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ihA, add_zero]; simp [zSingle]
            exact this S
          simp [zSingle, hzSx]
        · ext j
          have hzSz : zS.2 j = if j ∈ S then qsum.2 j else 0 := by
            dsimp only [zS]
            have : ∀ A : Finset (Fin n), (∑ s ∈ A, qsum.2 s • zSingle s).2 j = if j ∈ A then qsum.2 j else 0 := by
              intro A; induction A using Finset.induction_on with
              | empty => simp
              | insert a A ha ihA =>
                rw [Finset.sum_insert ha]; simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ihA]
                by_cases hja : j = a
                · subst hja; simp [zSingle, ha]
                · simp [zSingle, Pi.single_eq_of_ne hja, hja]
            exact this S
          simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, zSingle, hzSz]
          by_cases hji : j = i₀
          · subst hji; simp [hi₀S]
          · simp only [Pi.single_eq_of_ne hji, mul_zero, zero_add]
            by_cases hjS : j ∈ S
            · simp [hjS]
            · simp only [hjS, ↓reduceIte]
              exact (hc j (fun hm => (Finset.mem_insert.mp hm).elim hji hjS)).2
      -- Pull back `qsum + qsum.2 i₀ • p' 0 = zS` via `U₁`!
      have hU₁_zS : ConjClass U₁ zS zS := by
        dsimp only [zS]
        have : ∀ A : Finset (Fin n), (∀ s ∈ A, s ∈ S) →
            ConjClass U₁ (∑ s ∈ A, qsum.2 s • zSingle s) (∑ s ∈ A, qsum.2 s • zSingle s) := by
          intro A; induction A using Finset.induction_on with
          | empty => intro _; simp [conjClass_zero hU₁]
          | insert a A ha ihA =>
            intro hAS; rw [Finset.sum_insert ha]
            have hca : ConjClass U₁ (qsum.2 a • zSingle a) (qsum.2 a • zSingle a) := by
              rcases zmod2_eq_0_or_1 (qsum.2 a) with h0 | h1
              · simp [h0, conjClass_zero hU₁]
              · simp [h1, hfix₁ a (hAS a (Finset.mem_insert_self a A))]
            exact conjClass_add hU₁ hca (ihA (fun s hs => hAS s (Finset.mem_insert_of_mem hs)))
        exact this S (fun _ h => h)
      let c_full : Fin (k + 1) → ZMod 2 := Fin.cons (qsum.2 i₀) c
      have himg : ConjClass U₁ (∑ i : Fin (k + 1), c_full i • p i) zS := by
        have h1 := hconj_sum p p' c_full hp'_conj
        have hsum_eq : (∑ i : Fin (k + 1), c_full i • p' i) = zS := by
          rw [Fin.sum_univ_succ]; simp only [c_full, Fin.cons_zero, Fin.cons_succ, hp'0]
          let a : ZMod 2 := qsum.2 i₀
          change a • zSingle i₀ + qsum = zS
          have hqsum_eq' : qsum = a • zSingle i₀ + zS := hqsum_eq
          rw [hqsum_eq', ← add_assoc]
          have htwice : a • zSingle i₀ + a • zSingle i₀ = 0 := by
            refine Prod.ext ?_ ?_
            · ext j; simp [zSingle]
            · ext j; simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply]
              rcases zmod2_eq_0_or_1 (a * (zSingle i₀).2 j) with h | h <;> simp [h, zmod2_1_add_1]
          rw [htwice, zero_add]
        rwa [hsum_eq] at h1
      have hpre_eq : (∑ i : Fin (k + 1), c_full i • p i) = zS := by
        have h1 := conjClass_star hU₁ himg
        have h2 := conjClass_star hU₁ hU₁_zS
        exact conjClass_unique h1 h2
      have hcfull0 : c_full = 0 := hlin c_full (fun j hj => by
        rw [hpre_eq]
        have hzSx : zS.1 j = 0 := by
          dsimp only [zS]
          have : ∀ A : Finset (Fin n), (∑ s ∈ A, qsum.2 s • zSingle s).1 j = 0 := by
            intro A; induction A using Finset.induction_on with
            | empty => simp
            | insert a A ha ihA => rw [Finset.sum_insert ha]; simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ihA, add_zero]; simp [zSingle]
          exact this S
        have hzSz : zS.2 j = 0 := by
          dsimp only [zS]
          have : ∀ A : Finset (Fin n), j ∉ A → (∑ s ∈ A, qsum.2 s • zSingle s).2 j = 0 := by
            intro A; induction A using Finset.induction_on with
            | empty => intro _; simp
            | insert a A ha ihA =>
              intro hjA; rw [Finset.sum_insert ha]
              have hja : j ≠ a := fun h => hjA (h ▸ Finset.mem_insert_self a A)
              simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ihA (fun h => hjA (Finset.mem_insert_of_mem h)), add_zero]; simp [zSingle, Pi.single_eq_of_ne hja]
          exact this S hj
        exact ⟨hzSx, hzSz⟩)
      ext i; have := congrFun hcfull0 i.succ; simpa [c_full] using this
    obtain ⟨U₂, hU₂, hfix₂, σ', hσ'inj, hσ'S', hσ'conj⟩ := ih S' (fun i => p' i.succ) hp'_S' hp'_comm hp'_lin
    refine ⟨U₂ * U₁, isCliffordUnitary_mul hU₂ hU₁,
      fun s hs => conjClass_mul (hfix₁ s hs) (hfix₂ s (Finset.mem_insert_of_mem hs)),
      Fin.cons i₀ σ', ?_, ?_, ?_⟩
    · intro a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
      · rfl
      · exfalso; simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact hσ'S' b' (hab ▸ Finset.mem_insert_self i₀ S)
      · exfalso; simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact hσ'S' a' (hab.symm ▸ Finset.mem_insert_self i₀ S)
      · simp only [Fin.cons_succ] at hab; exact congrArg Fin.succ (hσ'inj hab)
    · intro i; refine Fin.cases hi₀S (fun i' => fun h => hσ'S' i' (Finset.mem_insert_of_mem h)) i
    · intro i; refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [Fin.cons_zero]
        exact conjClass_mul hp0 (hfix₂ i₀ (Finset.mem_insert_self i₀ S))
      · simp only [Fin.cons_succ]
        exact conjClass_mul (hp'_conj i'.succ) (hσ'conj i')

private noncomputable def pauliX {n : ℕ} (mask : Bits n) : Op n :=
  pauliMatrix mask (fun _ => false)

private lemma pauliX_conjTranspose {n : ℕ} (mask : Bits n) : (pauliX mask)ᴴ = pauliX mask := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliX, pauliMatrix, Matrix.of_apply, Bool.false_and,
    Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  have hiff : x = (fun i => xor (mask i) (y i)) ↔ y = (fun i => xor (mask i) (x i)) := by
    constructor <;> (intro h; ext i; have hi := congrFun h i; revert hi; cases mask i <;> cases x i <;> cases y i <;> decide)
  by_cases h : x = fun i => xor (mask i) (y i)
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private lemma pauliX_unitary {n : ℕ} (mask : Bits n) : pauliX mask ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliX_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, pauliX, pauliMatrix, Matrix.of_apply, Bool.false_and,
    Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun i => xor (mask i) (x i))]
  · rw [if_pos rfl, mul_one]
    have hx : (fun i => xor (mask i) (xor (mask i) (x i))) = x := by
      ext i; cases mask i <;> cases x i <;> rfl
    rw [hx]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliX_isClifford {n : ℕ} (mask : Bits n) : IsCliffordUnitary (pauliX mask) := by
  refine ⟨pauliX_unitary mask, ?_⟩
  rintro P ⟨c, u, v, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.star_eq_conjTranspose, pauliX_conjTranspose]
  let m := (Finset.univ.filter fun i : Fin n => v i && mask i).card
  let c' : Fin 4 := ⟨(c.val + (if m % 2 = 1 then 2 else 0)) % 4, Nat.mod_lt _ (by omega)⟩
  refine ⟨c', u, v, ?_⟩
  have hphase : Complex.I ^ c'.val = Complex.I ^ c.val * (-1 : ℂ) ^ m := by
    change Complex.I ^ ((c.val + (if m % 2 = 1 then 2 else 0)) % 4) = _
    rw [← I_pow_mod_four, pow_add]; congr 1
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [if_neg (by omega), pow_zero, ← Nat.div_add_mod m 2, h0, add_zero, pow_mul]; norm_num
    · rw [if_pos h1, Complex.I_sq, ← Nat.div_add_mod m 2, h1, pow_add, pow_mul]; norm_num
  rw [hphase, mul_smul]; congr 1
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliX, pauliMatrix, Matrix.of_apply,
    Bool.false_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun i => xor (mask i) (x i))]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (fun i => xor (mask i) (y i))]
    · have hy : y = fun i => xor (mask i) (xor (mask i) (y i)) := by ext i; cases mask i <;> cases y i <;> rfl
      rw [if_pos hy, one_mul]
      have hcond : ((fun i => xor (mask i) (y i)) = fun i => xor (u i) (xor (mask i) (x i))) ↔
          (y = fun i => xor (u i) (x i)) := by
        constructor <;> (intro h; ext i; have hi := congrFun h i; revert hi; cases mask i <;> cases u i <;> cases x i <;> cases y i <;> decide)
      by_cases hc : y = fun i => xor (u i) (x i)
      · rw [if_pos (hcond.mpr hc), if_pos hc, ← prod_ite_neg_one, ← prod_ite_neg_one, ← prod_ite_neg_one]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _; dsimp only
        have hbool : ∀ a b c : Bool, (if (a && (b ^^ c)) = true then (-1 : ℂ) else 1) =
            (if (a && b) = true then (-1 : ℂ) else 1) * (if (a && c) = true then (-1 : ℂ) else 1) := by
          intro a b c; cases a <;> cases b <;> cases c <;> norm_num
        exact hbool (v i) (mask i) (x i)
      · rw [if_neg (mt hcond.mp hc), if_neg hc, mul_zero]
    · intro w _ hw; rw [if_neg (fun h => hw (by rw [h]; ext i; dsimp only; cases mask i <;> cases w i <;> rfl)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliX_conj_zSingle {n : ℕ} (mask : Bits n) (j : Fin n) :
    pauliX mask * pauliW (zSingle j) * (pauliX mask)ᴴ =
      (if mask j then (-1 : ℂ) else 1) • pauliW (zSingle j) := by
  rw [pauliX_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliX, pauliMatrix, Matrix.of_apply,
    Bool.false_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, pow_zero]
  rw [Finset.sum_eq_single (fun i => xor (mask i) (x i))]
  · rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single (fun i => xor (mask i) (y i))]
    · have hy : y = fun i => xor (mask i) (xor (mask i) (y i)) := by ext i; cases mask i <;> cases y i <;> rfl
      rw [if_pos hy, one_mul]
      simp only [pauliW, Matrix.of_apply, zSingle]
      simp_rw [sigma1_factor]
      simp only [Pi.zero_apply, zmod2_val_0, zero_mul, pow_zero, one_mul, zmod2_0_ne_1, decide_false, Bool.false_xor]
      rw [prod_ite_eq_zero, prod_ite_eq_zero]
      have hcond : ((fun i => xor (mask i) (y i)) = fun i => xor (mask i) (x i)) ↔ y = x := by
        constructor
        · intro h; ext i; have hi := congrFun h i; revert hi; cases mask i <;> cases x i <;> cases y i <;> decide
        · intro h; rw [h]
      by_cases hyx : y = x
      · rw [if_pos (hcond.mpr hyx), if_pos hyx, Finset.prod_eq_single j, Finset.prod_eq_single j]
        · simp only [Pi.single_eq_same, decide_true, Bool.true_and]
          cases mask j <;> cases x j <;> simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · rw [if_neg (mt hcond.mp hyx), if_neg hyx, mul_zero]
    · intro w _ hw; rw [if_neg (fun h => hw (by rw [h]; ext i; dsimp only; cases mask i <;> cases w i <;> rfl)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Lemma 2.4 (Clifford conjugation; arXiv:2610.06819v1, p. 8). -/
theorem lemma_2_4 (n : ℕ) :
    (∀ p q : PBar n, p ≠ 0 → q ≠ 0 → ∃ U : Op n, IsCliffordUnitary U ∧ ConjClass U p q) ∧
    (∀ (k : ℕ) (p : Fin k → PBar n), LinearIndependent (ZMod 2) p →
      (∀ i j, PauliCommute (p i) (p j)) →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, ConjClass U (p i) (zSingle (σ i))) ∧
    (∀ H : Set (Op n), IsSignedPauliGroup H →
      ∀ (k : ℕ) (g : Fin k → Op n) (p : Fin k → PBar n), (∀ i, g i ∈ H) →
      (∀ i, g i = pauliW (p i) ∨ g i = -pauliW (p i)) → LinearIndependent (ZMod 2) p →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, U * g i * Uᴴ = pauliW (zSingle (σ i))) := by
  have hpart2 : ∀ (k : ℕ) (p : Fin k → PBar n), LinearIndependent (ZMod 2) p →
      (∀ i j, PauliCommute (p i) (p j)) →
      ∃ U : Op n, IsCliffordUnitary U ∧ ∃ σ : Fin k → Fin n, Function.Injective σ ∧
        ∀ i, ConjClass U (p i) (zSingle (σ i)) := by
    intro k p hlin hcomm
    obtain ⟨U, hU, _, σ, hσ, _, hconj⟩ := lemma_2_4_part2_aux k ∅ p (by simp) hcomm (fun c hc => by
      have h0 : ∑ i : Fin k, c i • p i = 0 := by
        refine Prod.ext (funext fun j => (hc j (by simp)).1) (funext fun j => (hc j (by simp)).2)
      have hli := Fintype.linearIndependent_iff.mp hlin c h0
      exact funext hli)
    exact ⟨U, hU, σ, hσ, hconj⟩
  refine ⟨?_, hpart2, ?_⟩
  · -- Part 1: Transitivity on nonzero `PBar n`
    intro p q hp hq
    have hex_nz : ∀ r : PBar n, r ≠ 0 → ∃ i : Fin n, r.1 i ≠ 0 ∨ r.2 i ≠ 0 := by
      intro r hr; by_contra hall; push Not at hall
      exact hr (Prod.ext (funext fun i => (hall i).1) (funext fun i => (hall i).2))
    obtain ⟨ip, hip⟩ := hex_nz p hp
    obtain ⟨iq, hiq⟩ := hex_nz q hq
    obtain ⟨Up, hUp, _, hcp⟩ := reduce_to_zSingle_outside ∅ ip (by simp) p (by simp) hip
    obtain ⟨Uq, hUq, _, hcq⟩ := reduce_to_zSingle_outside ∅ iq (by simp) q (by simp) hiq
    obtain ⟨Us, hUs, hcs⟩ := swapGate_zSingle ip iq
    refine ⟨star Uq * (Us * Up),
      isCliffordUnitary_mul (isCliffordUnitary_star hUq) (isCliffordUnitary_mul hUs hUp),
      conjClass_mul (conjClass_mul hcp hcs) (conjClass_star hUq hcq)⟩
  · -- Part 3: Signed Hermitian Pauli group signs made positive
    intro H hH k g p hgH hgp hlin
    have hcomm : ∀ i j : Fin k, PauliCommute (p i) (p j) := by
      intro i j
      have hgc : g i * g j = g j * g i := hH.2.2.2.1 (g i) (hgH i) (g j) (hgH j)
      unfold PauliCommute
      rcases hgp i with hi | hi <;> rcases hgp j with hj | hj <;> rw [hi, hj] at hgc
      · exact hgc
      · simpa [Matrix.mul_neg, neg_mul] using hgc
      · simpa [Matrix.neg_mul, mul_neg] using hgc
      · simpa [Matrix.neg_mul, Matrix.mul_neg] using hgc
    obtain ⟨U₁, hU₁, σ, hσ, hconj⟩ := hpart2 k p hlin hcomm
    have hsigned : ∀ i : Fin k, U₁ * g i * U₁ᴴ = pauliW (zSingle (σ i)) ∨
        U₁ * g i * U₁ᴴ = -pauliW (zSingle (σ i)) := by
      intro i
      have hsp : IsSignedPauli (U₁ * g i * U₁ᴴ) := by
        have hs := isSignedPauli_conj (isCliffordUnitary_star hU₁) ⟨p i, hgp i⟩
        simpa [Matrix.star_eq_conjTranspose] using hs
      obtain ⟨q, hq⟩ := hsp
      have hcq : ConjClass U₁ (p i) q := by
        rcases hgp i with hgi | hgi
        · rw [hgi] at hq
          rcases hq with hpos | hneg
          · exact ⟨0, by simpa using hpos⟩
          · exact ⟨2, by simpa [Complex.I_sq] using hneg⟩
        · rw [hgi, Matrix.mul_neg, Matrix.neg_mul] at hq
          rcases hq with hpos | hneg
          · exact ⟨2, by
              have : U₁ * pauliW (p i) * U₁ᴴ = -pauliW q := by
                have := congrArg Neg.neg hpos; simpa using this
              simpa [Complex.I_sq] using this⟩
          · exact ⟨0, by
              have : U₁ * pauliW (p i) * U₁ᴴ = pauliW q := by
                have := congrArg Neg.neg hneg; simpa using this
              simpa using this⟩
      have hq_eq : q = zSingle (σ i) := conjClass_unique hcq (hconj i)
      rwa [hq_eq] at hq
    classical
    let mask : Bits n := fun j =>
      if h : ∃ i : Fin k, σ i = j then
        decide (U₁ * g (Classical.choose h) * U₁ᴴ = -pauliW (zSingle j))
      else false
    refine ⟨pauliX mask * U₁, isCliffordUnitary_mul (pauliX_isClifford mask) hU₁, σ, hσ, ?_⟩
    intro i
    have hmul : (pauliX mask * U₁) * g i * (pauliX mask * U₁)ᴴ =
        pauliX mask * (U₁ * g i * U₁ᴴ) * (pauliX mask)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    have hmi : mask (σ i) = decide (U₁ * g i * U₁ᴴ = -pauliW (zSingle (σ i))) := by
      have hex : ∃ i' : Fin k, σ i' = σ i := ⟨i, rfl⟩
      simp only [mask, dif_pos hex]
      have hch : Classical.choose hex = i := hσ (Classical.choose_spec hex)
      rw [hch]
    rcases hsigned i with hpos | hneg
    · have hne : U₁ * g i * U₁ᴴ ≠ -pauliW (zSingle (σ i)) := by
        intro heq
        have h0 : (2 : ℂ) • pauliW (zSingle (σ i)) = 0 := by
          have h1 : pauliW (zSingle (σ i)) = -pauliW (zSingle (σ i)) := hpos.symm.trans heq
          ext r s; have hrs := congrArg (fun M : Op n => M r s) h1
          simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hrs ⊢
          linear_combination hrs
        exact pauliW_ne_zero _ ((smul_eq_zero.mp h0).resolve_left (by norm_num))
      rw [hpos, pauliX_conj_zSingle, hmi, decide_eq_false hne]; simp
    · rw [hneg, Matrix.mul_neg, Matrix.neg_mul, pauliX_conj_zSingle, hmi, decide_eq_true hneg]; simp


private lemma pauliW_zeroState_eval {n : ℕ} (p : PBar n) (y : Bits n) :
    (pauliW p *ᵥ zeroState n) y =
      if y = toBits p.1 then ∏ i : Fin n, Complex.I ^ ((p.1 i).val * (p.2 i).val) else 0 := by
  simp only [Matrix.mulVec, dotProduct, pauliW, Matrix.of_apply, zeroState]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [↓reduceIte, mul_one]
    simp_rw [sigma1_factor]
    simp only [Bool.xor_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.prod_mul_distrib]
    by_cases hy : y = toBits p.1
    · rw [if_pos hy]
      have h1 : (∏ i : Fin n, if y i = decide (p.1 i = 1) then (1 : ℂ) else 0) = 1 := by
        apply Finset.prod_eq_one; intro i _
        have := congrFun hy i; simp [toBits] at this; simp [this]
      rw [h1, mul_one]
    · rw [if_neg hy]
      have hex : ∃ i : Fin n, y i ≠ toBits p.1 i := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h0 : (∏ k : Fin n, if y k = decide (p.1 k = 1) then (1 : ℂ) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [toBits] at hi; rw [if_neg hi]
      rw [h0, mul_zero]
  · intro x _ hx; rw [if_neg hx, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliW_zClass_mulVec_zeroState {n : ℕ} (p : PBar n) (hp : p.1 = 0) :
    pauliW p *ᵥ zeroState n = zeroState n := by
  ext y
  rw [pauliW_zeroState_eval]
  have htb : toBits p.1 = fun _ => false := by
    ext i; simp [toBits, hp]
  have hprod : (∏ i : Fin n, Complex.I ^ ((p.1 i).val * (p.2 i).val)) = 1 := by
    apply Finset.prod_eq_one; intro i _; simp [hp, zmod2_val_0]
  rw [htb, hprod]; rfl

private lemma signedStabGroup_zeroState {n : ℕ} (P : Op n) :
    P ∈ signedStabGroup (zeroState n) ↔ ∃ p : PBar n, p.1 = 0 ∧ P = pauliW p := by
  constructor
  · rintro ⟨⟨c, p, rfl⟩, hfix⟩
    have h0 := congrFun hfix (fun _ => false)
    have h1 := congrFun hfix (toBits p.1)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, pauliW_zeroState_eval] at h0 h1
    have hnz : Complex.I ^ c.val * ∏ i : Fin n, Complex.I ^ ((p.1 i).val * (p.2 i).val) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ Complex.I_ne_zero)
    simp only [↓reduceIte] at h1
    have htb : toBits p.1 = fun _ => false := by
      by_contra hne
      simp only [zeroState, if_neg hne] at h1
      exact hnz h1
    have hp1 : p.1 = 0 := by
      ext i; have hi := congrFun htb i; simp only [toBits, decide_eq_false_iff_not] at hi
      rcases zmod2_eq_0_or_1 (p.1 i) with h | h
      · exact h
      · exact (hi h).elim
    have hprod : (∏ i : Fin n, Complex.I ^ ((p.1 i).val * (p.2 i).val)) = 1 := by
      apply Finset.prod_eq_one; intro i _; simp [hp1, zmod2_val_0]
    rw [htb, hprod, mul_one] at h1
    simp only [zeroState, ↓reduceIte] at h1
    refine ⟨p, hp1, ?_⟩
    rw [h1, one_smul]
  · rintro ⟨p, hp1, rfl⟩
    refine ⟨⟨0, p, by simp⟩, pauliW_zClass_mulVec_zeroState p hp1⟩

private lemma zClasses_comm {n : ℕ} : ∀ p ∈ zClasses n, ∀ q ∈ zClasses n, PauliCommute p q := by
  intro p hp q hq
  -- Both `pauliW p` and `pauliW q` are diagonal matrices!
  have hdiag : ∀ (r : PBar n), r.1 = 0 → ∀ y x : Bits n, y ≠ x → pauliW r y x = 0 := by
    intro r hr y x hyx
    simp only [pauliW, Matrix.of_apply]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [sigma1_factor]; simp [hr, zmod2_0_ne_1, hi]
  unfold PauliCommute; ext y x
  simp only [Matrix.mul_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [Finset.sum_eq_single y, Finset.sum_eq_single y]
    · ring
    · intro z _ hzy; rw [hdiag p hp z y hzy, mul_zero]
    · intro h; exact (h (Finset.mem_univ y)).elim
    · intro z _ hzy; rw [hdiag q hq z y hzy, mul_zero]
    · intro h; exact (h (Finset.mem_univ y)).elim
  · trans (0 : ℂ)
    · apply Finset.sum_eq_zero; intro z _
      by_cases hzy : z = y
      · subst hzy; rw [hdiag q hq z x hyx, mul_zero]
      · rw [hdiag p hp y z (Ne.symm hzy), zero_mul]
    · symm; apply Finset.sum_eq_zero; intro z _
      by_cases hzy : z = y
      · subst hzy; rw [hdiag p hp z x hyx, mul_zero]
      · rw [hdiag q hq y z (Ne.symm hzy), zero_mul]

private def zClasses_addSubgroup (n : ℕ) : AddSubgroup (PBar n) :=
  { carrier := zClasses n
    zero_mem' := rfl
    add_mem' := fun {a b} ha hb => by change a.1 + b.1 = 0; rw [ha, hb, zero_add]
    neg_mem' := fun {a} ha => by change -a.1 = 0; rw [ha, neg_zero] }

private lemma zClasses_isMaxCommuting (n : ℕ) : IsMaxCommuting (zClasses_addSubgroup n) := by
  refine ⟨zClasses_comm, fun G' hG' hle => ?_⟩
  apply le_antisymm _ hle
  intro q hq
  change q.1 = 0; ext i
  have hzi : zSingle i ∈ G' := hle (show (zSingle i).1 = 0 from rfl)
  exact (pauliCommute_zSingle_iff i q).mp (hG' (zSingle i) hzi q hq)

private lemma zClasses_ncard (n : ℕ) : (zClasses n).ncard = 2 ^ n := by
  have heq : zClasses n = Set.range (fun z : Fin n → ZMod 2 => ((0 : Fin n → ZMod 2), z)) := by
    ext ⟨a, b⟩; simp [zClasses, eq_comm]
  rw [heq, Set.ncard_range_of_injective (fun _ _ h => (Prod.mk.inj h).2),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma pauliW_inj {n : ℕ} : Function.Injective (@pauliW n) := fun p q h =>
  pauliW_eq_smul_iff 0 0 p q (by simpa using h)

private lemma conjClass_bijective_fun {n : ℕ} {U : Op n} (hU : IsCliffordUnitary U) :
    ∃ φ : PBar n ≃ PBar n, ∀ p, ConjClass U p (φ p) := by
  classical
  let f : PBar n → PBar n := fun p => Classical.choose (conjClass_exists hU p)
  let g : PBar n → PBar n := fun q => Classical.choose (conjClass_exists (isCliffordUnitary_star hU) q)
  have hf : ∀ p, ConjClass U p (f p) := fun p => Classical.choose_spec (conjClass_exists hU p)
  have hg : ∀ q, ConjClass (star U) q (g q) := fun q => Classical.choose_spec (conjClass_exists (isCliffordUnitary_star hU) q)
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · intro p
    exact conjClass_unique (hg (f p)) (conjClass_star hU (hf p))
  · intro q
    have h1 := conjClass_star (isCliffordUnitary_star hU) (hg q)
    rw [star_star] at h1
    exact conjClass_unique (hf (g q)) h1

/-- Lemma 2.7 (Maximal commuting Pauli groups; arXiv:2610.06819v1, p. 8). -/
theorem lemma_2_7 (n : ℕ) :
    (∀ s : QState n, IsStabilizerState s →
      (∀ P ∈ signedStabGroup s, ∀ P' ∈ signedStabGroup s, ∀ p : PBar n,
          InClass P p → InClass P' p → P = P') ∧
      (signedStabGroup s).ncard = 2 ^ n ∧ (pfStabGroup s).ncard = 2 ^ n ∧
      (∃ G : AddSubgroup (PBar n), IsMaxCommuting G ∧ (G : Set (PBar n)) = pfStabGroup s) ∧
      (∀ q : PBar n, (∀ p ∈ pfStabGroup s, PauliCommute p q) → q ∈ pfStabGroup s)) ∧
    (∀ G : AddSubgroup (PBar n), IsMaxCommuting G →
      (G : Set (PBar n)).ncard = 2 ^ n ∧
      ∃ U : Op n, IsCliffordUnitary U ∧
        {q : PBar n | ∃ p ∈ G, ConjClass U p q} = zClasses n) := by
  classical
  constructor
  · -- Part 1: Properties of `signedStabGroup s` and `pfStabGroup s` for stabilizer state `s = U *ᵥ zeroState n`
    rintro s ⟨U, hU, rfl⟩
    have hU1 : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU.1
    have hU2 : U * Uᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU.1
    have hUstar : IsCliffordUnitary (star U) := isCliffordUnitary_star hU
    obtain ⟨φ, hφ⟩ := conjClass_bijective_fun hUstar
    -- Conjugation equivalence between `signedStabGroup (U *ᵥ zeroState n)` and `signedStabGroup (zeroState n)`
    have hH_iff : ∀ P : Op n, P ∈ signedStabGroup (U *ᵥ zeroState n) ↔
        Uᴴ * P * U ∈ signedStabGroup (zeroState n) := by
      intro P
      constructor
      · rintro ⟨hPm, hPfix⟩
        refine ⟨?_, ?_⟩
        · rw [← pauliGroupSet_eq_pauliGroup] at hPm ⊢
          have h := hUstar.2 P hPm
          simpa [Matrix.star_eq_conjTranspose, star_star] using h
        · calc (Uᴴ * P * U) *ᵥ zeroState n
              = Uᴴ *ᵥ (P *ᵥ (U *ᵥ zeroState n)) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = Uᴴ *ᵥ (U *ᵥ zeroState n) := by rw [hPfix]
            _ = zeroState n := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
      · rintro ⟨hQm, hQfix⟩
        refine ⟨?_, ?_⟩
        · rw [← pauliGroupSet_eq_pauliGroup] at hQm ⊢
          have h := hU.2 (Uᴴ * P * U) hQm
          have hrec : U * (Uᴴ * P * U) * star U = P := by
            rw [Matrix.star_eq_conjTranspose]
            calc U * (Uᴴ * P * U) * Uᴴ
                = (U * Uᴴ) * P * (U * Uᴴ) := by simp [Matrix.mul_assoc]
              _ = P := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
          rwa [hrec] at h
        · calc P *ᵥ (U *ᵥ zeroState n)
              = (U * (Uᴴ * P * U)) *ᵥ zeroState n := by
                  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul, ← Matrix.mulVec_mulVec]
            _ = U *ᵥ ((Uᴴ * P * U) *ᵥ zeroState n) := by rw [← Matrix.mulVec_mulVec]
            _ = U *ᵥ zeroState n := by rw [hQfix]
    -- Characterization of `pfStabGroup (U *ᵥ zeroState n)` = `φ ⁻¹' (zClasses n)`!
    have hG_eq : pfStabGroup (U *ᵥ zeroState n) = {p : PBar n | φ p ∈ zClasses n} := by
      ext p; constructor
      · rintro ⟨P, hPH, ⟨c, hPc⟩⟩
        have hQ := (hH_iff P).mp hPH
        obtain ⟨r, hr1, hr⟩ := (signedStabGroup_zeroState _).mp hQ
        obtain ⟨d, hd⟩ := hφ p
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at hd
        have hconj : Uᴴ * P * U = Complex.I ^ ((c.val + d.val) % 4) • pauliW (φ p) := by
          rw [hPc, Matrix.mul_smul, Matrix.smul_mul, hd, smul_smul, ← pow_add, I_pow_mod_four]
        have hreq : r = φ p := pauliW_eq_smul_iff 0 ⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩ r (φ p)
          (by simpa [← hr] using hconj)
        show (φ p).1 = 0; rw [← hreq]; exact hr1
      · intro hpZ
        have hQ : pauliW (φ p) ∈ signedStabGroup (zeroState n) :=
          (signedStabGroup_zeroState _).mpr ⟨φ p, hpZ, rfl⟩
        let P := U * pauliW (φ p) * Uᴴ
        have hPH : P ∈ signedStabGroup (U *ᵥ zeroState n) := by
          rw [hH_iff]
          have hrec : Uᴴ * P * U = pauliW (φ p) := by
            dsimp only [P]
            calc Uᴴ * (U * pauliW (φ p) * Uᴴ) * U
                = (Uᴴ * U) * pauliW (φ p) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
              _ = pauliW (φ p) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
          rwa [hrec]
        have hconj : ConjClass U (φ p) p := by
          have := conjClass_star hUstar (hφ p); rwa [star_star] at this
        obtain ⟨c, hc⟩ := hconj
        exact ⟨P, hPH, ⟨c, hc⟩⟩
    -- 1a. Injectivity of `P_n → P̄_n` on `signedStabGroup (U *ᵥ zeroState n)`
    have hinj : ∀ P ∈ signedStabGroup (U *ᵥ zeroState n), ∀ P' ∈ signedStabGroup (U *ᵥ zeroState n),
        ∀ p : PBar n, InClass P p → InClass P' p → P = P' := by
      intro P hP P' hP' p ⟨c, hc⟩ ⟨c', hc'⟩
      obtain ⟨r, hr1, hr⟩ := (signedStabGroup_zeroState _).mp ((hH_iff P).mp hP)
      obtain ⟨r', hr'1, hr'⟩ := (signedStabGroup_zeroState _).mp ((hH_iff P').mp hP')
      obtain ⟨d, hd⟩ := hφ p
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at hd
      have h1 : Uᴴ * P * U = Complex.I ^ ((c.val + d.val) % 4) • pauliW (φ p) := by
        rw [hc, Matrix.mul_smul, Matrix.smul_mul, hd, smul_smul, ← pow_add, I_pow_mod_four]
      have h2 : Uᴴ * P' * U = Complex.I ^ ((c'.val + d.val) % 4) • pauliW (φ p) := by
        rw [hc', Matrix.mul_smul, Matrix.smul_mul, hd, smul_smul, ← pow_add, I_pow_mod_four]
      have hr_eq : r = φ p := pauliW_eq_smul_iff 0 ⟨(c.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩ r (φ p) (by simpa [← hr] using h1)
      have hr'_eq : r' = φ p := pauliW_eq_smul_iff 0 ⟨(c'.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩ r' (φ p) (by simpa [← hr'] using h2)
      have hQeq : Uᴴ * P * U = Uᴴ * P' * U := by rw [hr, hr', hr_eq, hr'_eq]
      calc P = (U * Uᴴ) * P * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * P * U) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (Uᴴ * P' * U) * Uᴴ := by rw [hQeq]
        _ = (U * Uᴴ) * P' * (U * Uᴴ) := by simp [Matrix.mul_assoc]
        _ = P' := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    -- 1b. Cardinality of `signedStabGroup` = `2^n`
    have hHcard : (signedStabGroup (U *ᵥ zeroState n)).ncard = 2 ^ n := by
      have heq : signedStabGroup (U *ᵥ zeroState n) =
          (fun q : PBar n => U * pauliW q * Uᴴ) '' zClasses n := by
        ext P; constructor
        · intro hP
          obtain ⟨q, hq1, hq⟩ := (signedStabGroup_zeroState _).mp ((hH_iff P).mp hP)
          refine ⟨q, hq1, ?_⟩
          dsimp only; rw [← hq]
          calc U * (Uᴴ * P * U) * Uᴴ = (U * Uᴴ) * P * (U * Uᴴ) := by simp [Matrix.mul_assoc]
            _ = P := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        · rintro ⟨q, hq1, rfl⟩
          rw [hH_iff]
          have hrec : Uᴴ * (U * pauliW q * Uᴴ) * U = pauliW q := by
            calc Uᴴ * (U * pauliW q * Uᴴ) * U = (Uᴴ * U) * pauliW q * (Uᴴ * U) := by simp [Matrix.mul_assoc]
              _ = pauliW q := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
          rw [hrec]; exact (signedStabGroup_zeroState _).mpr ⟨q, hq1, rfl⟩
      have hmap_inj : Function.Injective (fun q : PBar n => U * pauliW q * Uᴴ) := by
        intro q₁ q₂ h; dsimp only at h
        apply pauliW_inj
        calc pauliW q₁ = (Uᴴ * U) * pauliW q₁ * (Uᴴ * U) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
          _ = Uᴴ * (U * pauliW q₁ * Uᴴ) * U := by simp [Matrix.mul_assoc]
          _ = Uᴴ * (U * pauliW q₂ * Uᴴ) * U := by rw [h]
          _ = (Uᴴ * U) * pauliW q₂ * (Uᴴ * U) := by simp [Matrix.mul_assoc]
          _ = pauliW q₂ := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [heq, Set.ncard_image_of_injective _ hmap_inj, zClasses_ncard]
    -- 1c. Cardinality of `pfStabGroup` = `2^n`
    have hGcard : (pfStabGroup (U *ᵥ zeroState n)).ncard = 2 ^ n := by
      have heq : pfStabGroup (U *ᵥ zeroState n) = φ.symm '' zClasses n := by
        rw [hG_eq]; ext p; simp only [Set.mem_setOf_eq, Set.mem_image]
        exact ⟨fun h => ⟨φ p, h, φ.symm_apply_apply p⟩, fun ⟨q, hq, hp⟩ => by rw [← hp, φ.apply_symm_apply]; exact hq⟩
      rw [heq, Set.ncard_image_of_injective _ φ.symm.injective, zClasses_ncard]
    -- 1d. `pfStabGroup` is a maximal commuting `AddSubgroup`
    have hφ_add : ∀ a b : PBar n, φ (a + b) = φ a + φ b := fun a b =>
      conjClass_unique (hφ (a + b)) (conjClass_add hUstar (hφ a) (hφ b))
    have hφ_zero : φ 0 = 0 := conjClass_unique (hφ 0) (conjClass_zero hUstar)
    have hφ_neg : ∀ a : PBar n, φ (-a) = -φ a := by
      intro a
      have hneg_self : ∀ x : PBar n, -x = x := fun x => Prod.ext
        (funext fun i => by rcases zmod2_eq_0_or_1 (x.1 i) with h | h <;> simp [h] <;> decide)
        (funext fun i => by rcases zmod2_eq_0_or_1 (x.2 i) with h | h <;> simp [h] <;> decide)
      have ha : -a = a := hneg_self a
      have hfa : -φ a = φ a := hneg_self (φ a)
      rw [ha, hfa]
    let Gs : AddSubgroup (PBar n) :=
      { carrier := pfStabGroup (U *ᵥ zeroState n)
        zero_mem' := by rw [hG_eq]; show (φ 0).1 = 0; rw [hφ_zero]; rfl
        add_mem' := fun {a b} ha hb => by
          rw [hG_eq] at ha hb ⊢; show (φ (a + b)).1 = 0
          rw [hφ_add]; change (φ a).1 + (φ b).1 = 0; rw [ha, hb, zero_add]
        neg_mem' := fun {a} ha => by
          rw [hG_eq] at ha ⊢; show (φ (-a)).1 = 0
          rw [hφ_neg]; change -(φ a).1 = 0; rw [ha, neg_zero] }
    have hcomm_iff : ∀ a b : PBar n, PauliCommute a b ↔ PauliCommute (φ a) (φ b) := by
      intro a b
      refine ⟨fun h => conjClass_commute hUstar (hφ a) (hφ b) h, fun h => ?_⟩
      have ha := conjClass_star hUstar (hφ a); rw [star_star] at ha
      have hb := conjClass_star hUstar (hφ b); rw [star_star] at hb
      exact conjClass_commute hU ha hb h
    have hmax_mem : ∀ q : PBar n, (∀ p ∈ pfStabGroup (U *ᵥ zeroState n), PauliCommute p q) →
        q ∈ pfStabGroup (U *ᵥ zeroState n) := by
      intro q hq
      rw [hG_eq]; show (φ q).1 = 0; ext i
      have hzi : φ.symm (zSingle i) ∈ pfStabGroup (U *ᵥ zeroState n) := by
        rw [hG_eq]; show (φ (φ.symm (zSingle i))).1 = 0; rw [φ.apply_symm_apply]; rfl
      have hc := (hcomm_iff _ q).mp (hq _ hzi)
      rw [φ.apply_symm_apply] at hc
      exact (pauliCommute_zSingle_iff i (φ q)).mp hc
    have hGs_max : IsMaxCommuting Gs := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb
        rw [hcomm_iff]
        have ha' : a ∈ {p : PBar n | φ p ∈ zClasses n} := hG_eq ▸ ha
        have hb' : b ∈ {p : PBar n | φ p ∈ zClasses n} := hG_eq ▸ hb
        exact zClasses_comm (φ a) ha' (φ b) hb'
      · intro G' hG' hle
        apply le_antisymm _ hle
        intro q hq
        exact hmax_mem q (fun p hp => hG' p (hle hp) q hq)
    exact ⟨hinj, hHcard, hGcard, ⟨Gs, hGs_max, rfl⟩, hmax_mem⟩
  · -- Part 2: Every maximal commuting subgroup `G` has order `2^n` and is Clifford-conjugate to `zClasses n`
    intro G hG
    let VG : Submodule (ZMod 2) (PBar n) :=
      { carrier := (G : Set (PBar n))
        zero_mem' := G.zero_mem
        add_mem' := fun ha hb => G.add_mem ha hb
        smul_mem' := fun c {x} hx => by
          rcases zmod2_eq_0_or_1 c with rfl | rfl
          · simpa using G.zero_mem
          · simpa using hx }
    let k : ℕ := Module.finrank (ZMod 2) VG
    let b : Module.Basis (Fin k) (ZMod 2) VG := Module.finBasis (ZMod 2) VG
    let p : Fin k → PBar n := fun i => (b i).1
    have hlin : LinearIndependent (ZMod 2) p := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 : (∑ i : Fin k, c i • b i) = 0 := by
        apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]; exact hc
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c h0
    have hcomm : ∀ i j : Fin k, PauliCommute (p i) (p j) := fun i j => hG.1 (p i) (b i).2 (p j) (b j).2
    obtain ⟨U, hU, σ, hσ, hconj⟩ := (lemma_2_4 n).2.1 k p hlin hcomm
    obtain ⟨φ, hφ⟩ := conjClass_bijective_fun hU
    have hφ_add : ∀ a b : PBar n, φ (a + b) = φ a + φ b := fun a b =>
      conjClass_unique (hφ (a + b)) (conjClass_add hU (hφ a) (hφ b))
    have hφ_zero : φ 0 = 0 := conjClass_unique (hφ 0) (conjClass_zero hU)
    have hφ_p : ∀ i : Fin k, φ (p i) = zSingle (σ i) := fun i => conjClass_unique (hφ (p i)) (hconj i)
    -- Every `x ∈ G` maps into `zClasses n`!
    have hsub : {q : PBar n | ∃ x ∈ G, ConjClass U x q} ⊆ zClasses n := by
      rintro q ⟨x, hxG, hxq⟩
      have hqeq : q = φ x := conjClass_unique hxq (hφ x)
      rw [hqeq]
      let c : Fin k → ZMod 2 := b.repr ⟨x, hxG⟩
      have hx_sum : x = ∑ i : Fin k, c i • p i := by
        have hrepr := b.sum_repr ⟨x, hxG⟩
        have hval := congrArg Subtype.val hrepr
        rw [AddSubmonoidClass.coe_finsetSum] at hval; exact hval.symm
      have hφ_sum : ∀ A : Finset (Fin k), (φ (∑ i ∈ A, c i • p i)).1 = 0 := by
        intro A; induction A using Finset.induction_on with
        | empty => simp [hφ_zero]
        | insert a A ha ihA =>
          rw [Finset.sum_insert ha, hφ_add]
          change (φ (c a • p a)).1 + (φ (∑ i ∈ A, c i • p i)).1 = 0
          rw [ihA, add_zero]
          rcases zmod2_eq_0_or_1 (c a) with h0 | h1
          · simp [h0, hφ_zero]
          · rw [h1, one_smul, hφ_p a]; rfl
      rw [hx_sum]; exact hφ_sum Finset.univ
    -- Conversely, `φ.symm '' zClasses n` is a commuting subgroup containing `G`, so by maximality it equals `G`!
    let G' : AddSubgroup (PBar n) :=
      { carrier := {x : PBar n | φ x ∈ zClasses n}
        zero_mem' := by show (φ 0).1 = 0; rw [hφ_zero]; rfl
        add_mem' := fun {a b} ha hb => by
          show (φ (a + b)).1 = 0; rw [hφ_add]
          change (φ a).1 + (φ b).1 = 0; rw [ha, hb, zero_add]
        neg_mem' := fun {a} ha => by
          have hna : -a = a := Prod.ext
            (funext fun i => by rcases zmod2_eq_0_or_1 (a.1 i) with h | h <;> simp [h] <;> decide)
            (funext fun i => by rcases zmod2_eq_0_or_1 (a.2 i) with h | h <;> simp [h] <;> decide)
          rwa [hna] }
    have hG'_comm : IsCommutingSubgroup G' := by
      intro a ha b hb
      have hUstar := isCliffordUnitary_star hU
      have ha' := conjClass_star hU (hφ a)
      have hb' := conjClass_star hU (hφ b)
      exact conjClass_commute hUstar ha' hb' (zClasses_comm (φ a) ha (φ b) hb)
    have hle : G ≤ G' := fun x hx => hsub ⟨x, hx, hφ x⟩
    have hGeq : G' = G := hG.2 G' hG'_comm hle
    have himg : {q : PBar n | ∃ x ∈ G, ConjClass U x q} = zClasses n := by
      apply Set.Subset.antisymm hsub
      intro q hq
      have hxG' : φ.symm q ∈ G' := by show (φ (φ.symm q)).1 = 0; rw [φ.apply_symm_apply]; exact hq
      have hxG : φ.symm q ∈ G := hGeq ▸ hxG'
      exact ⟨φ.symm q, hxG, by simpa [φ.apply_symm_apply] using hφ (φ.symm q)⟩
    have hcard : (G : Set (PBar n)).ncard = 2 ^ n := by
      have h1 : (G : Set (PBar n)) = φ.symm '' zClasses n := by
        rw [← hGeq]; ext x; simp only [G', AddSubgroup.mem_mk, Set.mem_setOf_eq, Set.mem_image]
        exact ⟨fun h => ⟨φ x, h, φ.symm_apply_apply x⟩, fun ⟨q, hq, hx⟩ => by rw [← hx]; show φ (φ.symm q) ∈ zClasses n; rw [φ.apply_symm_apply]; exact hq⟩
      rw [h1, Set.ncard_image_of_injective _ φ.symm.injective, zClasses_ncard]
    exact ⟨hcard, U, hU, himg⟩

end StabExtentRank

theorem solution (n : ℕ) :
    (∀ s : StabilizerRank.QState n, StabilizerRank.IsStabilizerState s →
      (∀ P ∈ StabExtentRank.signedStabGroup s, ∀ P' ∈ StabExtentRank.signedStabGroup s,
          ∀ p : StabExtentRank.PBar n, StabExtentRank.InClass P p → StabExtentRank.InClass P' p → P = P') ∧
      (StabExtentRank.signedStabGroup s).ncard = 2 ^ n ∧ (StabExtentRank.pfStabGroup s).ncard = 2 ^ n ∧
      (∃ G : AddSubgroup (StabExtentRank.PBar n),
          StabExtentRank.IsMaxCommuting G ∧ (G : Set (StabExtentRank.PBar n)) = StabExtentRank.pfStabGroup s) ∧
      (∀ q : StabExtentRank.PBar n,
          (∀ p ∈ StabExtentRank.pfStabGroup s, StabExtentRank.PauliCommute p q) →
          q ∈ StabExtentRank.pfStabGroup s)) ∧
    (∀ G : AddSubgroup (StabExtentRank.PBar n), StabExtentRank.IsMaxCommuting G →
      (G : Set (StabExtentRank.PBar n)).ncard = 2 ^ n ∧
      ∃ U : StabExtentRank.Op n, StabilizerRank.IsCliffordUnitary U ∧
        {q : StabExtentRank.PBar n | ∃ p ∈ G, StabExtentRank.ConjClass U p q} =
          StabExtentRank.zClasses n) :=
  StabExtentRank.lemma_2_7 n

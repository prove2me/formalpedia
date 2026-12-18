-- Prove2me | solution 1 for GongMSD.construction_4_21
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:57:56.889199+00:00
-- url     : https://prove2.me/submissions/2ea56a25-9a1b-4452-87c3-8d88633da35a

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C421

abbrev F4 := BinField 2

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

theorem two4 : (2 : F4) = 0 := by
  have h11 : (1 : F4) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

/-! ### A computable model of `F_4`: `0, 1, 2 = ω, 3 = ω + 1 = ω²` -/

def madd4 (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

def mmul4 (a b : Fin 4) : Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]] a b

def emb4 (ω : F4) : Fin 4 → F4 := ![0, 1, ω, ω + 1]

theorem emb_add (ω : F4) (a b : Fin 4) : emb4 ω (madd4 a b) = emb4 ω a + emb4 ω b := by
  have h2 := two4
  fin_cases a <;> fin_cases b <;> simp [madd4, emb4] <;> grind

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem emb_mul (a b : Fin 4) : emb4 ω (mmul4 a b) = emb4 ω a * emb4 ω b := by
  have h2 := two4
  fin_cases a <;> fin_cases b <;> simp [mmul4, emb4] <;> grind

theorem emb_inj : Function.Injective (emb4 ω) := by
  have h2 := two4
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb4] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb4 ω) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj ω hω, by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num⟩

end

/-! ### The trace `F_4 → F_2` -/

theorem trace_formula4 (x : F4) : algebraMap (ZMod 2) F4 (tr x) = x + x ^ 2 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (2:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

theorem tr4_add (x y : F4) : tr (x + y) = tr x + tr y := by
  unfold tr; exact map_add _ x y

theorem tr4_smul (c : ZMod 2) (x : F4) : tr (algebraMap (ZMod 2) F4 c * x) = c * tr x := by
  unfold tr; rw [← Algebra.smul_def, map_smul, smul_eq_mul]

def trM4 (m : Fin 4) : Fin 4 := madd4 m (mmul4 m m)

theorem tr_emb (ω : F4) (hω : ω ^ 2 = ω + 1) (m : Fin 4) :
    tr (emb4 ω m) = if trM4 m = 1 then 1 else 0 := by
  apply (algebraMap (ZMod 2) F4).injective
  rw [trace_formula4]
  have : emb4 ω (trM4 m) = emb4 ω m + emb4 ω m ^ 2 := by
    rw [trM4, emb_add, emb_mul ω hω]; ring
  rw [← this]
  have h01 : ∀ m : Fin 4, trM4 m = 0 ∨ trM4 m = 1 := by decide
  rcases h01 m with h | h
  · rw [h, if_neg (by decide)]; simp [emb4]
  · rw [h, if_pos rfl]; simp [emb4]

/-- the trace of a product of three `F_4` elements in the basis `(ω, ω²)` -/
theorem trace3 (ω : F4) (hω : ω ^ 2 = ω + 1) (b c d : Fin 2 → ZMod 2) :
    tr (bitsVal ![ω, ω ^ 2] b * bitsVal ![ω, ω ^ 2] c * bitsVal ![ω, ω ^ 2] d) =
      b 1 * c 0 * d 0 + b 1 * c 0 * d 1 + b 1 * c 1 * d 0 + b 0 * c 0 * d 1 + b 0 * c 1 * d 0 +
        b 0 * c 1 * d 1 := by
  have h2 := two4
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω + 1) * hω + ω * h2
  have hexp : bitsVal ![ω, ω ^ 2] b * bitsVal ![ω, ω ^ 2] c * bitsVal ![ω, ω ^ 2] d =
      algebraMap (ZMod 2) F4 (b 0 * c 0 * d 0 + b 1 * c 1 * d 1) * 1 +
      algebraMap (ZMod 2) F4 (b 0 * c 0 * d 1 + b 0 * c 1 * d 0 + b 1 * c 0 * d 0) * ω +
      algebraMap (ZMod 2) F4 (b 0 * c 1 * d 1 + b 1 * c 0 * d 1 + b 1 * c 1 * d 0) * ω ^ 2 := by
    simp only [bitsVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, map_add, map_mul]
    set B0 := algebraMap (ZMod 2) F4 (b 0)
    set B1 := algebraMap (ZMod 2) F4 (b 1)
    set C0 := algebraMap (ZMod 2) F4 (c 0)
    set C1 := algebraMap (ZMod 2) F4 (c 1)
    set D0 := algebraMap (ZMod 2) F4 (d 0)
    set D1 := algebraMap (ZMod 2) F4 (d 1)
    linear_combination (B0 * C0 * D0 + (B0 * C0 * D1 + B0 * C1 * D0 + B1 * C0 * D0) * ω +
      (B0 * C1 * D1 + B1 * C0 * D1 + B1 * C1 * D0) * ω ^ 2 + B1 * C1 * D1 * (ω ^ 3 + 1)) * hω3
  have t1 : tr (1 : F4) = 0 := by
    apply (algebraMap (ZMod 2) F4).injective
    rw [trace_formula4, map_zero]; linear_combination h2
  have tω : tr ω = 1 := by
    apply (algebraMap (ZMod 2) F4).injective
    rw [trace_formula4, map_one]; linear_combination hω + ω * h2
  have tω2 : tr (ω ^ 2) = 1 := by
    apply (algebraMap (ZMod 2) F4).injective
    rw [trace_formula4, map_one]
    linear_combination hω + ω * h2 + ω * hω3
  rw [hexp, tr4_add, tr4_add, tr4_smul, tr4_smul, tr4_smul, t1, tω, tω2]
  ring

/-! ### Clifford equivalence with `TOF#` -/

abbrev Q5 := QBits (Fin 5)

def permM (B : Q5 → Q5) : QOp (Fin 5) := Matrix.of fun y x => if y = B x then 1 else 0

def Amap (x : Q5) : Q5 := ![x 1, x 3 + x 4, x 0, x 2, x 3]

def Ainv (y : Q5) : Q5 := ![y 2, y 0, y 3, y 4, y 1 + y 4]

theorem A_left : ∀ x, Ainv (Amap x) = x := by decide

theorem A_right : ∀ y, Amap (Ainv y) = y := by decide

theorem Amap_add (x y : Q5) : Amap (x + y) = Amap x + Amap y := by
  funext i; fin_cases i <;> simp [Amap] <;> ring

theorem Ainv_add (x y : Q5) : Ainv (x + y) = Ainv x + Ainv y := by
  funext i; fin_cases i <;> simp [Ainv] <;> ring

theorem XZ_apply (a b x y : Q5) :
    (pauliX a * pauliZ b) x y = if x = y + a then sgn (∑ i, b i * y i) else 0 := by
  rw [Matrix.mul_apply]
  simp only [pauliX, pauliZ, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · simp only [if_pos rfl]
    split_ifs <;> simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ y) h

section
variable (B Binv : Q5 → Q5) (h1 : ∀ x, Binv (B x) = x) (h2 : ∀ y, B (Binv y) = y)
include h1 h2

theorem left_perm (N : QOp (Fin 5)) (u y : Q5) : (permM B * N) u y = N (Binv u) y := by
  rw [Matrix.mul_apply]
  have e : ∀ x, (permM B u x * N x y) = if x = Binv u then N x y else 0 := by
    intro x
    simp only [permM, Matrix.of_apply]
    by_cases hx : x = Binv u
    · rw [if_pos (by rw [hx, h2]), if_pos hx, one_mul]
    · rw [if_neg (fun h => hx (by rw [h, h1])), if_neg hx, zero_mul]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_star_perm (N : QOp (Fin 5)) (u v : Q5) : (N * star (permM B)) u v = N u (Binv v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * star (permM B) y v = if y = Binv v then N u y else 0 := by
    intro y
    simp only [Matrix.star_apply, permM, Matrix.of_apply]
    by_cases hy : y = Binv v
    · rw [if_pos (by rw [hy, h2]), if_pos hy, star_one, mul_one]
    · rw [if_neg (fun h => hy (by rw [h, h1])), if_neg hy, star_zero, mul_zero]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_perm (N : QOp (Fin 5)) (u v : Q5) : (N * permM B) u v = N u (B v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * permM B y v = if y = B v then N u y else 0 := by
    intro y
    simp only [permM, Matrix.of_apply]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_clifford (hadd : ∀ x y, B (x + y) = B x + B y)
    (hb : ∀ b : Q5, ∃ b' : Q5, ∀ v, ∑ i, b' i * v i = ∑ i, b i * Binv v i) :
    IsClifford (permM B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext u v
    rw [left_perm B Binv h1 h2, Matrix.star_apply]
    simp only [permM, Matrix.of_apply, h2, Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  · rintro P ⟨c, hc, a, b, rfl⟩
    obtain ⟨b', hb'⟩ := hb b
    refine ⟨c, hc, B a, b', ?_⟩
    have key : permM B * (pauliX a * pauliZ b) * star (permM B) = pauliX (B a) * pauliZ b' := by
      ext u v
      rw [right_star_perm B Binv h1 h2, left_perm B Binv h1 h2, XZ_apply, XZ_apply, hb' v]
      have : Binv u = Binv v + a ↔ u = v + B a := by
        constructor
        · intro h; rw [← h2 u, h, hadd, h2]
        · intro h; rw [h, ← h2 v, ← hadd, h1, h1]
      simp only [this]
    rw [Matrix.mul_smul, Matrix.smul_mul, key]

end

theorem cliffA : IsClifford (permM Amap) :=
  perm_clifford Amap Ainv A_left A_right Amap_add (fun b => ⟨![b 1, b 4, b 0, b 2, b 3 + b 4], fun v => by
    simp [Fin.sum_univ_five, Ainv]; ring⟩)

theorem cliffAinv : IsClifford (permM Ainv) :=
  perm_clifford Ainv Amap A_right A_left Ainv_add (fun b => ⟨![b 2, b 0, b 3, b 1 + b 4, b 1], fun v => by
    simp [Fin.sum_univ_five, Amap]; ring⟩)

theorem rootPhase_two_lift (b : ZMod 2) : rootPhase 4 (2 * liftBit 4 b) = sgn b := by
  rcases zmod2_cases b with rfl | rfl
  · simp [rootPhase, liftBit, sgn]
  · have hv : ((2 * liftBit 4 (1 : ZMod 2) : ZMod 4)).val = 2 := by decide
    rw [rootPhase, hv]
    have : (2 * ↑Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)) = ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    simp only [sgn, show ZMod.val (1 : ZMod 2) = 1 from rfl, pow_one]

theorem equiv_tof (f : Q5 → ZMod 2) (hf : ∀ x, f x = x 0 * x 1 * x 3 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3) :
    CliffordEquivalent (phaseGate 4 fun x => 2 * liftBit 4 (f x)) tofSharp := by
  refine ⟨permM Ainv, permM Amap, cliffAinv, cliffA, ?_⟩
  ext x x'
  rw [right_perm Amap Ainv A_left A_right, left_perm Ainv Amap A_right A_left]
  simp only [phaseGate, diagGate, tofSharp, signGate, Matrix.diagonal_apply, rootPhase_two_lift]
  have hinj : Amap x = Amap x' ↔ x = x' := ⟨fun h => by rw [← A_left x, h, A_left], fun h => by rw [h]⟩
  simp only [hinj]
  split_ifs with h
  · congr 1
    rw [hf]
    simp only [Amap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rfl




/-! ### The 16 points of `F_4²` -/

def pt (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)

theorem pt_bij : Function.Bijective pt := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  decide

def kP (ω : F4) (k : Fin 16) : F4 × F4 := (emb4 ω (pt k).1, emb4 ω (pt k).2)

theorem kP_bij (ω : F4) (hω : ω ^ 2 = ω + 1) : Function.Bijective (kP ω) := by
  have hb : Function.Bijective (Prod.map (emb4 ω) (emb4 ω)) :=
    ⟨Prod.map_injective.mpr ⟨emb_inj ω hω, emb_inj ω hω⟩,
      Prod.map_surjective.mpr ⟨(emb_bij ω hω).2, (emb_bij ω hω).2⟩⟩
  exact hb.comp pt_bij

/-- the rows `xy, x², y², x, y, 1` on the model points -/
def GM (a : Fin 6) (k : Fin 16) : Fin 4 :=
  ![mmul4 (pt k).1 (pt k).2, mmul4 (pt k).1 (pt k).1, mmul4 (pt k).2 (pt k).2, (pt k).1, (pt k).2, 1] a

theorem mat421_kP (ω : F4) (hω : ω ^ 2 = ω + 1) (a : Fin 6) (k : Fin 16) :
    mat421 a (kP ω k) = emb4 ω (GM a k) := by
  fin_cases a
  · simp [mat421, GM, kP, emb_mul ω hω]
  · simp [mat421, GM, kP, emb_mul ω hω, pow_two]
  · simp [mat421, GM, kP, emb_mul ω hω, pow_two]
  · simp [mat421, GM, kP]
  · simp [mat421, GM, kP]
  · simp [mat421, GM, emb4]

def msum16 (f : Fin 16 → Fin 4) : Fin 4 := (List.finRange 16).foldr (fun i acc => madd4 (f i) acc) 0

theorem emb_foldr (ω : F4) (f : Fin 16 → Fin 4) (l : List (Fin 16)) :
    emb4 ω (l.foldr (fun i acc => madd4 (f i) acc) 0) = (l.map fun i => emb4 ω (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msum16 (ω : F4) (f : Fin 16 → Fin 4) : emb4 ω (msum16 f) = ∑ i, emb4 ω (f i) := by
  rw [msum16, emb_foldr, Fin.sum_univ_def]

/-! ### Full rank -/

def Dm : Fin 6 → Fin 16 → Fin 4 :=
  ![![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 100000 in
theorem dual_model : ∀ a b : Fin 6,
    msum16 (fun k => mmul4 (GM b k) (Dm a k)) = if b = a then 1 else 0 := by
  decide +kernel

theorem xgen (ω : F4) (hω : ω ^ 2 = ω + 1) : IsXGenerator (mat421 (F := F4)) 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hpt : ∀ k : Fin 16, ∑ b, g b * emb4 ω (GM b k) = 0 := by
    intro k
    have := congrFun hg (kP ω k)
    simpa [Finset.sum_apply, mat421_kP ω hω] using this
  have : ∑ k : Fin 16, (∑ b, g b * emb4 ω (GM b k)) * emb4 ω (Dm a k) = 0 := by simp [hpt]
  rw [← this]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ k : Fin 16, g b * emb4 ω (GM b k) * emb4 ω (Dm a k) =
      g b * emb4 ω (if b = a then 1 else 0) := by
    intro b
    rw [← dual_model a b, emb_msum16, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [emb_mul ω hω]; ring
  simp only [e]
  have e2 : ∀ b : Fin 6, g b * emb4 ω (if b = a then 1 else 0) = if b = a then g b else 0 := by
    intro b; split_ifs <;> simp [emb4]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### Z-distance -/

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

theorem two_supp {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F] (i0 : ι) (v : ι → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : ι, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  classical
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨i0, i0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

set_option maxRecDepth 100000 in
theorem indep_model : ∀ i i' : Fin 16, i ≠ i' → ∀ a b : Fin 4,
    madd4 a b = 0 → madd4 (mmul4 a (pt i).1) (mmul4 b (pt i').1) = 0 →
      madd4 (mmul4 a (pt i).2) (mmul4 b (pt i').2) = 0 → a = 0 ∧ b = 0 := by
  decide +kernel

theorem stab_rows (ω : F4) (u : F4 × F4) :
    mat421 (F := F4) 3 u = u.1 ∧ mat421 (F := F4) 4 u = u.2 ∧ mat421 (F := F4) 5 u = 1 := by
  simp [mat421]

theorem low (ω : F4) (hω : ω ^ 2 = ω + 1) (v : F4 × F4 → F4)
    (hS : IsOrthTo v (stabSpace (mat421 (F := F4)) 3))
    (hL : ¬ IsOrthTo v (rowSpace (mat421 (F := F4)))) : 3 ≤ hammingNorm v := by
  have hrow : ∀ a : Fin 6, 3 ≤ a.val → ∑ u, v u * mat421 a u = 0 := by
    intro a ha
    have := hS (mat421 a) (Submodule.subset_span ⟨a, ha, rfl⟩)
    simpa [dotProduct] using this
  have h3 := hrow 3 (by decide)
  have h4 := hrow 4 (by decide)
  have h5 := hrow 5 (by decide)
  simp only [mat421, Matrix.cons_val, mul_one] at h3 h4 h5
  by_contra hlt
  push Not at hlt
  obtain ⟨p, q, hpq⟩ := two_supp (kP ω 0) v (by omega)
  obtain ⟨i, rfl⟩ := (kP_bij ω hω).2 p
  obtain ⟨i', rfl⟩ := (kP_bij ω hω).2 q
  obtain ⟨a, ha⟩ := (emb_bij ω hω).2 (v (kP ω i))
  obtain ⟨b, hb⟩ := (emb_bij ω hω).2 (v (kP ω i'))
  have hv0 : v = 0 := by
    by_cases hii : i = i'
    · subst hii
      have hz : a = 0 := by
        have := h5
        rw [Fintype.sum_eq_single (kP ω i) (fun u hu => hpq u hu hu)] at this
        apply emb_inj ω hω; rw [ha, this]; rfl
      funext u
      by_cases hu : u = kP ω i
      · rw [hu, ← ha, hz]; rfl
      · exact hpq u hu hu
    · have hne : kP ω i ≠ kP ω i' := fun h => hii ((kP_bij ω hω).1 h)
      have s5 := h5
      have s3 := h3
      have s4 := h4
      rw [Fintype.sum_eq_add (kP ω i) (kP ω i') hne (fun u hu => hpq u hu.1 hu.2)] at s5
      rw [Fintype.sum_eq_add (kP ω i) (kP ω i') hne
        (fun u hu => by rw [hpq u hu.1 hu.2, zero_mul])] at s3 s4
      have e5 : madd4 a b = 0 := by
        apply emb_inj ω hω; rw [emb_add, ha, hb, s5]; rfl
      have e3 : madd4 (mmul4 a (pt i).1) (mmul4 b (pt i').1) = 0 := by
        apply emb_inj ω hω; rw [emb_add, emb_mul ω hω, emb_mul ω hω, ha, hb]; exact s3
      have e4 : madd4 (mmul4 a (pt i).2) (mmul4 b (pt i').2) = 0 := by
        apply emb_inj ω hω; rw [emb_add, emb_mul ω hω, emb_mul ω hω, ha, hb]; exact s4
      obtain ⟨h1, h2⟩ := indep_model i i' hii a b e5 e3 e4
      funext u
      by_cases hu : u = kP ω i
      · rw [hu, ← ha, h1]; rfl
      · by_cases hu' : u = kP ω i'
        · rw [hu', ← hb, h2]; rfl
        · exact hpq u hu hu'
  apply hL
  rw [hv0]; intro w _; simp

def cmw (i : Fin 16) : Fin 4 := if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 2 else 0

set_option maxRecDepth 100000 in
theorem witness_model : ∀ a : Fin 6,
    msum16 (fun i => mmul4 (cmw i) (GM a i)) = ![0, 0, 2, 0, 0, 0] a := by
  decide +kernel

theorem zdist (ω : F4) (hω : ω ^ 2 = ω + 1) : zDistance (mat421 (F := F4)) 3 = 3 := by
  unfold zDistance
  let e := Equiv.ofBijective _ (kP_bij ω hω)
  let v0 : F4 × F4 → F4 := fun u => emb4 ω (cmw (e.symm u))
  have hdot : ∀ a : Fin 6, v0 ⬝ᵥ mat421 a = emb4 ω (![0, 0, 2, 0, 0, 0] a) := by
    intro a
    unfold dotProduct
    rw [← (kP_bij ω hω).sum_comp (fun u => v0 u * mat421 a u)]
    have hs : ∀ i, e.symm (kP ω i) = i := fun i => e.symm_apply_apply i
    simp only [v0, hs, mat421_kP ω hω, ← emb_mul ω hω]
    rw [← emb_msum16, witness_model]
  refine zdist_eq _ _ 3 (low ω hω) v0 ?_ ?_ ?_
  · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
    rw [hdot]
    fin_cases a <;> simp at ha ⊢ <;> rfl
  · intro h
    have := h (mat421 2) (Submodule.subset_span ⟨2, rfl⟩)
    rw [hdot] at this
    exact absurd (emb_inj ω hω (this.trans rfl : emb4 ω 2 = emb4 ω 0)) (by decide)
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun u => v0 u ≠ 0) ⊆
        ({0, 1, 2} : Finset (Fin 16)).image (kP ω) := by
      intro u hu
      have hu' : v0 u ≠ 0 := by simpa using hu
      rw [Finset.mem_image]
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      by_contra hc
      apply hu'
      simp only [v0]
      have hcm : cmw (e.symm u) = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [cmw, hc.1, hc.2.1, hc.2.2]
      rw [hcm]; rfl
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    decide

/-! ### The transversal `CS` exponent -/

def zM (b0 b1 : ZMod 2) : Fin 4 := madd4 (if b0 = 1 then 2 else 0) (if b1 = 1 then 3 else 0)

theorem bitsVal_emb (ω : F4) (hω : ω ^ 2 = ω + 1) (b : Fin 2 → ZMod 2) :
    bitsVal ![ω, ω ^ 2] b = emb4 ω (zM (b 0) (b 1)) := by
  have h2 := two4
  simp only [bitsVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rcases zmod2_cases (b 0) with h0 | h0 <;> rcases zmod2_cases (b 1) with h1 | h1 <;>
    simp [h0, h1, zM, madd4, emb4]
  · exact hω
  · linear_combination hω + ω * h2

/-- the logical (rows `0,1,2`) and stabilizer (rows `3,4,5`) parts of the codeword, from six bits -/
def cwL6 (b : Fin 6 → ZMod 2) (k : Fin 16) : Fin 4 :=
  madd4 (madd4 (mmul4 (zM (b 0) (b 1)) (GM 0 k)) (mmul4 (zM (b 2) (b 3)) (GM 1 k)))
    (mmul4 (zM (b 4) (b 5)) (GM 2 k))

def cwS6 (b : Fin 6 → ZMod 2) (k : Fin 16) : Fin 4 :=
  madd4 (madd4 (mmul4 (zM (b 0) (b 1)) (GM 3 k)) (mmul4 (zM (b 2) (b 3)) (GM 4 k)))
    (mmul4 (zM (b 4) (b 5)) (GM 5 k))

def bl (w : Fin 6 × Fin 2 → ZMod 2) : Fin 6 → ZMod 2 := ![w (0, 0), w (0, 1), w (1, 0), w (1, 1), w (2, 0), w (2, 1)]

def bs (w : Fin 6 × Fin 2 → ZMod 2) : Fin 6 → ZMod 2 := ![w (3, 0), w (3, 1), w (4, 0), w (4, 1), w (5, 0), w (5, 1)]

theorem codeword_kP (ω : F4) (hω : ω ^ 2 = ω + 1) (w : Fin 6 × Fin 2 → ZMod 2) (k : Fin 16) :
    codeword (mat421 (F := F4)) (fun a => bitsVal ![ω, ω ^ 2] fun j => w (a, j)) (kP ω k) =
      emb4 ω (madd4 (cwL6 (bl w) k) (cwS6 (bs w) k)) := by
  unfold codeword
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six, mat421_kP ω hω,
    bitsVal_emb ω hω]
  simp only [cwL6, cwS6, bl, bs, emb_add, emb_mul ω hω]
  have h5 : ∀ (a b c d e f : ZMod 2), (![a, b, c, d, e, f] : Fin 6 → ZMod 2) 5 = f :=
    fun _ _ _ _ _ _ => rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, h5]
  ring

theorem h_sd (ω : F4) (hω : ω ^ 2 = ω + 1) (m : Fin 4) :
    liftBit 4 (sdCoords ![ω, ω ^ 2] (emb4 ω m) 0) * liftBit 4 (sdCoords ![ω, ω ^ 2] (emb4 ω m) 1) =
      if m = 1 then 1 else 0 := by
  have e0 : emb4 ω m * ω = emb4 ω (mmul4 m 2) := by rw [emb_mul ω hω]; rfl
  have e1 : emb4 ω m * ω ^ 2 = emb4 ω (mmul4 m 3) := by rw [emb_mul ω hω, hω]; rfl
  simp only [sdCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [e0, e1, tr_emb ω hω, tr_emb ω hω]
  clear e0 e1
  revert m; unfold liftBit; decide

theorem cs_eq (ω : F4) (hω : ω ^ 2 = ω + 1) (w : Fin 6 × Fin 2 → ZMod 2) :
    csExponent ω (mat421 (F := F4)) w =
      ∑ k : Fin 16, (if madd4 (cwL6 (bl w) k) (cwS6 (bs w) k) = 1 then (1 : ZMod 4) else 0) := by
  unfold csExponent binExponent
  rw [← (kP_bij ω hω).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only []
  rw [codeword_kP ω hω, h_sd ω hω]

/-! ### Packed tables and the finite check -/

def TL : Fin 16 → ℕ :=
  ![0, 113427455693131596157818846178852208640, 340282366894529075952470913541252055040, 226854911254216254816459455134842224640, 114311863376892155753385955372046461440, 160600483590183162835229649482346386040, 72592394721118060903388477790672336540, 36812823069996710979977899381593165540, 339837553475045374992658174356667127040, 72295529190662152570165797491769264540, 303984603805085567001367721960010592740, 60441090261711639137984780978464370040, 226415276583576504498053432645103517440, 37074595676146739289153694457595501540, 60908086772869528263078321825505970040, 207877685804920800994505489720978006940]

def TS : Fin 16 → ℕ :=
  ![113427455693131596157818846178852208640, 887869267406523378375043359552023040, 338956593695691730015051993763236151040, 227292801716859459358405418981440247040, 60049829484599080327526092247020370040, 160600483590183162835229649482346386040, 180073117939453171197174788647019186040, 279841276682347883412989602246272626040, 268222571541283759132757765397510134940, 207641975273120917734732061283243472540, 132404681129889874579880017527325680540, 72295529190662152570165797491769264540, 236195995816164249634582113038411031780, 303469543866786901408844824956920090340, 37074595676146739289153694457595501540, 103824614169955207002916307450668691940]

def tabL (k : Fin 16) (m : Fin 64) : Fin 4 := ⟨(TL k / 4 ^ m.val) % 4, Nat.mod_lt _ (by norm_num)⟩

def tabS (k : Fin 16) (m : Fin 64) : Fin 4 := ⟨(TS k / 4 ^ m.val) % 4, Nat.mod_lt _ (by norm_num)⟩

def enc6 (b : Fin 6 → ZMod 2) : Fin 64 :=
  ⟨(b 0).val + 2 * (b 1).val + 4 * (b 2).val + 8 * (b 3).val + 16 * (b 4).val + 32 * (b 5).val, by
    have h : ∀ x : ZMod 2, x.val ≤ 1 := by decide
    have := h (b 0); have := h (b 1); have := h (b 2); have := h (b 3); have := h (b 4); have := h (b 5)
    omega⟩

def bits6 (m : Fin 64) : Fin 6 → ZMod 2 := fun i => if m.val.testBit i.val then 1 else 0

set_option maxRecDepth 100000 in
theorem bits_enc : ∀ b : Fin 6 → ZMod 2, bits6 (enc6 b) = b := by decide +kernel

set_option maxRecDepth 100000 in
theorem tabL_eq : ∀ (b : Fin 6 → ZMod 2) (k : Fin 16), tabL k (enc6 b) = cwL6 b k := by decide +kernel

set_option maxRecDepth 100000 in
theorem tabS_eq : ∀ (b : Fin 6 → ZMod 2) (k : Fin 16), tabS k (enc6 b) = cwS6 b k := by decide +kernel

def cubic6 (b : Fin 6 → ZMod 2) : ZMod 2 :=
  b 1 * b 2 * b 4 + b 1 * b 2 * b 5 + b 1 * b 3 * b 4 + b 0 * b 2 * b 5 + b 0 * b 3 * b 4 + b 0 * b 3 * b 5

set_option maxRecDepth 100000 in
theorem brute : ∀ ml ms : Fin 64,
    (∑ k : Fin 16, (if madd4 (tabL k ml) (tabS k ms) = 1 then (1 : ZMod 4) else 0)) -
        (liftBit 4 (bits6 ml 0) * liftBit 4 (bits6 ml 1) + 2 * liftBit 4 (cubic6 (bits6 ml))) =
      3 * liftBit 4 (bits6 ml 0) + 3 * liftBit 4 (bits6 ml 1) := by
  unfold liftBit; decide +kernel

theorem ext_e (x : Fin 5 → ZMod 2) (t : Fin 5) :
    extendBits ![((0 : Fin 6), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] x
      (![((0 : Fin 6), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] t) = x t := by
  have hinj : Function.Injective ![((0 : Fin 6), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] := by
    decide
  unfold extendBits
  rw [dif_pos ⟨t, rfl⟩]
  congr 1
  exact hinj (Classical.choose_spec
    (⟨t, rfl⟩ : ∃ s, ![((0 : Fin 6), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] s =
      ![((0 : Fin 6), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] t))

theorem ext_00 (x : Fin 5 → ZMod 2) :
    extendBits ![((0 : Fin 6), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] x (0, 0) = 0 := by
  unfold extendBits
  rw [dif_neg]
  decide

end A19C421

open A19C421 in
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    let z : (Fin 6 × Fin 2 → ZMod 2) → Fin 3 → BinField 2 := fun w t =>
      bitsVal ![ω, ω ^ 2] fun j => w (⟨t.val, by omega⟩, j)
    let L : (Fin 6 × Fin 2 → ZMod 2) → ZMod 4 := fun w =>
      liftBit 4 (w (0, 0)) * liftBit 4 (w (0, 1)) + 2 * liftBit 4 (tr (z w 0 * z w 1 * z w 2))
    IsXGenerator (mat421 (F := BinField 2)) 3 ∧ zDistance (mat421 (F := BinField 2)) 3 = 3 ∧
      ImplementsUpToClifford 4 (csExponent ω (mat421 (F := BinField 2))) L ∧
      CliffordEquivalent
        (phaseGate 4 fun x : Fin 5 → ZMod 2 =>
          L (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x))
        tofSharp := by
  intro z L
  have htr : ∀ w, tr (z w 0 * z w 1 * z w 2) = cubic6 (bl w) := by
    intro w
    simp only [z]
    rw [trace3 ω hω]
    rfl
  refine ⟨xgen ω hω, zdist ω hω, ?_, ?_⟩
  · refine ⟨0, fun j => if j ∈ ({(0, 0), (0, 1)} : Finset (Fin 6 × Fin 2)) then 3 else 0,
      fun _ _ => 0, fun w => ?_⟩
    show csExponent ω mat421 w -
      (liftBit 4 (w (0, 0)) * liftBit 4 (w (0, 1)) + 2 * liftBit 4 (tr (z w 0 * z w 1 * z w 2))) = _
    rw [htr, cs_eq ω hω w]
    have hb := brute (enc6 (bl w)) (enc6 (bs w))
    rw [bits_enc] at hb
    simp only [tabL_eq, tabS_eq] at hb
    rw [show liftBit 4 (w (0, 0)) * liftBit 4 (w (0, 1)) = liftBit 4 (bl w 0) * liftBit 4 (bl w 1) from rfl]
    rw [hb]
    simp only [ite_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair (by decide)]
    have e44 : ((4 / 4 : ℕ) : ZMod 4) = 1 := by decide
    rw [e44, one_mul]
    rfl
  · have key : (fun x : Fin 5 → ZMod 2 => L (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x)) =
        fun x => 2 * liftBit 4 (x 0 * x 1 * x 3 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3) := by
      funext x
      show liftBit 4 (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x (0, 0)) *
          liftBit 4 (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x (0, 1)) +
          2 * liftBit 4 (tr (z (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x) 0 *
            z (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x) 1 *
            z (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x) 2)) = _
      rw [htr, ext_00]
      have e0 := ext_e x 0
      have e1 := ext_e x 1
      have e2 := ext_e x 2
      have e3 := ext_e x 3
      have e4 := ext_e x 4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3 e4
      have h5 : ∀ (a b c d e f : ZMod 2), (![a, b, c, d, e, f] : Fin 6 → ZMod 2) 5 = f :=
        fun _ _ _ _ _ _ => rfl
      simp only [cubic6, bl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, h5, Matrix.head_cons,
        Matrix.tail_cons, ext_00, e0, e1, e2, e3, e4]
      have : liftBit 4 (0 : ZMod 2) = 0 := by unfold liftBit; decide
      rw [this, zero_mul, zero_add]
      congr 2
      ring
    rw [key]
    exact equiv_tof _ (fun x => rfl)

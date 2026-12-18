-- Prove2me | solution 1 for GongMSD.claim_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:20:01.653007+00:00
-- url     : https://prove2.me/submissions/4d446773-48b4-4eca-9beb-37bdff31be26

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C35

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

/-! ### A Clifford toolkit on `n` qubits -/

section Cliff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def permM (B : QBits ι → QBits ι) : QOp ι :=
  Matrix.of fun y x => if y = B x then 1 else 0

theorem XZ_apply (a b x y : QBits ι) :
    (pauliX a * pauliZ b) x y = if x = y + a then sgn (∑ i, b i * y i) else 0 := by
  rw [Matrix.mul_apply]
  simp only [pauliX, pauliZ, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · simp only [if_pos rfl]
    split_ifs <;> simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ y) h

theorem left_perm (B Binv : QBits ι → QBits ι) (h1 : ∀ x, Binv (B x) = x)
    (h2 : ∀ y, B (Binv y) = y) (N : QOp ι) (u y : QBits ι) :
    (permM B * N) u y = N (Binv u) y := by
  rw [Matrix.mul_apply]
  have e : ∀ x, (permM B u x * N x y) = if x = Binv u then N x y else 0 := by
    intro x
    simp only [permM, Matrix.of_apply]
    by_cases hx : x = Binv u
    · rw [if_pos (by rw [hx, h2]), if_pos hx, one_mul]
    · rw [if_neg (fun h => hx (by rw [h, h1])), if_neg hx, zero_mul]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_star_perm (B Binv : QBits ι → QBits ι) (h1 : ∀ x, Binv (B x) = x)
    (h2 : ∀ y, B (Binv y) = y) (N : QOp ι) (u v : QBits ι) :
    (N * star (permM B)) u v = N u (Binv v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * star (permM B) y v = if y = Binv v then N u y else 0 := by
    intro y
    simp only [Matrix.star_apply, permM, Matrix.of_apply]
    by_cases hy : y = Binv v
    · rw [if_pos (by rw [hy, h2]), if_pos hy, star_one, mul_one]
    · rw [if_neg (fun h => hy (by rw [h, h1])), if_neg hy, star_zero, mul_zero]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_perm (B : QBits ι → QBits ι) (N : QOp ι) (u v : QBits ι) :
    (N * permM B) u v = N u (B v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * permM B y v = if y = B v then N u y else 0 := by
    intro y
    simp only [permM, Matrix.of_apply]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem zv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
theorem zv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
theorem z11 : (1 : ZMod 2) + 1 = 0 := rfl

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by revert b; decide) with rfl | rfl <;>
    simp [sgn, zv0, zv1, z11]

theorem sgn_norm (a : ZMod 2) : ‖sgn a‖ = 1 := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> simp [sgn, zv0, zv1]

theorem sgn_star (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> simp [sgn, zv0, zv1]

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add]; rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> simp [sgn, zv0, z11]

theorem perm_clifford (B Binv L : QBits ι → QBits ι) (h1 : ∀ x, Binv (B x) = x)
    (h2 : ∀ y, B (Binv y) = y) (haff : ∀ x a, B (x + a) = B x + L a)
    (hb : ∀ b : QBits ι, ∃ b' : QBits ι, ∃ κ : ZMod 2,
      ∀ v, ∑ i, b i * Binv v i = ∑ i, b' i * v i + κ) :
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
    obtain ⟨b', κ, hb'⟩ := hb b
    refine ⟨c * sgn κ, by rw [norm_mul, hc, sgn_norm, one_mul], L a, b', ?_⟩
    have key : permM B * (pauliX a * pauliZ b) * star (permM B) =
        sgn κ • (pauliX (L a) * pauliZ b') := by
      ext u v
      rw [right_star_perm B Binv h1 h2, left_perm B Binv h1 h2, XZ_apply, Matrix.smul_apply, XZ_apply,
        hb' v]
      have : Binv u = Binv v + a ↔ u = v + L a := by
        constructor
        · intro h; rw [← h2 u, h, haff, h2]
        · intro h
          have : B (Binv v + a) = u := by rw [haff, h2, h]
          rw [← this, h1]
      simp only [this]
      split_ifs <;> simp [sgn_add, mul_comm]
    rw [Matrix.mul_smul, Matrix.smul_mul, key, smul_smul]

theorem sign_perm (P Pinv : QBits ι → QBits ι) (h1 : ∀ x, Pinv (P x) = x)
    (h2 : ∀ y, P (Pinv y) = y) (g : QBits ι → ZMod 2) :
    permM Pinv * signGate g * permM P = signGate (fun x => g (P x)) := by
  ext x x'
  rw [right_perm, left_perm Pinv P h2 h1]
  simp only [signGate, diagGate, Matrix.diagonal_apply]
  have hinj : P x = P x' ↔ x = x' := ⟨fun h => by rw [← h1 x, h, h1], fun h => by rw [h]⟩
  simp only [hinj]

theorem signGate_add (f g : QBits ι → ZMod 2) :
    signGate (fun x => f x + g x) = signGate f * signGate g := by
  simp only [signGate, diagGate, Matrix.diagonal_mul_diagonal, sgn_add]

theorem clifford_mul (U V : QOp ι) (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 := hV.2 P hP
  have h2 := hU.2 _ h1
  have e : U * V * P * star (U * V) = U * (V * P * star V) * star U := by
    rw [star_mul]; simp only [Matrix.mul_assoc]
  rw [e]; exact h2

theorem clifford_smul (c : ℂ) (hc : ‖c‖ = 1) (U : QOp ι) (hU : IsClifford U) :
    IsClifford (c • U) := by
  refine ⟨?_, fun P hP => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    have hu := Matrix.mem_unitaryGroup_iff.mp hU.1
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul]
    have : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [this, one_smul]
  · have h := hU.2 P hP
    have e : c • U * P * star (c • U) = (c * star c) • (U * P * star U) := by
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1; ring
    have : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [e, this, one_smul]; exact h

/-- the dual of an additive map on bit vectors -/
theorem additive_dual (F : QBits ι → QBits ι) (hF : ∀ x y, F (x + y) = F x + F y)
    (b : QBits ι) : ∃ b' : QBits ι, ∃ κ : ZMod 2, ∀ v, ∑ i, b i * F v i = ∑ i, b' i * v i + κ := by
  let φ : QBits ι →+ QBits ι := AddMonoidHom.mk' F hF
  refine ⟨fun j => ∑ i, b i * F (Pi.single j 1) i, 0, fun v => ?_⟩
  have hv : v = ∑ j, v j • (Pi.single j 1 : QBits ι) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have hsm : ∀ (c : ZMod 2) (x : QBits ι), F (c • x) = c • F x := by
    intro c x
    rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
    · have h0 : F 0 = 0 := by
        have := hF 0 0; rw [add_zero] at this
        exact left_eq_add.mp this
      simp [h0]
    · simp
  have hFv : F v = ∑ j, v j • F (Pi.single j 1) := by
    conv_lhs => rw [hv]
    show φ (∑ j, v j • (Pi.single j 1 : QBits ι)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hsm _ _
  rw [hFv, add_zero]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem linear_clifford (P Pinv : QBits ι → QBits ι) (h1 : ∀ x, Pinv (P x) = x)
    (h2 : ∀ y, P (Pinv y) = y) (hP : ∀ x y, P (x + y) = P x + P y) : IsClifford (permM P) := by
  have hPinv : ∀ x y, Pinv (x + y) = Pinv x + Pinv y := by
    intro x y
    have : P (Pinv x + Pinv y) = x + y := by rw [hP, h2, h2]
    rw [← this, h1]
  exact perm_clifford P Pinv P h1 h2 hP (additive_dual Pinv hPinv)

/-- a diagonal `±1` gate with quadratic phase is Clifford -/
theorem quad_clifford (q : QBits ι → ZMod 2)
    (hq : ∀ a y : QBits ι, q (y + a) + q y =
      ∑ k, (q (a + Pi.single k 1) + q a + q (Pi.single k 1)) * y k + q a) :
    IsClifford (signGate q) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    simp only [signGate, diagGate, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext x
    simp only [Pi.star_apply, sgn_star, sgn_mul_self]
  · rintro P ⟨c, hc, a, b, rfl⟩
    let b'' : QBits ι := fun k => q (a + Pi.single k 1) + q a + q (Pi.single k 1)
    refine ⟨c * sgn (q a), by rw [norm_mul, hc, sgn_norm, one_mul], a, b + b'', ?_⟩
    have key : signGate q * (pauliX a * pauliZ b) * star (signGate q) =
        sgn (q a) • (pauliX a * pauliZ (b + b'')) := by
      ext u v
      simp only [signGate, diagGate, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, XZ_apply, Pi.star_apply, sgn_star,
        smul_eq_mul]
      split_ifs with h
      · subst h
        have e := hq a v
        have : sgn (q (v + a)) * sgn (∑ i, b i * v i) * sgn (q v) =
            sgn (q a) * sgn (∑ i, (b + b'') i * v i) := by
          rw [← sgn_add, ← sgn_add, ← sgn_add]
          congr 1
          have hsplit : ∑ i, (b + b'') i * v i = ∑ i, b i * v i + ∑ i, b'' i * v i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, add_mul]
          rw [hsplit]
          simp only [b'']
          linear_combination e
        rw [this]
      · simp
    rw [Matrix.mul_smul, Matrix.smul_mul, key, smul_smul]

theorem cequiv_trans {U V W : QOp ι} (h1 : CliffordEquivalent U V) (h2 : CliffordEquivalent V W) :
    CliffordEquivalent U W := by
  obtain ⟨C, C', hC, hC', rfl⟩ := h1
  obtain ⟨D, D', hD, hD', rfl⟩ := h2
  exact ⟨C * D, D' * C', clifford_mul _ _ hC hD, clifford_mul _ _ hD' hC', by simp only [Matrix.mul_assoc]⟩

end Cliff


/-! ### Registers of `Fin 3 × Fin s` -/

section Reg
variable {s : ℕ}

abbrev V (s : ℕ) := Fin s → ZMod 2

def join (a b z : V s) : QBits (Fin 3 × Fin s) := fun p => ![a, b, z] p.1 p.2

def regs (u : QBits (Fin 3 × Fin s)) (j : Fin 3) : V s := fun i => u (j, i)

theorem regs_join0 (a b z : V s) : regs (join a b z) 0 = a := rfl
theorem regs_join1 (a b z : V s) : regs (join a b z) 1 = b := rfl
theorem regs_join2 (a b z : V s) : regs (join a b z) 2 = z := rfl

theorem join_regs (u : QBits (Fin 3 × Fin s)) : join (regs u 0) (regs u 1) (regs u 2) = u := by
  funext p
  obtain ⟨j, i⟩ := p
  fin_cases j <;> rfl

theorem join_inj {a b z a' b' z' : V s} : join a b z = join a' b' z' ↔ a = a' ∧ b = b' ∧ z = z' := by
  constructor
  · intro h
    exact ⟨congrArg (fun u => regs u 0) h, congrArg (fun u => regs u 1) h, congrArg (fun u => regs u 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem join_add (a b z a' b' z' : V s) : join a b z + join a' b' z' = join (a + a') (b + b') (z + z') := by
  funext p
  obtain ⟨j, i⟩ := p
  fin_cases j <;> rfl

def e3 : V s × V s × V s ≃ QBits (Fin 3 × Fin s) where
  toFun t := join t.1 t.2.1 t.2.2
  invFun u := (regs u 0, regs u 1, regs u 2)
  left_inv t := rfl
  right_inv u := join_regs u

theorem sum_regs {M : Type*} [AddCommMonoid M] (F : QBits (Fin 3 × Fin s) → M) :
    ∑ u, F u = ∑ a : V s, ∑ b : V s, ∑ z : V s, F (join a b z) := by
  rw [← (e3 (s := s)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

def dotV (v w : V s) : ZMod 2 := ∑ i, v i * w i

theorem dot_join (a b z a' b' z' : V s) :
    ∑ p, join a b z p * join a' b' z' p = dotV a a' + dotV b b' + dotV z z' := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

theorem dotV_add_left (v v' w : V s) : dotV (v + v') w = dotV v w + dotV v' w := by
  simp only [dotV, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotV_add_right (v w w' : V s) : dotV v (w + w') = dotV v w + dotV v w' := by
  simp only [dotV, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotV_comm (v w : V s) : dotV v w = dotV w v := by
  simp only [dotV, mul_comm]

theorem dotV_zero (v : V s) : dotV v 0 = 0 := by simp [dotV]

theorem sgn_sum {κ : Type*} (t : Finset κ) (f : κ → ZMod 2) :
    sgn (∑ i ∈ t, f i) = ∏ i ∈ t, sgn (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [sgn, zv0]
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, sgn_add, ih]

/-- the character sum over `F_2^s` -/
theorem charsum (v : V s) : ∑ z : V s, sgn (dotV v z) = if v = 0 then (2 : ℂ) ^ s else 0 := by
  have : ∀ z : V s, sgn (dotV v z) = ∏ i, sgn (v i * z i) := fun z => sgn_sum _ _
  simp only [this]
  rw [← Fintype.prod_sum (fun i t => sgn (v i * t))]
  have hi : ∀ i, ∑ t : ZMod 2, sgn (v i * t) = if v i = 0 then 2 else 0 := by
    intro i
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    rcases zmod2_cases (v i) with h | h
    · simp only [h, zero_mul, if_true]; simp [sgn, zv0]; norm_num
    · rw [if_neg (by rw [h]; decide), h]
      simp [sgn, zv0, zv1]
  simp only [hi]
  split_ifs with hv
  · subst hv; simp
  · obtain ⟨i, hi'⟩ : ∃ i, v i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hv (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi'])

end Reg


/-! ### The Hadamard transform on the third qudit -/

section Had
variable {s : ℕ}

def cH (s : ℕ) : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) ^ s

theorem cH_sq (s : ℕ) : cH s * cH s * (2 : ℂ) ^ s = 1 := by
  unfold cH
  rw [← mul_pow, ← mul_pow]
  have h : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 = 1 := by
    have h2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← mul_inv, h2]; norm_num
  rw [h, one_pow]

theorem cH_star (s : ℕ) : star (cH s) = cH s := by
  unfold cH
  rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]

def Hd (s : ℕ) : QOp (Fin 3 × Fin s) := Matrix.of fun u v =>
  if regs u 0 = regs v 0 ∧ regs u 1 = regs v 1 then cH s * sgn (dotV (regs u 2) (regs v 2)) else 0

theorem Hd_join (a b z a' b' z' : V s) :
    Hd s (join a b z) (join a' b' z') = if a = a' ∧ b = b' then cH s * sgn (dotV z z') else 0 := rfl

theorem star_Hd_join (a b z a' b' z' : V s) :
    star (Hd s (join a b z) (join a' b' z')) = Hd s (join a b z) (join a' b' z') := by
  rw [Hd_join]
  split_ifs
  · rw [star_mul', cH_star, sgn_star]
  · simp

theorem collapse (p q : V s) (G : V s → V s → V s → ℂ) :
    ∑ a : V s, ∑ b : V s, ∑ z : V s, (if p = a ∧ q = b then G a b z else 0) = ∑ z, G p q z := by
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ q) h
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ p) h

theorem Hd_entry_mul_star (u0 u1 u2 v0 v1 v2 : V s) :
    (Hd s * star (Hd s)) (join u0 u1 u2) (join v0 v1 v2) =
      if u0 = v0 ∧ u1 = v1 ∧ u2 = v2 then 1 else 0 := by
  rw [Matrix.mul_apply]
  rw [sum_regs (fun w => Hd s (join u0 u1 u2) w * star (Hd s) w (join v0 v1 v2))]
  simp only [Matrix.star_apply]
  simp only [star_Hd_join]
  simp only [Hd_join]
  have e : ∀ a b z : V s, (if u0 = a ∧ u1 = b then cH s * sgn (dotV u2 z) else 0) *
      (if v0 = a ∧ v1 = b then cH s * sgn (dotV v2 z) else 0) =
      if u0 = a ∧ u1 = b then (if v0 = a ∧ v1 = b then cH s * sgn (dotV u2 z) * (cH s * sgn (dotV v2 z))
        else 0) else 0 := by
    intro a b z; split_ifs <;> simp
  simp only [e]
  rw [collapse u0 u1 (fun a b z => if v0 = a ∧ v1 = b then
    cH s * sgn (dotV u2 z) * (cH s * sgn (dotV v2 z)) else 0)]
  by_cases h01 : v0 = u0 ∧ v1 = u1
  · obtain ⟨rfl, rfl⟩ := h01
    simp only [eq_self_iff_true, true_and, and_self, if_true]
    have e2 : ∀ z : V s, cH s * sgn (dotV u2 z) * (cH s * sgn (dotV v2 z)) =
        cH s * cH s * sgn (dotV (u2 + v2) z) := by
      intro z; rw [dotV_add_left, sgn_add]; ring
    simp only [e2, ← Finset.mul_sum, charsum]
    have hx : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
    have hiff : u2 + v2 = 0 ↔ u2 = v2 := by
      constructor
      · intro h; funext i; exact (hx _ _).mp (congrFun h i)
      · intro h; funext i; exact (hx _ _).mpr (congrFun h i)
    by_cases h2 : u2 = v2
    · rw [if_pos (hiff.mpr h2), if_pos h2, cH_sq]
    · rw [if_neg (fun h => h2 (hiff.mp h)), mul_zero, if_neg h2]
  · have h' : ¬ (u0 = v0 ∧ u1 = v1 ∧ u2 = v2) := fun h => h01 ⟨h.1.symm, h.2.1.symm⟩
    rw [if_neg h']
    simp only [if_neg h01, Finset.sum_const_zero]

theorem Hd_unitary : Hd s ∈ Matrix.unitaryGroup (QBits (Fin 3 × Fin s)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext u v
  rw [← join_regs u, ← join_regs v, Hd_entry_mul_star, Matrix.one_apply]
  simp only [join_inj]


theorem Hd_N (N : QOp (Fin 3 × Fin s)) (u q : QBits (Fin 3 × Fin s)) (a b : QBits (Fin 3 × Fin s))
    (hN : N = pauliX a * pauliZ b) : (Hd s * N) u q = Hd s u (q + a) * sgn (∑ p, b p * q p) := by
  rw [Matrix.mul_apply, hN]
  simp only [XZ_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem Hd_conj (a0 a1 a2 b0 b1 b2 : V s) :
    Hd s * (pauliX (join a0 a1 a2) * pauliZ (join b0 b1 b2)) * star (Hd s) =
      sgn (dotV a2 b2) • (pauliX (join a0 a1 b2) * pauliZ (join b0 b1 a2)) := by
  ext u v
  rw [← join_regs u, ← join_regs v]
  generalize regs u 0 = u0; generalize regs u 1 = u1; generalize regs u 2 = u2
  generalize regs v 0 = v0; generalize regs v 1 = v1; generalize regs v 2 = v2
  rw [Matrix.mul_apply]
  simp only [Hd_N _ _ _ (join a0 a1 a2) (join b0 b1 b2) rfl, Matrix.star_apply]
  rw [sum_regs (fun q => Hd s (join u0 u1 u2) (q + join a0 a1 a2) *
    sgn (∑ p, join b0 b1 b2 p * q p) * star (Hd s (join v0 v1 v2) q))]
  simp only [star_Hd_join]
  simp only [join_add, dot_join, Hd_join]
  have e : ∀ q0 q1 q2 : V s,
      (if u0 = q0 + a0 ∧ u1 = q1 + a1 then cH s * sgn (dotV u2 (q2 + a2)) else 0) *
        sgn (dotV b0 q0 + dotV b1 q1 + dotV b2 q2) *
        (if v0 = q0 ∧ v1 = q1 then cH s * sgn (dotV v2 q2) else 0) =
      if v0 = q0 ∧ v1 = q1 then
        (if u0 = q0 + a0 ∧ u1 = q1 + a1 then cH s * sgn (dotV u2 (q2 + a2)) *
          sgn (dotV b0 q0 + dotV b1 q1 + dotV b2 q2) * (cH s * sgn (dotV v2 q2)) else 0) else 0 := by
    intro q0 q1 q2; split_ifs <;> simp
  simp only [e]
  rw [collapse v0 v1 (fun q0 q1 q2 => if u0 = q0 + a0 ∧ u1 = q1 + a1 then cH s * sgn (dotV u2 (q2 + a2)) *
    sgn (dotV b0 q0 + dotV b1 q1 + dotV b2 q2) * (cH s * sgn (dotV v2 q2)) else 0)]
  rw [Matrix.smul_apply, XZ_apply, join_add, dot_join, smul_eq_mul]
  have hx : ∀ x y : ZMod 2, x = y + x + y := by decide
  by_cases h01 : u0 = v0 + a0 ∧ u1 = v1 + a1
  · simp only [if_pos h01]
    have e2 : ∀ q2 : V s, cH s * sgn (dotV u2 (q2 + a2)) * sgn (dotV b0 v0 + dotV b1 v1 + dotV b2 q2) *
        (cH s * sgn (dotV v2 q2)) =
        cH s * cH s * sgn (dotV u2 a2 + dotV b0 v0 + dotV b1 v1) * sgn (dotV (u2 + b2 + v2) q2) := by
      intro q2
      have : dotV u2 (q2 + a2) + (dotV b0 v0 + dotV b1 v1 + dotV b2 q2) + dotV v2 q2 =
          dotV u2 a2 + dotV b0 v0 + dotV b1 v1 + dotV (u2 + b2 + v2) q2 := by
        rw [dotV_add_right, dotV_add_left, dotV_add_left, dotV_comm u2 q2]; ring
      calc cH s * sgn (dotV u2 (q2 + a2)) * sgn (dotV b0 v0 + dotV b1 v1 + dotV b2 q2) *
            (cH s * sgn (dotV v2 q2))
          = cH s * cH s * (sgn (dotV u2 (q2 + a2)) * sgn (dotV b0 v0 + dotV b1 v1 + dotV b2 q2) *
              sgn (dotV v2 q2)) := by ring
        _ = cH s * cH s * sgn (dotV u2 (q2 + a2) + (dotV b0 v0 + dotV b1 v1 + dotV b2 q2) + dotV v2 q2) := by
            conv_rhs => rw [sgn_add, sgn_add]
        _ = _ := by rw [this, sgn_add, ← mul_assoc]
    simp only [e2, ← Finset.mul_sum, charsum]
    have hx2 : ∀ x y z : ZMod 2, x + y + z = 0 ↔ x = z + y := by decide
    have hiff : u2 + b2 + v2 = 0 ↔ u2 = v2 + b2 := by
      constructor
      · intro h; funext i; exact (hx2 _ _ _).mp (congrFun h i)
      · intro h; funext i; exact (hx2 _ _ _).mpr (congrFun h i)
    by_cases h2 : u2 = v2 + b2
    · rw [if_pos (hiff.mpr h2), if_pos (join_inj.mpr ⟨h01.1, h01.2, h2⟩)]
      rw [mul_assoc (cH s * cH s), mul_comm _ ((2 : ℂ) ^ s), ← mul_assoc, cH_sq, one_mul]
      rw [← sgn_add]
      congr 1
      rw [h2, dotV_add_left, dotV_comm b2 a2, dotV_comm v2 a2]; ring
    · rw [if_neg (fun h => h2 (hiff.mp h)), mul_zero, if_neg (fun h => h2 (join_inj.mp h).2.2), mul_zero]
  · simp only [if_neg h01, Finset.sum_const_zero]
    rw [if_neg (fun h => h01 ⟨(join_inj.mp h).1, (join_inj.mp h).2.1⟩), mul_zero]

theorem Hd_clifford : IsClifford (Hd s) := by
  refine ⟨Hd_unitary, ?_⟩
  rintro P ⟨c, hc, a, b, rfl⟩
  rw [← join_regs a, ← join_regs b]
  refine ⟨c * sgn (dotV (regs a 2) (regs b 2)), by rw [norm_mul, hc, sgn_norm, one_mul],
    join (regs a 0) (regs a 1) (regs b 2), join (regs b 0) (regs b 1) (regs a 2), ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Hd_conj, smul_smul]

end Had

/-! ### The dual-coordinate map and the main computation -/

section Main
variable {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) (BinField s))

def Lmap (c : BinField s) : V s := fun i => tr (c * B i)

theorem tr_add' (x y : BinField s) : tr (x + y) = tr x + tr y := by unfold tr; exact map_add _ x y

theorem tr_smul' (c : ZMod 2) (x : BinField s) : tr (c • x) = c * tr x := by
  unfold tr; rw [map_smul, smul_eq_mul]

theorem Lmap_add (c c' : BinField s) : Lmap B (c + c') = Lmap B c + Lmap B c' := by
  funext i; simp only [Lmap, add_mul, tr_add', Pi.add_apply]

theorem tr_mul_qv (c : BinField s) (z : V s) : tr (c * quditVal B z) = dotV (Lmap B c) z := by
  unfold quditVal
  rw [Module.Basis.equivFun_symm_apply, Finset.mul_sum]
  unfold tr
  rw [map_sum]
  unfold dotV Lmap
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem Lmap_inj : Function.Injective (Lmap B) := by
  intro c c' h
  have hz : ∀ d : BinField s, tr ((c - c') * d) = 0 := by
    intro d
    have hd : d = quditVal B (B.equivFun d) := by unfold quditVal; simp
    rw [hd, tr_mul_qv]
    have : Lmap B (c - c') = 0 := by
      have e := Lmap_add B (c - c') c'
      rw [sub_add_cancel, h] at e
      funext i
      have := congrFun e i
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      have hx : ∀ x y : ZMod 2, y = x + y → x = 0 := by decide
      exact hx _ _ this
    rw [this]; simp [dotV]
  have := (traceForm_nondegenerate (ZMod 2) (BinField s)).1 (c - c') (fun d => by
    rw [Algebra.traceForm_apply]; exact hz d)
  exact sub_eq_zero.mp this

theorem Lmap_bij (hs : 1 ≤ s) : Function.Bijective (Lmap B) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Lmap_inj B, ?_⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_eq_nat_card,
    GaloisField.card 2 s (by omega)]

def ketv (a b z : V s) : QBits (Fin 3 × Fin s) → ℂ := fun u => if u = join a b z then 1 else 0

theorem quditKet_eq (x y w : BinField s) :
    quditKet B ![x, y, w] = ketv (B.equivFun x) (B.equivFun y) (B.equivFun w) := by
  unfold quditKet ketv
  have : (fun p : Fin 3 × Fin s => B.equivFun (![x, y, w] p.1) p.2) =
      join (B.equivFun x) (B.equivFun y) (B.equivFun w) := by
    funext p; obtain ⟨j, i⟩ := p; fin_cases j <;> rfl
  rw [this]

theorem Hd_ket0 (a b : V s) (u : QBits (Fin 3 × Fin s)) :
    (Hd s *ᵥ ketv a b 0) u = if regs u 0 = a ∧ regs u 1 = b then cH s else 0 := by
  simp only [Matrix.mulVec, dotProduct, ketv, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [← join_regs u, Hd_join, regs_join0, regs_join1, dotV_zero]
  simp [sgn, zv0]

theorem ccz_apply (φ : QBits (Fin 3 × Fin s) → ℂ) (u : QBits (Fin 3 × Fin s)) :
    (quditCCZ B 1 *ᵥ φ) u =
      sgn (tr (1 * quditVal B (regs u 0) * quditVal B (regs u 1) * quditVal B (regs u 2))) * φ u := by
  unfold quditCCZ multiQuditSignGate signGate diagGate
  rw [Matrix.mulVec_diagonal]
  rfl

theorem Hd_phase (a b : V s) (c : BinField s) (w : QBits (Fin 3 × Fin s)) :
    (Hd s *ᵥ (fun u => if regs u 0 = a ∧ regs u 1 = b then
        cH s * sgn (tr (c * quditVal B (regs u 2))) else 0)) w = ketv a b (Lmap B c) w := by
  rw [← join_regs w]
  generalize regs w 0 = w0; generalize regs w 1 = w1; generalize regs w 2 = w2
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_regs (fun u => Hd s (join w0 w1 w2) u * (if regs u 0 = a ∧ regs u 1 = b then
        cH s * sgn (tr (c * quditVal B (regs u 2))) else 0))]
  simp only [Hd_join, regs_join0, regs_join1, regs_join2, tr_mul_qv]
  have e : ∀ a' b' z : V s, (if w0 = a' ∧ w1 = b' then cH s * sgn (dotV w2 z) else 0) *
      (if a' = a ∧ b' = b then cH s * sgn (dotV (Lmap B c) z) else 0) =
      if w0 = a' ∧ w1 = b' then (if a' = a ∧ b' = b then
        cH s * sgn (dotV w2 z) * (cH s * sgn (dotV (Lmap B c) z)) else 0) else 0 := by
    intro a' b' z; split_ifs <;> simp
  simp only [e]
  rw [collapse w0 w1 (fun a' b' z => if a' = a ∧ b' = b then
    cH s * sgn (dotV w2 z) * (cH s * sgn (dotV (Lmap B c) z)) else 0)]
  unfold ketv
  by_cases h01 : w0 = a ∧ w1 = b
  · simp only [if_pos h01]
    have e2 : ∀ z : V s, cH s * sgn (dotV w2 z) * (cH s * sgn (dotV (Lmap B c) z)) =
        cH s * cH s * sgn (dotV (w2 + Lmap B c) z) := by
      intro z; rw [dotV_add_left, sgn_add]; ring
    simp only [e2, ← Finset.mul_sum, charsum]
    have hx : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
    have hiff : w2 + Lmap B c = 0 ↔ w2 = Lmap B c := by
      constructor
      · intro h; funext i; exact (hx _ _).mp (congrFun h i)
      · intro h; funext i; exact (hx _ _).mpr (congrFun h i)
    by_cases h2 : w2 = Lmap B c
    · rw [if_pos (hiff.mpr h2), if_pos (join_inj.mpr ⟨h01.1, h01.2, h2⟩), cH_sq]
    · rw [if_neg (fun h => h2 (hiff.mp h)), mul_zero, if_neg (fun h => h2 (join_inj.mp h).2.2)]
  · simp only [if_neg h01, Finset.sum_const_zero]
    rw [if_neg (fun h => h01 ⟨(join_inj.mp h).1, (join_inj.mp h).2.1⟩)]

end Main

end A19C35

open A19C35 in
theorem solution (s : ℕ) (hs : 1 ≤ s) (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) :
    ∃ C₁ C₂ : QOp (Fin 3 × Fin s), IsClifford C₁ ∧ IsClifford C₂ ∧
      ∀ x y : BinField s,
        (C₂ * quditCCZ B 1 * C₁) *ᵥ quditKet B ![x, y, 0] = quditKet B ![x, y, x * y] := by
  let E := Equiv.ofBijective (Lmap B) (Lmap_bij B hs)
  have hE1 : ∀ c, E.symm (Lmap B c) = c := fun c => E.symm_apply_apply c
  have hE2 : ∀ w, Lmap B (E.symm w) = w := fun w => E.apply_symm_apply w
  let T : V s → V s := fun w => B.equivFun (E.symm w)
  let Tinv : V s → V s := fun z => Lmap B (B.equivFun.symm z)
  have hT1 : ∀ w, Tinv (T w) = w := by intro w; simp only [T, Tinv, LinearEquiv.symm_apply_apply, hE2]
  have hT2 : ∀ z, T (Tinv z) = z := by intro z; simp only [T, Tinv, hE1, LinearEquiv.apply_symm_apply]
  have hEadd : ∀ w w', E.symm (w + w') = E.symm w + E.symm w' := by
    intro w w'
    apply (Lmap_bij B hs).1
    rw [hE2, Lmap_add, hE2, hE2]
  have hTadd : ∀ w w', T (w + w') = T w + T w' := by
    intro w w'; simp only [T, hEadd, map_add]
  let Φ : QBits (Fin 3 × Fin s) → QBits (Fin 3 × Fin s) := fun u => join (regs u 0) (regs u 1) (T (regs u 2))
  let Φinv : QBits (Fin 3 × Fin s) → QBits (Fin 3 × Fin s) :=
    fun u => join (regs u 0) (regs u 1) (Tinv (regs u 2))
  have hΦ1 : ∀ u, Φinv (Φ u) = u := by
    intro u; simp only [Φ, Φinv, regs_join0, regs_join1, regs_join2, hT1, join_regs]
  have hΦ2 : ∀ u, Φ (Φinv u) = u := by
    intro u; simp only [Φ, Φinv, regs_join0, regs_join1, regs_join2, hT2, join_regs]
  have hΦadd : ∀ u u', Φ (u + u') = Φ u + Φ u' := by
    intro u u'
    simp only [Φ, join_add]
    congr 1
    rw [← hTadd]; rfl
  refine ⟨Hd s, permM Φ * Hd s, Hd_clifford,
    clifford_mul _ _ (linear_clifford Φ Φinv hΦ1 hΦ2 hΦadd) Hd_clifford, fun x y => ?_⟩
  rw [quditKet_eq, quditKet_eq, map_zero]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  set bx := B.equivFun x
  set byy := B.equivFun y
  have h1 : Hd s *ᵥ ketv bx byy 0 = fun u => if regs u 0 = bx ∧ regs u 1 = byy then cH s else 0 :=
    funext fun u => Hd_ket0 bx byy u
  have h2 : quditCCZ B 1 *ᵥ (fun u => if regs u 0 = bx ∧ regs u 1 = byy then cH s else 0) =
      fun u => if regs u 0 = bx ∧ regs u 1 = byy then
        cH s * sgn (tr (x * y * quditVal B (regs u 2))) else 0 := by
    funext u
    rw [ccz_apply]
    split_ifs with h
    · rw [h.1, h.2]
      have hx : quditVal B bx = x := by simp [bx, quditVal]
      have hy : quditVal B byy = y := by simp [byy, quditVal]
      rw [hx, hy, one_mul, mul_comm]
    · rw [mul_zero]
  have h3 : Hd s *ᵥ (fun u => if regs u 0 = bx ∧ regs u 1 = byy then
      cH s * sgn (tr (x * y * quditVal B (regs u 2))) else 0) = ketv bx byy (Lmap B (x * y)) :=
    funext fun w => Hd_phase B bx byy (x * y) w
  rw [h1, h2, h3]
  funext u
  simp only [Matrix.mulVec, dotProduct, permM, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Φinv u)]
  · rw [if_pos (hΦ2 u).symm]
    unfold ketv
    have : Φ (join bx byy (Lmap B (x * y))) = join bx byy (B.equivFun (x * y)) := by
      simp only [Φ, regs_join0, regs_join1, regs_join2, T, hE1]
    by_cases hu : u = join bx byy (B.equivFun (x * y))
    · rw [if_pos hu, if_pos]
      rw [hu, ← this, hΦ1]
    · rw [if_neg hu, if_neg]
      intro h; apply hu; rw [← hΦ2 u, h, this]
  · intro w _ hw
    rw [if_neg]
    intro h; apply hw; rw [h, hΦ1]
  · intro h; exact absurd (Finset.mem_univ _) h

-- Prove2me | solution 1 for AutLimits.proposition_14
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:03:40.543517+00:00
-- url     : https://prove2.me/submissions/b033d824-c6e7-477a-8c73-8b1e7db06aa4

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_a2e046cd

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma zmod2_e : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
lemma zmod2_add_self : ∀ u : ZMod 2, u + u = 0 := by decide

/-- sign `(-1)^u`. -/
def sg (u : ZMod 2) : ℂ := (-1 : ℂ) ^ u.val

lemma sg_add (u v : ZMod 2) : sg (u + v) = sg u * sg v := by
  rcases zmod2_e u with rfl | rfl <;> rcases zmod2_e v with rfl | rfl
  · simp [sg]
  · simp [sg]
  · simp [sg]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
    simp only [sg, ZMod.val_zero, pow_zero]
    rw [show ZMod.val (1 : ZMod 2) = 1 from rfl]; norm_num

lemma sg_zero : sg 0 = 1 := by simp [sg]

lemma sg_mul_self (u : ZMod 2) : sg u * sg u = 1 := by
  rw [← sg_add, zmod2_add_self, sg_zero]

lemma star_sg (u : ZMod 2) : star (sg u) = sg u := by
  simp [sg]

lemma ket_add_self (x : Q → ZMod 2) : x + x = 0 := by
  funext i; exact zmod2_add_self (x i)

lemma dot2_add_left (z z' b : Q → ZMod 2) : dot2 (z + z') b = dot2 z b + dot2 z' b := by
  simp [dot2, add_mul, Finset.sum_add_distrib]

lemma dot2_add_right (z b b' : Q → ZMod 2) : dot2 z (b + b') = dot2 z b + dot2 z b' := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

lemma dot2_zero_left (b : Q → ZMod 2) : dot2 0 b = 0 := by simp [dot2]

lemma dot2_zero_right (z : Q → ZMod 2) : dot2 z 0 = 0 := by simp [dot2]

lemma pauliXZ_apply (x z a b : Q → ZMod 2) :
    pauliXZ x z a b = if a = b + x then sg (dot2 z b) else 0 := rfl

lemma pauliXZ_mul (x z x' z' : Q → ZMod 2) :
    pauliXZ x z * pauliXZ x' z' = sg (dot2 z x') • pauliXZ (x + x') (z + z') := by
  ext a b
  simp only [Matrix.mul_apply, pauliXZ_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (b + x')]
  · simp only [if_true]
    have hcomm : b + x' + x = b + (x + x') := by rw [add_assoc, add_comm x']
    by_cases h : a = b + x' + x
    · rw [if_pos h, if_pos (by rw [h, hcomm]), dot2_add_right, dot2_add_left, sg_add, sg_add]
      ring
    · rw [if_neg h, if_neg (by rw [← hcomm]; exact h)]
  · intro c _ hc
    rw [if_neg hc]
  · simp

lemma pauliXZ_star (x z : Q → ZMod 2) :
    star (pauliXZ x z) = sg (dot2 z x) • pauliXZ x z := by
  ext a b
  rw [Matrix.star_apply, Matrix.smul_apply, pauliXZ_apply, pauliXZ_apply, smul_eq_mul]
  by_cases h : a = b + x
  · have h' : b = a + x := by rw [h, add_assoc, ket_add_self, add_zero]
    rw [if_pos h', if_pos h, star_sg, h, dot2_add_right, sg_add]
    ring
  · have h' : ¬ b = a + x := by
      intro h''; apply h; rw [h'', add_assoc, ket_add_self, add_zero]
    rw [if_neg h', if_neg h]
    simp

lemma pauliXZ_zero : pauliXZ (0 : Q → ZMod 2) 0 = 1 := by
  ext a b
  rw [pauliXZ_apply, add_zero, dot2_zero_left, sg_zero, Matrix.one_apply]

lemma pauliXZ_mem_unitary (x z : Q → ZMod 2) : pauliXZ x z ∈ unitary (Op Q) := by
  rw [show unitary (Op Q) = Matrix.unitaryGroup (Ket Q) ℂ from rfl, Matrix.mem_unitaryGroup_iff,
    pauliXZ_star, Matrix.mul_smul, pauliXZ_mul, smul_smul, sg_mul_self, one_smul,
    ket_add_self, ket_add_self, pauliXZ_zero]


lemma unitary_iff (U : Op Q) : U ∈ unitary (Op Q) ↔ U * star U = 1 := by
  rw [show unitary (Op Q) = Matrix.unitaryGroup (Ket Q) ℂ from rfl, Matrix.mem_unitaryGroup_iff]

lemma smul_mem_unitary {U : Op Q} (hU : U ∈ unitary (Op Q)) {c : ℂ} (hc : star c * c = 1) :
    c • U ∈ unitary (Op Q) := by
  rw [unitary_iff] at hU ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul, mul_comm, hc, one_smul]

lemma pauliOp_eq (v : BVec Q) : pauliOp v = pauliXZ (xPart v) (zPart v) := rfl

lemma pauliOp_mem_unitary (v : BVec Q) : pauliOp v ∈ unitary (Op Q) :=
  pauliXZ_mem_unitary _ _

lemma sign_mul {c d : ℂ} (hc : star c * c = 1) (hd : star d * d = 1) : star (c * d) * (c * d) = 1 := by
  rw [star_mul', show star c * star d * (c * d) = (star c * c) * (star d * d) by ring, hc, hd, one_mul]

lemma sign_sg (u : ZMod 2) : star (sg u) * sg u = 1 := by rw [star_sg, sg_mul_self]

lemma pauli_conj (v w : BVec Q) :
    ∃ c : ℂ, star c * c = 1 ∧ pauliOp v * pauliOp w * star (pauliOp v) = c • pauliOp w := by
  simp only [pauliOp_eq]
  set x := xPart v; set z := zPart v; set x' := xPart w; set z' := zPart w
  refine ⟨sg (dot2 z x) * (sg (dot2 z x') * sg (dot2 (z + z') x)),
    sign_mul (sign_sg _) (sign_mul (sign_sg _) (sign_sg _)), ?_⟩
  rw [pauliXZ_star, pauliXZ_mul, Matrix.mul_smul, Matrix.smul_mul, pauliXZ_mul, smul_smul, smul_smul]
  have h1 : x + x' + x = x' := by rw [add_comm x x', add_assoc, ket_add_self, add_zero]
  have h2 : z + z' + z = z' := by rw [add_comm z z', add_assoc, ket_add_self, add_zero]
  rw [h1, h2]
  congr 1
  ring

lemma pauli_conj' (v w : BVec Q) :
    ∃ c : ℂ, star c * c = 1 ∧ star (pauliOp v) * pauliOp w * pauliOp v = c • pauliOp w := by
  simp only [pauliOp_eq]
  set x := xPart v; set z := zPart v; set x' := xPart w; set z' := zPart w
  refine ⟨sg (dot2 z x) * (sg (dot2 z x') * sg (dot2 (z + z') x)),
    sign_mul (sign_sg _) (sign_mul (sign_sg _) (sign_sg _)), ?_⟩
  rw [pauliXZ_star, Matrix.smul_mul, Matrix.smul_mul, pauliXZ_mul, Matrix.smul_mul, pauliXZ_mul,
    smul_smul, smul_smul]
  have h1 : x + x' + x = x' := by rw [add_comm x x', add_assoc, ket_add_self, add_zero]
  have h2 : z + z' + z = z' := by rw [add_comm z z', add_assoc, ket_add_self, add_zero]
  rw [h1, h2]
  congr 1
  ring

lemma inHier_phase (t : ℕ) (U : Op Q) (c : ℂ) (hc : star c * c = 1) (h : InHier Q (t+1) U) :
    InHier Q (t+1) (c • U) := by
  cases t with
  | zero =>
    obtain ⟨hU, c', v, rfl⟩ := h
    exact ⟨smul_mem_unitary hU hc, c * c', v, by rw [smul_smul]⟩
  | succ t =>
    obtain ⟨hU, hall⟩ := h
    refine ⟨smul_mem_unitary hU hc, fun v => ?_⟩
    have : c • U * pauliOp v * star (c • U) = U * pauliOp v * star U := by
      rw [star_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hc,
        one_smul]
    rw [this]; exact hall v

lemma inHier_conj (t : ℕ) : ∀ (V : Op Q) (v : BVec Q), InHier Q (t+1) V →
    InHier Q (t+1) (pauliOp v * V * star (pauliOp v)) := by
  induction t with
  | zero =>
    intro V v h
    obtain ⟨hV, c, w, rfl⟩ := h
    obtain ⟨c', hc', hconj⟩ := pauli_conj v w
    refine ⟨mul_mem (mul_mem (pauliOp_mem_unitary v) hV) (Unitary.star_mem (pauliOp_mem_unitary v)),
      c * c', w, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hconj, smul_smul]
  | succ t ih =>
    intro V v h
    obtain ⟨hV, hall⟩ := h
    refine ⟨mul_mem (mul_mem (pauliOp_mem_unitary v) hV) (Unitary.star_mem (pauliOp_mem_unitary v)),
      fun u => ?_⟩
    obtain ⟨c, hc, hconj⟩ := pauli_conj' v u
    have : pauliOp v * V * star (pauliOp v) * pauliOp u * star (pauliOp v * V * star (pauliOp v))
        = c • (pauliOp v * (V * pauliOp u * star V) * star (pauliOp v)) := by
      calc _ = pauliOp v * V * (star (pauliOp v) * pauliOp u * pauliOp v) * star V *
            star (pauliOp v) := by simp only [star_mul, star_star, mul_assoc]
        _ = _ := by rw [hconj]; simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    rw [this]
    exact inHier_phase _ _ c hc (ih _ v (hall u))

lemma inHier_left (t : ℕ) (W : Op Q) (v : BVec Q) (h : InHier Q (t+1) W) :
    InHier Q (t+1) (pauliOp v * W) := by
  cases t with
  | zero =>
    obtain ⟨hW, c, w, rfl⟩ := h
    refine ⟨mul_mem (pauliOp_mem_unitary v) hW, c * sg (dot2 (zPart v) (xPart w)), v + w, ?_⟩
    rw [Matrix.mul_smul, pauliOp_eq, pauliOp_eq, pauliXZ_mul, smul_smul, pauliOp_eq]
    rfl
  | succ t =>
    obtain ⟨hW, hall⟩ := h
    refine ⟨mul_mem (pauliOp_mem_unitary v) hW, fun u => ?_⟩
    have : pauliOp v * W * pauliOp u * star (pauliOp v * W)
        = pauliOp v * (W * pauliOp u * star W) * star (pauliOp v) := by
      simp only [star_mul, mul_assoc]
    rw [this]; exact inHier_conj _ _ v (hall u)


lemma star_circle (w : Circle) : star (w : ℂ) * (w : ℂ) = 1 := by
  rw [show star (w : ℂ) = ((w⁻¹ : Circle) : ℂ) by rw [Circle.coe_inv_eq_conj]; rfl,
    ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

lemma diag_conj (φ : DiagPhase Q) (a : Q → ZMod 2) :
    diagOp φ * pauliXZ a 0 * star (diagOp φ) =
      pauliXZ a 0 * diagOp (fun x => φ (x + a) * (φ x)⁻¹) := by
  ext i j
  simp only [diagOp, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXZ_apply, dot2_zero_left, sg_zero, Pi.star_apply]
  by_cases h : i = j + a
  · rw [if_pos h, h, Circle.coe_mul, Circle.coe_inv_eq_conj]
    simp only [mul_one, one_mul]
    rfl
  · rw [if_neg h]; simp

lemma pauliXZ_x_sq (a : Q → ZMod 2) : pauliXZ a 0 * pauliXZ a 0 = 1 := by
  rw [pauliXZ_mul, dot2_zero_left, sg_zero, one_smul, ket_add_self, add_zero, pauliXZ_zero]

lemma diagOp_smul (c : Circle) (ψ : DiagPhase Q) :
    diagOp (fun x => c * ψ x) = (c : ℂ) • diagOp ψ := by
  unfold diagOp
  rw [← Matrix.diagonal_smul]
  congr 1

lemma diag_step (s : ℕ) (φ : DiagPhase Q) (h : InHier Q (s+2) (diagOp φ)) (a : Q → ZMod 2) :
    InHier Q (s+1) (diagOp (fun x => (φ a)⁻¹ * (φ (x + a) * (φ x)⁻¹))) := by
  obtain ⟨_, hall⟩ := h
  have h1 := hall (Sum.elim a 0)
  have hp : pauliOp (Sum.elim a 0 : BVec Q) = pauliXZ a 0 := rfl
  rw [hp, diag_conj] at h1
  have h2 := inHier_left s _ (Sum.elim a 0) h1
  rw [hp, ← mul_assoc, pauliXZ_x_sq, one_mul] at h2
  have h3 := inHier_phase s _ (((φ a)⁻¹ : Circle) : ℂ) (star_circle _) h2
  rw [diagOp_smul]
  exact h3

lemma base_case (φ : DiagPhase Q) (h0 : φ 0 = 1) (h : InHier Q 1 (diagOp φ)) :
    ∃ z : Q → ZMod 2, ∀ b, (φ b : ℂ) = sg (dot2 z b) := by
  obtain ⟨_, c, v, hv⟩ := h
  rw [pauliOp_eq] at hv
  have hentry : ∀ b, (φ b : ℂ) = c * (if b = b + xPart v then sg (dot2 (zPart v) b) else 0) := by
    intro b
    have := congrFun (congrFun hv b) b
    simpa [diagOp, Matrix.smul_apply, pauliXZ_apply] using this
  have hx : xPart v = 0 := by
    by_contra hx
    have := hentry 0
    rw [if_neg (by intro h; apply hx; rw [zero_add] at h; exact h.symm), mul_zero, h0,
      Circle.coe_one] at this
    exact one_ne_zero this
  have hc : c = 1 := by
    have := hentry 0
    rw [hx, add_zero, if_pos rfl, dot2_zero_right, sg_zero, mul_one, h0, Circle.coe_one] at this
    exact this.symm
  refine ⟨zPart v, fun b => ?_⟩
  rw [hentry b, hx, add_zero, if_pos rfl, hc, one_mul]

lemma omegaT_coe (t : ℕ) : (omegaT t : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (2 ^ t : ℕ)) := by
  rw [omegaT, Circle.coe_exp]
  congr 1
  push_cast
  ring

lemma omegaT_sq (s : ℕ) : omegaT (s+1) = omegaT (s+2) ^ 2 := by
  unfold omegaT
  rw [← Circle.exp_natCast_mul]
  congr 1
  push_cast
  field_simp
  ring

lemma omegaT_half (s : ℕ) : omegaT (s+2) ^ (2 ^ (s+1)) = -1 := by
  unfold omegaT
  rw [← Circle.exp_natCast_mul]
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
  have : ((((2 ^ (s+1) : ℕ) : ℝ) * (2 * Real.pi / 2 ^ (s+2)) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_pi_mul_I]

lemma omegaT_one : (omegaT 1 : ℂ) = -1 := by
  rw [omegaT, Circle.coe_exp]
  have : (((2 * Real.pi / 2 ^ 1 : ℝ)) : ℂ) = (Real.pi : ℂ) := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]


/-- parity function as an integer -/
def chi (S : Finset Q) (x : Q → ZMod 2) : ℤ := ((∑ i ∈ S, x i : ZMod 2).val : ℤ)

/-- the ℤ-span of parity functions -/
def L (Q : Type) [Fintype Q] [DecidableEq Q] : Submodule ℤ ((Q → ZMod 2) → ℤ) :=
  Submodule.span ℤ (Set.range (chi (Q := Q)))

def restr (A : Finset Q) (x : Q → ZMod 2) : Q → ZMod 2 := fun i => if i ∈ A then x i else 0

lemma chi_mem (S : Finset Q) : chi S ∈ L Q := Submodule.subset_span ⟨S, rfl⟩

lemma chi_restr (S B : Finset Q) (x : Q → ZMod 2) : chi S (restr B x) = chi (S ∩ B) x := by
  simp only [chi, restr]
  rw [Finset.sum_ite_mem]

lemma zmod2_chi_aux : ∀ u w : ZMod 2,
    2 * (u.val : ℤ) * (w.val : ℤ) = (w.val : ℤ) + (u.val : ℤ) - ((u + w).val : ℤ) := by decide

lemma chi_insert (T : Finset Q) (j : Q) (hj : j ∉ T) (x : Q → ZMod 2) :
    2 * chi {j} x * chi T x = chi T x + chi {j} x - chi (insert j T) x := by
  simp only [chi, Finset.sum_singleton, Finset.sum_insert hj]
  exact zmod2_chi_aux _ _

lemma mj_mem (B : Finset Q) (j : Q) (hj : j ∉ B) (F : (Q → ZMod 2) → ℤ) (hF : F ∈ L Q) :
    (fun x => 2 * chi {j} x * F (restr B x)) ∈ L Q := by
  let M : ((Q → ZMod 2) → ℤ) →ₗ[ℤ] ((Q → ZMod 2) → ℤ) :=
    { toFun := fun F x => 2 * chi {j} x * F (restr B x)
      map_add' := by intro F G; funext x; simp [mul_add]
      map_smul' := by intro c F; funext x; simp; ring }
  have hle : L Q ≤ (L Q).comap M := by
    unfold L
    rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    show M (chi S) ∈ Submodule.span ℤ (Set.range (chi (Q := Q)))
    have : M (chi S) = chi (S ∩ B) + chi {j} - chi (insert j (S ∩ B)) := by
      funext x
      show 2 * chi {j} x * chi S (restr B x) = chi (S ∩ B) x + chi {j} x - chi (insert j (S ∩ B)) x
      rw [chi_restr]
      exact chi_insert _ j (by simp [hj]) x
    rw [this]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (chi_mem _) (chi_mem _)) (chi_mem _)
  exact hle hF

lemma circle_sq_one (y : Circle) (h : y * y = 1) : y = 1 ∨ y = -1 := by
  have h' : (y : ℂ) * (y : ℂ) = 1 := by rw [← Circle.coe_mul, h, Circle.coe_one]
  rcases mul_self_eq_one_iff.mp h' with h1 | h1
  · left; exact Circle.ext (by rw [h1, Circle.coe_one])
  · right; exact Circle.ext (by rw [h1, Circle.coe_neg, Circle.coe_one])

lemma alg (ω : Circle) (N : ℕ) (hω : ω ^ N = -1) (φ : (Q → ZMod 2) → Circle) (h0 : φ 0 = 1)
    (hder : ∀ j : Q, ∃ F ∈ L Q, ∀ x,
      φ (x + Pi.single j 1) = φ x * φ (Pi.single j 1) * ω ^ (2 * F x)) :
    ∃ F ∈ L Q, ∀ x, φ x = ω ^ (F x) := by
  have hej : ∀ j : Q, ∃ c : ℤ, φ (Pi.single j 1) = ω ^ c := by
    intro j
    obtain ⟨F, -, hF⟩ := hder j
    have h1 := hF (Pi.single j 1)
    rw [ket_add_self, h0] at h1
    set e : Q → ZMod 2 := Pi.single j 1 with he
    set y := φ e * ω ^ (F e) with hy
    have hyy : y * y = 1 := by
      rw [h1, hy, mul_mul_mul_comm, ← _root_.zpow_add, ← two_mul]
    rcases circle_sq_one y hyy with h2 | h2
    · refine ⟨-F e, ?_⟩
      rw [_root_.zpow_neg]
      exact eq_inv_of_mul_eq_one_left h2
    · refine ⟨N - F e, ?_⟩
      rw [_root_.zpow_sub, zpow_natCast, hω]
      exact eq_mul_inv_of_mul_eq h2
  have key : ∀ A : Finset Q, ∃ F ∈ L Q, ∀ x, φ (restr A x) = ω ^ (F x) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨0, Submodule.zero_mem _, fun x => ?_⟩
      have : restr (∅ : Finset Q) x = 0 := by funext i; simp [restr]
      rw [this, h0]; simp
    | insert j B hj ih =>
      obtain ⟨FB, hFB, hB⟩ := ih
      obtain ⟨Fj, hFj, hdj⟩ := hder j
      obtain ⟨cj, hcj⟩ := hej j
      refine ⟨fun x => FB x + cj * chi {j} x + 2 * chi {j} x * Fj (restr B x), ?_, ?_⟩
      · have : (fun x => FB x + cj * chi {j} x + 2 * chi {j} x * Fj (restr B x))
            = FB + cj • chi {j} + (fun x => 2 * chi {j} x * Fj (restr B x)) := by
          funext x; simp [Pi.add_apply]
        rw [this]
        exact Submodule.add_mem _ (Submodule.add_mem _ hFB (Submodule.smul_mem _ _ (chi_mem _)))
          (mj_mem B j hj Fj hFj)
      · intro x
        rcases zmod2_e (x j) with hx | hx
        · have hr : restr (insert j B) x = restr B x := by
            funext i
            simp only [restr, Finset.mem_insert]
            by_cases hi : i = j
            · subst hi; simp [hj, hx]
            · simp [hi]
          have hchi : chi {j} x = 0 := by simp [chi, hx]
          rw [hr, hB]; beta_reduce; rw [hchi]; simp
        · have hr : restr (insert j B) x = restr B x + Pi.single j 1 := by
            funext i
            simp only [restr, Finset.mem_insert, Pi.add_apply]
            by_cases hi : i = j
            · subst hi; simp [hj, hx]
            · simp [hi]
          have hchi : chi {j} x = 1 := by
            simp only [chi, Finset.sum_singleton, hx]; rfl
          rw [hr, hdj, hB, hcj]; beta_reduce
          rw [hchi, mul_one, mul_one, _root_.zpow_add, _root_.zpow_add]
  obtain ⟨F, hF, hFx⟩ := key Finset.univ
  refine ⟨F, hF, fun x => ?_⟩
  rw [← hFx]
  congr 1
  funext i
  simp [restr]


lemma phase_struct (s : ℕ) : ∀ φ : DiagPhase Q, φ 0 = 1 → InHier Q (s+1) (diagOp φ) →
    ∃ F ∈ L Q, ∀ x, φ x = omegaT (s+1) ^ (F x) := by
  induction s with
  | zero =>
    intro φ h0 h
    obtain ⟨z, hz⟩ := base_case φ h0 h
    refine ⟨chi (Finset.univ.filter (fun i => z i = 1)), chi_mem _, fun x => ?_⟩
    apply Circle.ext
    rw [hz, Circle.coe_zpow, omegaT_one]
    have hd : dot2 z x = ∑ i ∈ Finset.univ.filter (fun i => z i = 1), x i := by
      rw [Finset.sum_filter, dot2]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases zmod2_e (z i) with h | h <;> simp [h]
    rw [hd, chi, sg, zpow_natCast]
  | succ s ih =>
    intro φ h0 h
    apply alg (omegaT (s+2)) (2^(s+1)) (omegaT_half s) φ h0
    intro j
    have hstep := diag_step s φ h (Pi.single j 1)
    obtain ⟨F, hF, hFx⟩ := ih _ (by simp [h0]) hstep
    refine ⟨F, hF, fun x => ?_⟩
    have h1 := hFx x
    rw [omegaT_sq s, ← zpow_natCast, ← _root_.zpow_mul] at h1
    simp only [Nat.cast_ofNat] at h1
    rw [← h1, mul_assoc (φ x), mul_inv_cancel_left, mul_comm (φ (x + Pi.single j 1)),
      mul_inv_cancel_left]


/-! ### Compilation into `CX` and `Z^{(t)}` gates -/

/-- The operator `|b⟩ ↦ |f b⟩` of a function on kets. -/
def pOp (f : Ket Q → Ket Q) : Op Q := Matrix.of fun a b => if a = f b then 1 else 0

lemma pOp_mul (f g : Ket Q → Ket Q) : pOp f * pOp g = pOp (f ∘ g) := by
  ext a b
  simp only [pOp, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g b)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

lemma pOp_id : pOp (fun b : Ket Q => b) = 1 := by
  ext a b
  simp [pOp, Matrix.one_apply]

lemma pOp_diag_pOp (G : Ket Q → Ket Q) (hG : ∀ x, G (G x) = x) (d : Ket Q → ℂ) :
    pOp G * Matrix.diagonal d * pOp G = Matrix.diagonal (fun x => d (G x)) := by
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, pOp, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (G b)]
  · rw [hG b]
    by_cases h : a = b <;> simp [h]
  · intro c _ hc
    simp [hc]
  · simp

lemma cxOp_eq (i j : Q) : cxOp i j = pOp (fun b => b + Pi.single j (b i)) := rfl

lemma ladder_prod (j : Q) : ∀ R : List Q, j ∉ R →
    (R.map (fun i => cxOp i j)).prod = pOp (fun b => b + Pi.single j (R.map b).sum) := by
  intro R
  induction R with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, List.sum_nil, Pi.single_zero, add_zero]
    exact pOp_id.symm
  | cons i R ih =>
    intro hj
    have hij : i ≠ j := fun h => hj (h ▸ List.mem_cons_self)
    rw [List.map_cons, List.prod_cons, ih (fun h => hj (List.mem_cons_of_mem _ h)), cxOp_eq,
      pOp_mul]
    congr 1
    funext b
    simp only [Function.comp_apply, List.map_cons, List.sum_cons, Pi.add_apply,
      Pi.single_apply, if_neg hij, add_zero]
    rw [add_assoc, ← Pi.single_add, add_comm (b i)]

lemma onQubitOp_diag (j : Q) (v : ZMod 2 → ℂ) :
    onQubitOp j (Matrix.diagonal v) = Matrix.diagonal (fun x : Ket Q => v (x j)) := by
  ext a b
  simp only [onQubitOp, tensorOp, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · simp
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hij : i = j
    · subst hij
      simp [hi]
    · simp [Function.update_of_ne hij, hi]

lemma Zt_pow (t a : ℕ) : Zt t ^ a =
    Matrix.diagonal (fun x : ZMod 2 => if x = 0 then 1 else ((omegaT t : ℂ) ^ a)) := by
  rw [Zt, diag1, Matrix.diagonal_pow]
  congr 1
  funext x
  simp only [Pi.pow_apply]
  split_ifs <;> simp

/-- A normalized phase compiles into a circuit with trivial `CX` skeleton. -/
def Comp (m t : ℕ) (φ : DiagPhase (Fin m)) : Prop :=
  ∃ l : List (DGate m),
      (∀ g ∈ l, ∀ i j, g = Sum.inl (i, j) → i ≠ j) ∧
      (l.map (dgateOp t)).prod = diagOp φ ∧
      ((l.filter (fun g => g.isLeft)).map (dgateOp t)).prod = 1

lemma diagOp_one : diagOp (1 : DiagPhase Q) = 1 := by
  simp [diagOp]

lemma diagOp_mul (φ ψ : DiagPhase Q) : diagOp (φ * ψ) = diagOp φ * diagOp ψ := by
  simp [diagOp, Matrix.diagonal_mul_diagonal]

lemma comp_one (m t : ℕ) : Comp m t 1 :=
  ⟨[], by simp, by simp [diagOp_one], by simp⟩

lemma comp_mul {m t : ℕ} {φ ψ : DiagPhase (Fin m)} (h1 : Comp m t φ) (h2 : Comp m t ψ) :
    Comp m t (φ * ψ) := by
  obtain ⟨l₁, c₁, p₁, s₁⟩ := h1
  obtain ⟨l₂, c₂, p₂, s₂⟩ := h2
  refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    exacts [c₁ g h, c₂ g h]
  · rw [List.map_append, List.prod_append, p₁, p₂, diagOp_mul]
  · rw [List.filter_append, List.map_append, List.prod_append, s₁, s₂, mul_one]

lemma comp_parity (m t : ℕ) (S : Finset (Fin m)) (a : ℕ) :
    Comp m t (fun x => if (∑ i ∈ S, x i) = 0 then 1 else omegaT t ^ a) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · have : (fun x : Ket (Fin m) => if (∑ i ∈ (∅ : Finset (Fin m)), x i) = 0 then (1 : Circle)
        else omegaT t ^ a) = 1 := by
      funext x
      simp
    rw [this]
    exact comp_one m t
  · set R := (S.erase j).toList with hR
    have hjR : j ∉ R := by simp [hR]
    have hRS : ∀ x : Ket (Fin m), (R.map x).sum = ∑ i ∈ S.erase j, x i := by
      intro x
      rw [hR, Finset.sum_map_toList]
    set Gf : Ket (Fin m) → Ket (Fin m) := fun b => b + Pi.single j (R.map b).sum with hGf
    have hGG : ∀ b, Gf (Gf b) = b := by
      intro b
      have hmap : R.map (Gf b) = R.map b := by
        apply List.map_congr_left
        intro i hi
        have hij : i ≠ j := fun h => hjR (h ▸ hi)
        show b i + (Pi.single j (R.map b).sum : Ket (Fin m)) i = b i
        rw [Pi.single_apply, if_neg hij, add_zero]
      show Gf b + Pi.single j (R.map (Gf b)).sum = b
      rw [hmap]
      show b + Pi.single j (R.map b).sum + Pi.single j (R.map b).sum = b
      rw [add_assoc, ← Pi.single_add, zmod2_add_self, Pi.single_zero, add_zero]
    set ladder : List (DGate m) := R.map (fun i => Sum.inl (i, j)) with hladder
    have hops : ladder.map (dgateOp t) = R.map (fun i => cxOp i j) := by
      rw [hladder, List.map_map]
      rfl
    refine ⟨ladder ++ [Sum.inr (j, a)] ++ ladder, ?_, ?_, ?_⟩
    · intro g hg i i' hgi
      subst hgi
      have hmem : (Sum.inl (i, i') : DGate m) ∈ ladder := by
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (h | h) | h
        · exact h
        · exact absurd h (by simp)
        · exact h
      obtain ⟨c, hc, hci⟩ := List.mem_map.mp hmem
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hci
      obtain ⟨rfl, rfl⟩ := hci
      exact fun h => hjR (h ▸ hc)
    · rw [List.map_append, List.map_append, List.prod_append, List.prod_append, hops,
        List.map_singleton, List.prod_singleton, ladder_prod j R hjR]
      show pOp Gf * onQubitOp j (Zt t ^ a) * pOp Gf = _
      rw [Zt_pow, onQubitOp_diag, pOp_diag_pOp Gf hGG]
      unfold diagOp
      congr 1
      funext x
      have hx : (Gf x) j = ∑ i ∈ S, x i := by
        show x j + (Pi.single j (R.map x).sum : Ket (Fin m)) j = _
        rw [Pi.single_eq_same, hRS, Finset.add_sum_erase S x hj]
      simp only [hx]
      split_ifs <;> simp
    · have hfl : (ladder ++ [Sum.inr (j, a)] ++ ladder).filter (fun g => g.isLeft) =
          ladder ++ ladder := by
        rw [List.filter_append, List.filter_append]
        have h1 : ladder.filter (fun g => g.isLeft) = ladder := by
          rw [List.filter_eq_self]
          intro g hg
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
          rfl
        rw [h1]
        simp
      rw [hfl, List.map_append, List.prod_append, hops, ladder_prod j R hjR, pOp_mul]
      have : Gf ∘ Gf = fun b => b := funext hGG
      rw [this, pOp_id]

lemma zpow_finset_sum {ι G : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, _root_.zpow_add, ih]

lemma omegaT_pow_two_pow (t : ℕ) : omegaT t ^ (2 ^ t) = 1 := by
  unfold omegaT
  rw [← Circle.exp_natCast_mul]
  have : ((2 ^ t : ℕ) : ℝ) * (2 * Real.pi / 2 ^ t) = 2 * Real.pi := by
    push_cast
    field_simp
  rw [this, Circle.exp_two_pi]

end P2M_a2e046cd

open P2M_a2e046cd in
theorem solution (m t : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) (φ : DiagPhase (Fin m))
    (hφ : φ ∈ Dtilde t (Fin m)) :
    ∃ l : List (DGate m),
      (∀ g ∈ l, ∀ i j, g = Sum.inl (i, j) → i ≠ j) ∧
      (l.map (dgateOp t)).prod = diagOp φ ∧
      ((l.filter (fun g => g.isLeft)).map (dgateOp t)).prod = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let G : Subgroup (DiagPhase (Fin m)) :=
    { carrier := {ψ | ∃ F ∈ L (Fin m), ∀ x, ψ x = omegaT (s+1) ^ (F x)}
      mul_mem' := by
        rintro ψ₁ ψ₂ ⟨F₁, hF₁, h₁⟩ ⟨F₂, hF₂, h₂⟩
        refine ⟨F₁ + F₂, Submodule.add_mem _ hF₁ hF₂, fun x => ?_⟩
        rw [Pi.mul_apply, h₁, h₂, Pi.add_apply, _root_.zpow_add]
      one_mem' := ⟨0, Submodule.zero_mem _, fun x => by simp⟩
      inv_mem' := by
        rintro ψ ⟨F, hF, h⟩
        refine ⟨-F, Submodule.neg_mem _ hF, fun x => ?_⟩
        rw [Pi.inv_apply, h, Pi.neg_apply, _root_.zpow_neg] }
  have hle : Dtilde (s+1) (Fin m) ≤ G := by
    unfold Dtilde
    rw [Subgroup.closure_le]
    rintro ψ ⟨h0, hψ⟩
    exact phase_struct s ψ h0 hψ
  obtain ⟨F, hF, hFx⟩ := hle hφ
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hF
  set N : ℕ := 2 ^ (s+1) with hN
  have hω : omegaT (s+1) ^ (N : ℤ) = 1 := by
    rw [zpow_natCast, hN, omegaT_pow_two_pow]
  have hNpos : (0 : ℤ) < N := by positivity
  let a : Finset (Fin m) → ℕ := fun S => ((f S) % (N : ℤ)).toNat
  have ha : ∀ S, omegaT (s+1) ^ (f S) = omegaT (s+1) ^ (a S) := by
    intro S
    have h1 : ((a S : ℕ) : ℤ) = f S % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hNpos.ne')
    rw [← zpow_natCast, h1]
    conv_lhs => rw [← Int.emod_add_mul_ediv (f S) N]
    rw [_root_.zpow_add, _root_.zpow_mul, hω, _root_.one_zpow, mul_one]
  have hφeq : φ = ∏ S, (fun x : Ket (Fin m) =>
      if (∑ i ∈ S, x i) = 0 then (1 : Circle) else omegaT (s+1) ^ (a S)) := by
    funext x
    rw [Finset.prod_apply, hFx x, ← hf]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [zpow_finset_sum]
    refine Finset.prod_congr rfl (fun S _ => ?_)
    rcases zmod2_e (∑ i ∈ S, x i) with h | h
    · rw [if_pos h]
      simp [chi, h]
    · rw [if_neg (by rw [h]; decide), ← ha S]
      simp only [chi, h]
      rw [show ((1 : ZMod 2).val : ℤ) = 1 from rfl, mul_one]
  have hc : Comp m (s+1) φ := by
    rw [hφeq]
    apply Finset.prod_induction _ (Comp m (s+1)) (fun _ _ => comp_mul) (comp_one _ _)
    intro S _
    exact comp_parity m (s+1) S (a S)
  exact hc

-- Prove2me | solution 1 for AutLimits.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:24:45.025357+00:00
-- url     : https://prove2.me/submissions/a8e01739-1eb7-4833-94db-d827a93e36e5

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_a5d602ad

variable {Q : Type} [Fintype Q] [DecidableEq Q]

section MatLemmas

@[simp] lemma localMat_ll (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inl j) = if i = j then V i 0 0 else 0 := rfl
@[simp] lemma localMat_lr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inr j) = if i = j then V i 0 1 else 0 := rfl
@[simp] lemma localMat_rl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inl j) = if i = j then V i 1 0 else 0 := rfl
@[simp] lemma localMat_rr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inr j) = if i = j then V i 1 1 else 0 := rfl

@[simp] lemma permMat_ll (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inl i) (Sum.inl j) = if π.symm i = j then 1 else 0 := by
  by_cases h : i = π j <;> simp [permMat, h, Equiv.symm_apply_eq]
@[simp] lemma permMat_lr (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inl i) (Sum.inr j) = 0 := by
  simp [permMat]
@[simp] lemma permMat_rl (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inr i) (Sum.inl j) = 0 := by
  simp [permMat]
@[simp] lemma permMat_rr (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inr i) (Sum.inr j) = if π.symm i = j then 1 else 0 := by
  by_cases h : i = π j <;> simp [permMat, h, Equiv.symm_apply_eq]

lemma localMat_mul (V₁ V₂ : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V₁ * localMat V₂ = localMat (fun i => V₁ i * V₂ i) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl, localMat_rr,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] <;>
    split_ifs <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma permMat_mul (π₁ π₂ : Equiv.Perm Q) : permMat π₁ * permMat π₂ = permMat (π₁ * π₂) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, permMat_ll, permMat_lr, permMat_rl, permMat_rr,
      ite_mul, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero, zero_add, Equiv.Perm.mul_def, Equiv.symm_trans_apply] <;>
    exact if_congr Iff.rfl rfl rfl

lemma localMat_permMat (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (π : Equiv.Perm Q) :
    localMat V * permMat π = permMat π * localMat (fun i => V (π i)) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl, localMat_rr,
      permMat_ll, permMat_lr, permMat_rl, permMat_rr, ite_mul, zero_mul, mul_zero, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
      Equiv.apply_symm_apply] <;>
    split_ifs <;> simp_all

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [one_apply, Equiv.Perm.one_symm] <;>
    exact if_congr Iff.rfl rfl rfl

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [one_apply]

end MatLemmas

section AutMatLemmas

lemma autMat_mul (π₁ π₂ : Equiv.Perm Q) (W₁ W₂ : Q → GL (Fin 2) (ZMod 2)) :
    autMat π₁ W₁ * autMat π₂ W₂ = autMat (π₁ * π₂) (fun i => W₁ (π₂ i) * W₂ i) := by
  simp only [autMat]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localMat _) (permMat π₂), localMat_permMat,
    Matrix.mul_assoc, localMat_mul, ← Matrix.mul_assoc, permMat_mul]
  rfl

lemma autMat_apply (π : Equiv.Perm Q) (W : Q → GL (Fin 2) (ZMod 2)) (p q : Q ⊕ Q) :
    autMat π W p q = if π.symm (qubitOf p) = qubitOf q then
      (W (qubitOf q) : Matrix (Fin 2) (Fin 2) (ZMod 2)) (bitType p) (bitType q) else 0 := by
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [autMat, mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl,
      localMat_rr, permMat_ll, permMat_lr, permMat_rl, permMat_rr, ite_mul, zero_mul, mul_zero,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero,
      zero_add, qubitOf, bitType, Sum.elim_inl, Sum.elim_inr, id] <;>
    split_ifs <;> simp_all

/-- A pair `(bit, qubit)` as an index of `Q ⊕ Q`. -/
def mk2 (x : Fin 2) (i : Q) : Q ⊕ Q := if x = 0 then Sum.inl i else Sum.inr i

omit [Fintype Q] [DecidableEq Q] in
lemma qubitOf_mk2 (x : Fin 2) (i : Q) : qubitOf (mk2 x i) = i := by
  unfold mk2; split_ifs <;> rfl

omit [Fintype Q] [DecidableEq Q] in
lemma bitType_mk2 (x : Fin 2) (i : Q) : bitType (mk2 x i) = x := by
  unfold mk2
  split_ifs with h
  · rw [h]; rfl
  · have : x = 1 := by fin_cases x <;> simp_all
    rw [this]; rfl

lemma autMat_inj {π π' : Equiv.Perm Q} {W W' : Q → GL (Fin 2) (ZMod 2)}
    (h : autMat π W = autMat π' W') : π = π' ∧ W = W' := by
  have hent : ∀ b (x y : Fin 2), (W b : Matrix (Fin 2) (Fin 2) (ZMod 2)) x y =
      if π'.symm (π b) = b then (W' b : Matrix (Fin 2) (Fin 2) (ZMod 2)) x y else 0 := by
    intro b x y
    have := congrFun (congrFun h (mk2 x (π b))) (mk2 y b)
    rw [autMat_apply, autMat_apply] at this
    simp only [qubitOf_mk2, bitType_mk2, Equiv.symm_apply_apply, if_true] at this
    exact this
  have hπ : ∀ b, π'.symm (π b) = b := by
    intro b
    by_contra hne
    have h0 : (W b : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
      ext x y
      rw [hent b x y, if_neg hne]
      rfl
    exact Units.ne_zero (W b) h0
  have hππ : π = π' := by
    ext b
    have := hπ b
    rw [Equiv.symm_apply_eq] at this
    exact this
  refine ⟨hππ, ?_⟩
  funext b
  apply Units.ext
  ext x y
  rw [hent b x y, if_pos (hπ b)]

lemma localMat_inv (V : Q → GL (Fin 2) (ZMod 2)) :
    (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ =
      localMat (fun i => (((V i)⁻¹ : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  apply Matrix.inv_eq_right_inv
  rw [localMat_mul]
  simp only [Units.mul_inv]
  exact localMat_one

lemma localMat_inv_mul (V : Q → GL (Fin 2) (ZMod 2)) :
    (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ *
      localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  rw [localMat_inv, localMat_mul]
  simp only [Units.inv_mul]
  exact localMat_one

lemma conj_autMat (V : Q → GL (Fin 2) (ZMod 2)) (π : Equiv.Perm Q) (W : Q → GL (Fin 2) (ZMod 2)) :
    localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) * autMat π W *
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ =
      autMat π (fun i => V (π i) * W i * (V i)⁻¹) := by
  rw [localMat_inv, autMat, ← Matrix.mul_assoc, localMat_permMat, Matrix.mul_assoc,
    Matrix.mul_assoc, localMat_mul, localMat_mul, autMat]
  congr 2
  funext i
  simp only [Units.val_mul, Matrix.mul_assoc]

lemma autMat_one_fun (π : Equiv.Perm Q) : autMat π (fun _ => (1 : GL (Fin 2) (ZMod 2))) = permMat π := by
  rw [autMat]
  simp only [Units.val_one]
  rw [localMat_one, Matrix.mul_one]

end AutMatLemmas

section Decomp

/-- `g` is an automorphism gate `U_π ⊗ W`. -/
def Dec (g : Sp Q) : Prop :=
  ∃ (π : Equiv.Perm Q) (W : Q → GL (Fin 2) (ZMod 2)), toBMat g = autMat π W

open Classical in
noncomputable def piOf (g : Sp Q) : Equiv.Perm Q :=
  if h : Dec g then h.choose else 1

open Classical in
noncomputable def WOf (g : Sp Q) : Q → GL (Fin 2) (ZMod 2) :=
  if h : Dec g then h.choose_spec.choose else 1

lemma spec {g : Sp Q} (h : Dec g) : toBMat g = autMat (piOf g) (WOf g) := by
  simp only [piOf, WOf, dif_pos h]
  exact h.choose_spec.choose_spec

lemma uniq {g : Sp Q} {π : Equiv.Perm Q} {W : Q → GL (Fin 2) (ZMod 2)}
    (h : toBMat g = autMat π W) : piOf g = π ∧ WOf g = W :=
  autMat_inj ((spec ⟨π, W, h⟩).symm.trans h)

lemma toBMat_one' : toBMat (1 : Sp Q) = autMat 1 (fun _ => 1) := by
  rw [autMat_one_fun, permMat_one]
  rfl

lemma toBMat_mul' (g h : Sp Q) : toBMat (g * h) = toBMat g * toBMat h := rfl

lemma dec_one : Dec (1 : Sp Q) := ⟨1, fun _ => 1, toBMat_one'⟩

lemma dec_mul {g h : Sp Q} (hg : Dec g) (hh : Dec h) : Dec (g * h) :=
  ⟨_, _, by rw [toBMat_mul', spec hg, spec hh, autMat_mul]⟩

lemma piOf_mul {g h : Sp Q} (hg : Dec g) (hh : Dec h) : piOf (g * h) = piOf g * piOf h :=
  (uniq (by rw [toBMat_mul', spec hg, spec hh, autMat_mul])).1

lemma WOf_mul {g h : Sp Q} (hg : Dec g) (hh : Dec h) (i : Q) :
    WOf (g * h) i = WOf g (piOf h i) * WOf h i := by
  rw [(uniq (by rw [toBMat_mul', spec hg, spec hh, autMat_mul])).2]

lemma piOf_one : piOf (1 : Sp Q) = 1 := (uniq toBMat_one').1

lemma WOf_one : WOf (1 : Sp Q) = fun _ => 1 := (uniq toBMat_one').2

lemma toBMat_inv_of {g : Sp Q} (hg : Dec g) :
    toBMat g⁻¹ = autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹) := by
  have h1 : toBMat g * autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹) = 1 := by
    rw [spec hg, autMat_mul, mul_inv_cancel]
    simp only [mul_inv_cancel]
    rw [← toBMat_one']
    rfl
  have h2 : toBMat g⁻¹ * toBMat g = 1 := by
    rw [← toBMat_mul', inv_mul_cancel]
    rfl
  calc toBMat g⁻¹ = toBMat g⁻¹ * (toBMat g *
        autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹)) := by rw [h1, Matrix.mul_one]
    _ = autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹) := by
        rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

lemma dec_inv {g : Sp Q} (hg : Dec g) : Dec g⁻¹ := ⟨_, _, toBMat_inv_of hg⟩

end Decomp

section Symp

lemma symp_sum (u v : BVec Q) :
    symp u v = ∑ i, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  simp only [symp, sympForm, Matrix.toBilin'_apply, omegaMat, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_apply,
    mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_add_distrib]

lemma localMat_mulVec_inl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (localMat V *ᵥ u) (Sum.inl i) = V i 0 0 * u (Sum.inl i) + V i 0 1 * u (Sum.inr i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, localMat_ll, localMat_lr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma localMat_mulVec_inr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (localMat V *ᵥ u) (Sum.inr i) = V i 1 0 * u (Sum.inl i) + V i 1 1 * u (Sum.inr i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, localMat_rl, localMat_rr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma det_eq_one (A : GL (Fin 2) (ZMod 2)) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  have h : IsUnit (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  generalize (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = d at h
  fin_cases d
  · exact absurd h not_isUnit_zero
  · rfl

lemma symp_localMat (V : Q → GL (Fin 2) (ZMod 2)) (u v : BVec Q) :
    symp (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ u)
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ v) = symp u v := by
  rw [symp_sum, symp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [localMat_mulVec_inl, localMat_mulVec_inl, localMat_mulVec_inr, localMat_mulVec_inr]
  have hd := det_eq_one (V i)
  have h2 : (2 : ZMod 2) = 0 := rfl
  set a := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0
  set c := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1
  set b := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
  set d := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1
  set x := u (Sum.inl i)
  set z := u (Sum.inr i)
  set x' := v (Sum.inl i)
  set z' := v (Sum.inr i)
  linear_combination (x * z' + z * x') * hd +
    (a * b * x * x' + c * d * z * z' + b * c * (x * z' + z * x')) * h2

end Symp

section Main

lemma GL2_pow_six (x : GL (Fin 2) (ZMod 2)) : x ^ 6 = 1 := by
  have hc : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_GL_field, ZMod.card]
    decide
  rw [← hc]
  exact pow_card_eq_one'

/-- The cocycle part: a suitable local Clifford conjugates every element of `Qg` to its
permutation part. -/
lemma exists_V (Qg : Subgroup (Sp Q)) (hdec : ∀ g ∈ Qg, Dec g)
    (hcop : Nat.Coprime (Nat.card Qg) 6) :
    ∃ V : Q → GL (Fin 2) (ZMod 2), ∀ g ∈ Qg, ∀ i, V (piOf g i) * WOf g i * (V i)⁻¹ = 1 := by
  have hpow : ∀ g ∈ Qg, g ^ Nat.card Qg = 1 := by
    intro g hg
    have := pow_card_eq_one' (G := Qg) (x := ⟨g, hg⟩)
    exact congrArg Subtype.val this
  -- stabilizers act trivially on the fibre
  have hstab : ∀ h ∈ Qg, ∀ r, piOf h r = r → WOf h r = 1 := by
    intro h hh r hr
    have hd := hdec h hh
    have key : ∀ n : ℕ, Dec (h ^ n) ∧ piOf (h ^ n) r = r ∧ WOf (h ^ n) r = (WOf h r) ^ n := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [pow_zero]; exact dec_one, by rw [pow_zero, piOf_one]; rfl, ?_⟩
        rw [pow_zero, pow_zero, WOf_one]
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨by rw [pow_succ]; exact dec_mul h1 hd, ?_, ?_⟩
        · rw [pow_succ, piOf_mul h1 hd, Equiv.Perm.mul_apply, hr, h2]
        · rw [pow_succ, WOf_mul h1 hd, hr, h3, pow_succ]
    have hN := (key (Nat.card Qg)).2.2
    rw [hpow h hh, WOf_one] at hN
    exact (pow_eq_one_iff_of_coprime hcop).mp ⟨hN.symm, GL2_pow_six _⟩
  -- the fibre element depends only on the image point
  have horb : ∀ h ∈ Qg, ∀ h' ∈ Qg, ∀ r, piOf h r = piOf h' r → WOf h r = WOf h' r := by
    intro h hh h' hh' r hr
    have hk : h⁻¹ * h' ∈ Qg := Qg.mul_mem (Qg.inv_mem hh) hh'
    have hdh := hdec h hh
    have hdi := dec_inv hdh
    have hdh' := hdec h' hh'
    have hkr : piOf (h⁻¹ * h') r = r := by
      rw [piOf_mul hdi hdh', Equiv.Perm.mul_apply, ← hr, ← Equiv.Perm.mul_apply,
        ← piOf_mul hdi hdh, inv_mul_cancel, piOf_one, Equiv.Perm.one_apply]
    have hk1 := hstab _ hk r hkr
    have hh'eq : h' = h * (h⁻¹ * h') := by group
    calc WOf h r = WOf h r * WOf (h⁻¹ * h') r := by rw [hk1, mul_one]
      _ = WOf h (piOf (h⁻¹ * h') r) * WOf (h⁻¹ * h') r := by rw [hkr]
      _ = WOf (h * (h⁻¹ * h')) r := (WOf_mul hdh (dec_mul hdi hdh') r).symm
      _ = WOf h' r := by rw [← hh'eq]
  -- orbits
  let s : Setoid Q :=
    { r := fun i j => ∃ g ∈ Qg, piOf g j = i
      iseqv :=
        { refl := fun i => ⟨1, Qg.one_mem, by rw [piOf_one]; rfl⟩
          symm := fun {i j} h => by
            obtain ⟨g, hg, h⟩ := h
            refine ⟨g⁻¹, Qg.inv_mem hg, ?_⟩
            rw [← h, ← Equiv.Perm.mul_apply, ← piOf_mul (dec_inv (hdec g hg)) (hdec g hg),
              inv_mul_cancel, piOf_one]
            rfl
          trans := fun {i j l} h1 h2 => by
            obtain ⟨g, hg, h1⟩ := h1
            obtain ⟨g', hg', h2⟩ := h2
            refine ⟨g * g', Qg.mul_mem hg hg', ?_⟩
            rw [piOf_mul (hdec g hg) (hdec g' hg'), Equiv.Perm.mul_apply, h2, h1] } }
  let rep : Q → Q := fun i => (Quotient.mk s i).out
  have hrep : ∀ i, ∃ g ∈ Qg, piOf g (rep i) = i := fun i =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s i)).symm
  have hrep_eq : ∀ g ∈ Qg, ∀ i, rep (piOf g i) = rep i := by
    intro g hg i
    have : Quotient.mk s (piOf g i) = Quotient.mk s i := Quotient.sound ⟨g, hg, rfl⟩
    show (Quotient.mk s (piOf g i)).out = (Quotient.mk s i).out
    rw [this]
  choose hOf hOf_mem hOf_spec using hrep
  refine ⟨fun i => (WOf (hOf i) (rep i))⁻¹, ?_⟩
  intro g hg i
  have hr : rep (piOf g i) = rep i := hrep_eq g hg i
  have h1a : piOf (hOf (piOf g i)) (rep i) = piOf g i := by
    rw [← hr]
    exact hOf_spec _
  have h1b : piOf (g * hOf i) (rep i) = piOf g i := by
    rw [piOf_mul (hdec g hg) (hdec _ (hOf_mem i)), Equiv.Perm.mul_apply, hOf_spec]
  have hW := horb _ (hOf_mem (piOf g i)) _ (Qg.mul_mem hg (hOf_mem i)) (rep i) (h1a.trans h1b.symm)
  rw [WOf_mul (hdec g hg) (hdec _ (hOf_mem i)), hOf_spec] at hW
  show (WOf (hOf (piOf g i)) (rep (piOf g i)))⁻¹ * WOf g i * ((WOf (hOf i) (rep i))⁻¹)⁻¹ = 1
  rw [hr, hW]
  group

end Main

section Reduction

/-! ### The symplectic form -/

lemma smul_def (M : Sp Q) (v : BVec Q) : M • v = toBMat M *ᵥ v := rfl

lemma symp_apply (v w : BVec Q) : symp v w = v ⬝ᵥ (omegaMat Q *ᵥ w) := by
  simp only [symp, sympForm, Matrix.toBilin'_apply']

lemma symp_eq (u w : BVec Q) :
    symp u w = xPart u ⬝ᵥ zPart w + zPart u ⬝ᵥ xPart w := by
  simp only [symp, sympForm, omegaMat, Matrix.toBilin'_apply']
  rw [Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, xPart, zPart]

lemma omegaMat_transpose (ι : Type) [DecidableEq ι] : (omegaMat ι)ᵀ = omegaMat ι := by
  simp [omegaMat, Matrix.fromBlocks_transpose]

lemma omegaMat_apply {ι : Type} [DecidableEq ι] (c d : ι ⊕ ι) :
    omegaMat ι c d = if d = Sum.swap c then 1 else 0 := by
  rcases c with i | i <;> rcases d with j | j <;>
    simp [omegaMat, Matrix.one_apply, eq_comm]

lemma symp_comm (v w : BVec Q) : symp v w = symp w v := by
  rw [symp_apply, symp_apply, dotProduct_mulVec, ← mulVec_transpose, omegaMat_transpose,
    dotProduct_comm]

lemma J_eq_omega (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix.J ι (ZMod 2) = omegaMat ι := by
  have h : (-1 : Matrix ι ι (ZMod 2)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.neg_apply, Matrix.one_apply_eq]
      decide
    · simp [hij]
  simp only [Matrix.J, omegaMat, h]

lemma symp_mulVec (M : Sp Q) (v w : BVec Q) :
    symp (toBMat M *ᵥ v) (toBMat M *ᵥ w) = symp v w := by
  have hM : (toBMat M)ᵀ * omegaMat Q * toBMat M = omegaMat Q := by
    rw [← J_eq_omega]; exact SymplecticGroup.mem_iff'.1 M.2
  rw [symp_apply, symp_apply]
  calc (toBMat M *ᵥ v) ⬝ᵥ (omegaMat Q *ᵥ (toBMat M *ᵥ w))
      = (v ᵥ* ((toBMat M)ᵀ * omegaMat Q * toBMat M)) ⬝ᵥ w := by
        rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, Matrix.mul_assoc]
    _ = v ⬝ᵥ (omegaMat Q *ᵥ w) := by rw [hM, dotProduct_mulVec]

lemma symp_add_left (u v w : BVec Q) : symp (u + v) w = symp u w + symp v w :=
  LinearMap.map_add₂ _ _ _ _

lemma symp_add_right (u v w : BVec Q) : symp u (v + w) = symp u v + symp u w :=
  map_add (sympForm Q u) _ _

lemma symp_smul_left (c : ZMod 2) (u w : BVec Q) : symp (c • u) w = c * symp u w :=
  LinearMap.map_smul₂ _ _ _ _

lemma symp_smul_right (c : ZMod 2) (u w : BVec Q) : symp u (c • w) = c * symp u w :=
  map_smul (sympForm Q u) _ _

lemma symp_sum_left {ι : Type} (s : Finset ι) (f : ι → BVec Q) (w : BVec Q) :
    symp (∑ i ∈ s, f i) w = ∑ i ∈ s, symp (f i) w :=
  LinearMap.map_sum₂ _ _ _ _

lemma symp_sum_right {ι : Type} (s : Finset ι) (u : BVec Q) (f : ι → BVec Q) :
    symp u (∑ i ∈ s, f i) = ∑ i ∈ s, symp u (f i) :=
  map_sum (sympForm Q u) _ _

lemma mem_sympPerp {U : Submodule (ZMod 2) (BVec Q)} {v : BVec Q} :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symp u v = 0 := by
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma sympForm_nondeg : (sympForm Q).Nondegenerate := by
  unfold sympForm
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  rw [← J_eq_omega]
  exact (Matrix.isUnit_det_J Q (ZMod 2)).ne_zero

lemma finrank_sympPerp (U : Submodule (ZMod 2) (BVec Q)) :
    Module.finrank (ZMod 2) (sympPerp U) =
      2 * Fintype.card Q - Module.finrank (ZMod 2) U := by
  unfold sympPerp
  rw [LinearMap.BilinForm.finrank_orthogonal sympForm_nondeg]
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

lemma finrank_BVec : Module.finrank (ZMod 2) (BVec Q) = 2 * Fintype.card Q := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

/-! ### Decomposition of `C^⊥` along a logical basis -/

variable {k : ℕ}

/-- Coordinates of a vector against a logical basis. -/
def coordMap {C : StabilizerCode Q k} (L : LogicalBasis C) :
    BVec Q →ₗ[ZMod 2] (Fin k ⊕ Fin k → ZMod 2) where
  toFun u := fun c => symp u (L.vec (Sum.swap c))
  map_add' u v := by
    funext c
    simp only [Pi.add_apply, symp_add_left]
  map_smul' a u := by
    funext c
    simp only [Pi.smul_apply, symp_smul_left, smul_eq_mul, RingHom.id_apply]

lemma coordMap_apply {C : StabilizerCode Q k} (L : LogicalBasis C) (u : BVec Q)
    (c : Fin k ⊕ Fin k) : coordMap L u c = symp u (L.vec (Sum.swap c)) := rfl

/-- Linear combinations of a logical basis. -/
def combMap {C : StabilizerCode Q k} (L : LogicalBasis C) :
    (Fin k ⊕ Fin k → ZMod 2) →ₗ[ZMod 2] BVec Q :=
  Fintype.linearCombination (ZMod 2) L.vec

lemma combMap_apply {C : StabilizerCode Q k} (L : LogicalBasis C) (α : Fin k ⊕ Fin k → ZMod 2) :
    combMap L α = ∑ c, α c • L.vec c := rfl

lemma coord_comb {C : StabilizerCode Q k} (L : LogicalBasis C) (α : Fin k ⊕ Fin k → ZMod 2) :
    coordMap L (combMap L α) = α := by
  funext c
  rw [coordMap_apply, combMap_apply, symp_sum_left]
  simp only [symp_smul_left, L.symp_vec, omegaMat_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hdc
    rw [if_neg, mul_zero]
    intro h
    apply hdc
    have := congrArg Sum.swap h
    simpa using this.symm
  · simp

lemma comb_mem {C : StabilizerCode Q k} (L : LogicalBasis C) (α : Fin k ⊕ Fin k → ZMod 2) :
    combMap L α ∈ sympPerp C.space := by
  rw [combMap_apply]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (L.mem_perp c)

lemma space_le_perp (C : StabilizerCode Q k) : C.space ≤ sympPerp C.space :=
  fun v hv => mem_sympPerp.2 fun u hu => C.isotropic u hu v hv

lemma space_le_ker {C : StabilizerCode Q k} (L : LogicalBasis C) :
    C.space ≤ LinearMap.ker (coordMap L) := by
  intro u hu
  rw [LinearMap.mem_ker]
  funext c
  rw [coordMap_apply]
  exact (mem_sympPerp.1 (L.mem_perp _)) u hu

lemma perp_inf_ker {C : StabilizerCode Q k} (L : LogicalBasis C) :
    sympPerp C.space ⊓ LinearMap.ker (coordMap L) = C.space := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_inf (space_le_perp C) (space_le_ker L))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (sympPerp C.space)
    (LinearMap.ker (coordMap L))
  have htop : sympPerp C.space ⊔ LinearMap.ker (coordMap L) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = combMap L (coordMap L v) + (v - combMap L (coordMap L v)) := by abel
    rw [hv]
    refine Submodule.add_mem_sup (comb_mem L _) ?_
    rw [LinearMap.mem_ker, map_sub, coord_comb, sub_self]
  rw [htop, finrank_top, finrank_BVec (Q := Q), finrank_sympPerp] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (coordMap L)
  have hrange : LinearMap.range (coordMap L) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro α
    exact ⟨combMap L α, coord_comb L α⟩
  have h3 : Module.finrank (ZMod 2) (Fin k ⊕ Fin k → ZMod 2) = 2 * k := by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]
  rw [hrange, finrank_top, h3, finrank_BVec (Q := Q)] at h2
  have h4 := C.finrank_add
  have h5 := Submodule.finrank_le (sympPerp C.space ⊓ LinearMap.ker (coordMap L))
  omega

lemma decomp {C : StabilizerCode Q k} (L : LogicalBasis C) (u : BVec Q)
    (hu : u ∈ sympPerp C.space) : u - combMap L (coordMap L u) ∈ C.space := by
  rw [← perp_inf_ker L]
  refine ⟨Submodule.sub_mem _ hu (comb_mem L _), ?_⟩
  change u - combMap L (coordMap L u) ∈ LinearMap.ker (coordMap L)
  rw [LinearMap.mem_ker, map_sub, coord_comb, sub_self]


/-! ### Perps, coordinates and symplectic reduction -/

lemma sympPerp_sup (A B : Submodule (ZMod 2) (BVec Q)) :
    sympPerp (A ⊔ B) = sympPerp A ⊓ sympPerp B := by
  ext w
  simp only [Submodule.mem_inf, mem_sympPerp]
  constructor
  · intro h
    exact ⟨fun u hu => h u (Submodule.mem_sup_left hu), fun u hu => h u (Submodule.mem_sup_right hu)⟩
  · rintro ⟨hA, hB⟩ u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
    rw [symp_add_left, hA a ha, hB b hb, add_zero]

lemma le_sympPerp_sympPerp (A : Submodule (ZMod 2) (BVec Q)) : A ≤ sympPerp (sympPerp A) := by
  intro a ha
  rw [mem_sympPerp]
  intro w hw
  rw [symp_comm]
  exact (mem_sympPerp.1 hw) a ha

lemma sympPerp_sympPerp (A : Submodule (ZMod 2) (BVec Q)) : sympPerp (sympPerp A) = A := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_sympPerp_sympPerp A)
  rw [finrank_sympPerp, finrank_sympPerp]
  have := Submodule.finrank_le A
  rw [finrank_BVec] at this
  omega

lemma symp_comb {C : StabilizerCode Q k} (L : LogicalBasis C) (α β : Fin k ⊕ Fin k → ZMod 2) :
    symp (combMap L α) (combMap L β) = symp α β := by
  rw [combMap_apply, combMap_apply, symp_sum_left]
  simp only [symp_smul_left, symp_sum_right, symp_smul_right, L.symp_vec]
  rw [symp_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma symp_coord {C : StabilizerCode Q k} (L : LogicalBasis C) (u w : BVec Q)
    (hu : u ∈ sympPerp C.space) (hw : w ∈ sympPerp C.space) :
    symp (coordMap L u) (coordMap L w) = symp u w := by
  have hsu := decomp L u hu
  have hsw := decomp L w hw
  have eu : u = combMap L (coordMap L u) + (u - combMap L (coordMap L u)) := by abel
  have ew : w = combMap L (coordMap L w) + (w - combMap L (coordMap L w)) := by abel
  set su := u - combMap L (coordMap L u) with hsu_def
  set sw := w - combMap L (coordMap L w) with hsw_def
  have h1 : symp (combMap L (coordMap L u)) sw = 0 := by
    rw [symp_comm]
    exact (mem_sympPerp.1 (comb_mem L _)) sw hsw
  have h2 : symp su (combMap L (coordMap L w)) = 0 := (mem_sympPerp.1 (comb_mem L _)) su hsu
  have h3 : symp su sw = 0 := C.isotropic su hsu sw hsw
  calc symp (coordMap L u) (coordMap L w)
      = symp (combMap L (coordMap L u)) (combMap L (coordMap L w)) := (symp_comb L _ _).symm
    _ = symp (combMap L (coordMap L u) + su) (combMap L (coordMap L w) + sw) := by
        rw [symp_add_left, symp_add_right, symp_add_right, h1, h2, h3]
        ring
    _ = symp u w := by rw [← eu, ← ew]

lemma coord_mul {C : StabilizerCode Q k} (L : LogicalBasis C) (M : BMat Q)
    (hM : ∀ v ∈ C.space, M *ᵥ v ∈ C.space) (u : BVec Q) (hu : u ∈ sympPerp C.space) :
    coordMap L (M *ᵥ u) = logicalMat L M *ᵥ coordMap L u := by
  have hs := decomp L u hu
  have hMu : M *ᵥ u = M *ᵥ combMap L (coordMap L u) + M *ᵥ (u - combMap L (coordMap L u)) := by
    rw [← Matrix.mulVec_add, add_sub_cancel]
  funext c
  rw [hMu, map_add, Pi.add_apply]
  have h0 : coordMap L (M *ᵥ (u - combMap L (coordMap L u))) c = 0 := by
    rw [coordMap_apply]
    exact (mem_sympPerp.1 (L.mem_perp _)) _ (hM _ hs)
  rw [h0, add_zero, coordMap_apply, combMap_apply, Matrix.mulVec_sum, symp_sum_left]
  simp only [Matrix.mulVec_smul, symp_smul_left]
  simp only [Matrix.mulVec, dotProduct, logicalMat, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [coordMap_apply]
  ring

lemma reduction {C : StabilizerCode Q k} (L : LogicalBasis C) (Λ : Submodule (ZMod 2) (BVec Q))
    (hiso : ∀ u ∈ Λ, ∀ v ∈ Λ, symp u v = 0) (hco : ∀ w, (∀ u ∈ Λ, symp u w = 0) → w ∈ Λ) :
    IsLagrangian ((Λ ⊓ sympPerp C.space).map (coordMap L)) ∧
      Module.finrank (ZMod 2) ((Λ ⊓ sympPerp C.space).map (coordMap L)) = k := by
  set Λ' := (Λ ⊓ sympPerp C.space).map (coordMap L) with hΛ'
  have hLperp : sympPerp Λ = Λ := by
    ext w
    rw [mem_sympPerp]
    exact ⟨hco w, fun hw u hu => hiso u hu w hw⟩
  have hiso' : ∀ α ∈ Λ', ∀ β ∈ Λ', symp α β = 0 := by
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    rw [symp_coord L u w hu2 hw2]
    exact hiso u hu1 w hw1
  have hco' : sympPerp Λ' ≤ Λ' := by
    intro β hβ
    rw [mem_sympPerp] at hβ
    have hwC : combMap L β ∈ sympPerp C.space := comb_mem L β
    have hcw : coordMap L (combMap L β) = β := coord_comb L β
    have hw : combMap L β ∈ sympPerp (Λ ⊓ sympPerp C.space) := by
      rw [mem_sympPerp]
      intro u hu
      rw [← symp_coord L u _ hu.2 hwC, hcw]
      exact hβ _ ⟨u, hu, rfl⟩
    have heq : sympPerp (Λ ⊓ sympPerp C.space) = Λ ⊔ C.space := by
      rw [← sympPerp_sympPerp (Λ ⊔ C.space), sympPerp_sup, hLperp]
    rw [heq] at hw
    obtain ⟨l, hl, c, hc, hlc⟩ := Submodule.mem_sup.1 hw
    have hl' : l = combMap L β - c := by rw [← hlc]; abel
    refine ⟨l, ⟨hl, ?_⟩, ?_⟩
    · rw [hl']
      exact Submodule.sub_mem _ hwC (space_le_perp C hc)
    · have hc0 : coordMap L c = 0 := space_le_ker L hc
      rw [hl', map_sub, hcw, hc0, sub_zero]
  have hle' : Λ' ≤ sympPerp Λ' := by
    intro α hα
    rw [mem_sympPerp]
    intro β hβ
    exact hiso' β hβ α hα
  have heq' : sympPerp Λ' = Λ' := le_antisymm hco' hle'
  have hfin : Module.finrank (ZMod 2) Λ' = k := by
    have h1 : Module.finrank (ZMod 2) Λ' = 2 * k - Module.finrank (ZMod 2) Λ' := by
      have h := finrank_sympPerp Λ'
      rw [heq', Fintype.card_fin] at h
      exact h
    have h2 : Module.finrank (ZMod 2) Λ' ≤ 2 * k := by
      have h := Submodule.finrank_le Λ'
      rw [finrank_BVec, Fintype.card_fin] at h
      exact h
    omega
  refine ⟨⟨hiso', fun W hW hWiso => ?_⟩, hfin⟩
  apply le_antisymm _ hW
  intro x hx
  apply hco'
  rw [mem_sympPerp]
  intro α hα
  exact hWiso α (hW hα) x hx

end Reduction

section Gates

lemma permMat_mulVec_inl (π : Equiv.Perm Q) (v : BVec Q) (i : Q) :
    (permMat π *ᵥ v) (Sum.inl i) = v (Sum.inl (π.symm i)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, permMat_ll, permMat_lr, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]

lemma permMat_mulVec_inr (π : Equiv.Perm Q) (v : BVec Q) (i : Q) :
    (permMat π *ᵥ v) (Sum.inr i) = v (Sum.inr (π.symm i)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, permMat_rl, permMat_rr, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add]

lemma symp_permMat (π : Equiv.Perm Q) (u v : BVec Q) :
    symp (permMat π *ᵥ u) (permMat π *ᵥ v) = symp u v := by
  rw [symp_sum, symp_sum]
  simp only [permMat_mulVec_inl, permMat_mulVec_inr]
  exact Equiv.sum_comp π.symm
    (fun i => u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i))

lemma mem_Sp_of_symp (M : BMat Q) (h : ∀ v w, symp (M *ᵥ v) (M *ᵥ w) = symp v w) :
    M ∈ Matrix.symplecticGroup Q (ZMod 2) := by
  rw [SymplecticGroup.mem_iff', J_eq_omega]
  ext p q
  have key := h (Pi.single p 1) (Pi.single q 1)
  simp only [symp_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq] at key
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← key]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma autMat_mem_Sp (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) :
    autMat π V ∈ Matrix.symplecticGroup Q (ZMod 2) := by
  apply mem_Sp_of_symp
  intro v w
  rw [autMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, symp_permMat, symp_localMat]

/-- The X Lagrangian as a submodule. -/
def Xsub (Q : Type) : Submodule (ZMod 2) (BVec Q) where
  carrier := {v | ∀ i, v (Sum.inr i) = 0}
  add_mem' := by
    intro a b ha hb i
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Pi.add_apply, ha i, hb i, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := by
    intro c v hv i
    simp only [Set.mem_setOf_eq] at hv ⊢
    rw [Pi.smul_apply, hv i, smul_zero]

lemma mem_Xsub {v : BVec Q} : v ∈ Xsub Q ↔ ∀ i, v (Sum.inr i) = 0 := Iff.rfl

lemma Xsub_iso : ∀ u ∈ Xsub Q, ∀ v ∈ Xsub Q, symp u v = 0 := by
  intro u hu v hv
  rw [symp_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mem_Xsub.1 hu i, mem_Xsub.1 hv i]
  ring

lemma Xsub_co (w : BVec Q) (hw : ∀ u ∈ Xsub Q, symp u w = 0) : w ∈ Xsub Q := by
  intro i
  have := hw (Pi.single (Sum.inl i) 1) (by intro j; simp)
  rw [symp_sum] at this
  simpa [Pi.single_apply] using this

lemma permMat_Xsub (π : Equiv.Perm Q) (v : BVec Q) (hv : v ∈ Xsub Q) :
    permMat π *ᵥ v ∈ Xsub Q := by
  intro i
  rw [permMat_mulVec_inr]
  exact hv _

end Gates

lemma smul_closed_pow {k : ℕ} (S : Set (BVec (Fin k))) (h : Sp (Fin k))
    (hS : ∀ α ∈ S, h • α ∈ S) : ∀ j : ℕ, ∀ α ∈ S, (h ^ j) • α ∈ S := by
  intro j
  induction j with
  | zero => intro α hα; simpa using hα
  | succ j ih =>
    intro α hα
    rw [pow_succ, mul_smul]
    exact ih _ (hS α hα)

end P2M_a5d602ad

open P2M_a5d602ad

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : StabilizerCode Q k)
    (L : LogicalBasis C) (Sg : Sp (Fin k)) (hSg : Sg ∈ logicalActions L (autGates Q))
    (hcop : Nat.Coprime (orderOf Sg) 6) :
    ∃ Λ : Submodule (ZMod 2) (BVec (Fin k)), IsLagrangian Λ ∧ Module.finrank (ZMod 2) Λ = k ∧
      Sg • (Λ : Set (BVec (Fin k))) = Λ := by
  obtain ⟨M, ⟨π, V, rfl⟩, hpres, hSgM⟩ := hSg
  set g : Sp Q := ⟨autMat π V, autMat_mem_Sp π V⟩ with hg
  have hgdec : Dec g := ⟨π, V, rfl⟩
  have hgM : toBMat g = autMat π V := rfl
  -- `g` preserves `C` and `C^⊥`
  have hgC : ∀ v ∈ C.space, toBMat g *ᵥ v ∈ C.space := by
    intro v hv
    have : Matrix.toLin' (autMat π V) v ∈ C.space.map (Matrix.toLin' (autMat π V)) :=
      Submodule.mem_map_of_mem hv
    rw [hpres] at this
    exact this
  have hgCs : ∀ u ∈ C.space, ∃ u' ∈ C.space, toBMat g *ᵥ u' = u := by
    intro u hu
    rw [← hpres] at hu
    obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hu
    exact ⟨u', hu', rfl⟩
  have hgCp : ∀ v ∈ sympPerp C.space, toBMat g *ᵥ v ∈ sympPerp C.space := by
    intro v hv
    rw [mem_sympPerp] at hv ⊢
    intro u hu
    obtain ⟨u', hu', rfl⟩ := hgCs u hu
    rw [symp_mulVec]
    exact hv u' hu'
  -- powers of `g` and their logical actions
  have hpow : ∀ n : ℕ, (∀ v ∈ sympPerp C.space, toBMat (g ^ n) *ᵥ v ∈ sympPerp C.space) ∧
      ∀ u ∈ sympPerp C.space,
        coordMap L (toBMat (g ^ n) *ᵥ u) = toBMat (Sg ^ n) *ᵥ coordMap L u := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun v hv => ?_, fun u hu => ?_⟩
      · simpa using hv
      · simp
    | succ n ih =>
      refine ⟨fun v hv => ?_, fun u hu => ?_⟩
      · rw [pow_succ, toBMat_mul', ← Matrix.mulVec_mulVec]
        exact ih.1 _ (hgCp v hv)
      · rw [pow_succ, toBMat_mul', ← Matrix.mulVec_mulVec, ih.2 _ (hgCp u hu),
          coord_mul L (toBMat g) hgC u hu, pow_succ]
        rw [show toBMat (Sg ^ n * Sg) = toBMat (Sg ^ n) * toBMat Sg from rfl,
          ← Matrix.mulVec_mulVec, hSgM]
  -- the exponent `a` killing the `{2,3}`-part of the order of `g`
  set o := orderOf g with ho
  have ho0 : o ≠ 0 := (orderOf_pos g).ne'
  set a := 2 ^ (o.factorization 2) * 3 ^ (o.factorization 3) with ha
  have ha0 : a ≠ 0 := by positivity
  have hadvd : a ∣ o := by
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.pow _ _ (by norm_num)
    · exact Nat.ordProj_dvd o 2
    · exact Nat.ordProj_dvd o 3
  have hoa : o = a * (o / a) := (Nat.mul_div_cancel' hadvd).symm
  have hord : orderOf (g ^ a) = o / a := orderOf_pow_of_dvd ha0 hadvd
  have hcop' : Nat.Coprime (orderOf (g ^ a)) 6 := by
    rw [hord, show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right]
    constructor
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      rintro ⟨c, hc⟩
      apply Nat.pow_succ_factorization_not_dvd ho0 Nat.prime_two
      refine ⟨3 ^ (o.factorization 3) * c, ?_⟩
      calc o = a * (o / a) := hoa
        _ = 2 ^ (o.factorization 2 + 1) * (3 ^ (o.factorization 3) * c) := by
          rw [hc, ha, pow_succ]
          ring
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      rintro ⟨c, hc⟩
      apply Nat.pow_succ_factorization_not_dvd ho0 Nat.prime_three
      refine ⟨2 ^ (o.factorization 2) * c, ?_⟩
      calc o = a * (o / a) := hoa
        _ = 3 ^ (o.factorization 3 + 1) * (2 ^ (o.factorization 2) * c) := by
          rw [hc, ha, pow_succ]
          ring
  have hcopa : Nat.Coprime a (orderOf Sg) := by
    have h2 : Nat.Coprime 2 (orderOf Sg) :=
      (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hcop).symm
    have h3 : Nat.Coprime 3 (orderOf Sg) :=
      (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 6) hcop).symm
    exact Nat.Coprime.mul (Nat.Coprime.pow_left _ h2) (Nat.Coprime.pow_left _ h3)
  -- Lemma 16: a local Clifford conjugates `g ^ a` to a pure permutation
  set g' := g ^ a with hg'
  let DS : Subgroup (Sp Q) :=
    { carrier := {h | Dec h}
      mul_mem' := fun ha hb => dec_mul ha hb
      one_mem' := dec_one
      inv_mem' := fun ha => dec_inv ha }
  have hdecSub : ∀ h ∈ Subgroup.zpowers g', Dec h := by
    have hle : Subgroup.zpowers g' ≤ DS := Subgroup.zpowers_le.mpr (DS.pow_mem hgdec a)
    intro h hh
    exact hle hh
  obtain ⟨V', hV'⟩ := exists_V (Subgroup.zpowers g') hdecSub
    (by rw [Nat.card_zpowers]; exact hcop')
  set D := localMat (fun i => (V' i : Matrix (Fin 2) (Fin 2) (ZMod 2))) with hD
  have hg'dec : Dec g' := hdecSub g' (Subgroup.mem_zpowers g')
  have hconj : D * toBMat g' * D⁻¹ = permMat (piOf g') := by
    rw [spec hg'dec, hD, conj_autMat]
    have : (fun i => V' (piOf g' i) * WOf g' i * (V' i)⁻¹) = fun _ => 1 := by
      funext i
      exact hV' g' (Subgroup.mem_zpowers g') i
    rw [this, autMat_one_fun]
  have hDg : D * toBMat g' = permMat (piOf g') * D := by
    rw [← hconj, Matrix.mul_assoc (D * toBMat g'), hD, localMat_inv_mul, Matrix.mul_one]
  -- the physical Lagrangian `D⁻¹ X`
  set Λp : Submodule (ZMod 2) (BVec Q) := (Xsub Q).comap (Matrix.toLin' D) with hΛp
  have hmemΛ : ∀ v, v ∈ Λp ↔ D *ᵥ v ∈ Xsub Q := fun v => Iff.rfl
  have hisoΛ : ∀ u ∈ Λp, ∀ v ∈ Λp, symp u v = 0 := by
    intro u hu v hv
    rw [← symp_localMat V' u v]
    exact Xsub_iso _ ((hmemΛ u).1 hu) _ ((hmemΛ v).1 hv)
  set Dinv := localMat (fun i => (((V' i)⁻¹ : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)))
    with hDinv
  have hDDinv : D * Dinv = 1 := by
    rw [hD, hDinv, localMat_mul]
    simp only [Units.mul_inv]
    exact localMat_one
  have hcoΛ : ∀ w, (∀ u ∈ Λp, symp u w = 0) → w ∈ Λp := by
    intro w hw
    rw [hmemΛ]
    apply Xsub_co
    intro x hx
    have hx' : Dinv *ᵥ x ∈ Λp := by
      rw [hmemΛ, Matrix.mulVec_mulVec, hDDinv, Matrix.one_mulVec]
      exact hx
    have h := hw _ hx'
    rw [← symp_localMat V' (Dinv *ᵥ x) w] at h
    rw [← hD, Matrix.mulVec_mulVec, hDDinv, Matrix.one_mulVec] at h
    exact h
  have hpresΛ : ∀ v ∈ Λp, toBMat g' *ᵥ v ∈ Λp := by
    intro v hv
    rw [hmemΛ, Matrix.mulVec_mulVec, hDg, ← Matrix.mulVec_mulVec]
    exact permMat_Xsub _ _ ((hmemΛ v).1 hv)
  -- symplectic reduction
  obtain ⟨hlag, hdim⟩ := reduction L Λp hisoΛ hcoΛ
  refine ⟨(Λp ⊓ sympPerp C.space).map (coordMap L), hlag, hdim, ?_⟩
  set Λ' := (Λp ⊓ sympPerp C.space).map (coordMap L) with hΛ'
  have hstepA : ∀ α ∈ (Λ' : Set (BVec (Fin k))), (Sg ^ a) • α ∈ (Λ' : Set (BVec (Fin k))) := by
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine ⟨toBMat (g ^ a) *ᵥ u, ⟨hpresΛ u hu1, (hpow a).1 u hu2⟩, ?_⟩
    rw [(hpow a).2 u hu2]
    rfl
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (Sg ^ a) ^ b = Sg := by
    by_cases hN : orderOf Sg = 1
    · refine ⟨0, ?_⟩
      rw [pow_zero, orderOf_eq_one_iff.mp hN]
    · have hN1 : 1 < orderOf Sg := by
        have := orderOf_pos Sg
        omega
      obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopa hN1
      refine ⟨b, ?_⟩
      rw [← pow_mul, ← pow_mod_orderOf, hb, pow_one]
  have hSgmem : ∀ α ∈ (Λ' : Set (BVec (Fin k))), Sg • α ∈ (Λ' : Set (BVec (Fin k))) := by
    intro α hα
    rw [← hb]
    exact smul_closed_pow _ _ hstepA b α hα
  have hSginv : ∀ α ∈ (Λ' : Set (BVec (Fin k))), Sg⁻¹ • α ∈ (Λ' : Set (BVec (Fin k))) := by
    have hinv : Sg ^ (orderOf Sg - 1) = Sg⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos Sg), pow_orderOf_eq_one]
    intro α hα
    rw [← hinv]
    exact smul_closed_pow _ _ hSgmem _ α hα
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hSgmem y hy
  · intro hx
    exact ⟨Sg⁻¹ • x, hSginv x hx, smul_inv_smul Sg x⟩

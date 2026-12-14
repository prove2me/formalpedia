-- Prove2me | solution 1 for AutLimits.corollary_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:06:32.212877+00:00
-- url     : https://prove2.me/submissions/55e5b37b-f4e5-4482-8065-995479a046d4

import Mathlib
import Definitions.hex_28.hex_1b.Def_AutLimits_Constructions

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_b89153f9

section General

variable {Q : Type} [Fintype Q] [DecidableEq Q]

@[simp] lemma localMat_ll (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inl j) = if i = j then V i 0 0 else 0 := rfl
@[simp] lemma localMat_lr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inr j) = if i = j then V i 0 1 else 0 := rfl
@[simp] lemma localMat_rl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inl j) = if i = j then V i 1 0 else 0 := rfl
@[simp] lemma localMat_rr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inr j) = if i = j then V i 1 1 else 0 := rfl

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [permMat, one_apply]

lemma symp_apply (u v : BVec Q) :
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

/-- Every single-qubit factor lies in `{I, S}`: `a = d = 1`, `c = 0`. -/
def IsIS (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) : Prop :=
  ∀ q, V q 0 0 = 1 ∧ V q 0 1 = 0 ∧ V q 1 1 = 1

lemma localMat_fix {V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)} (hV : IsIS V) {u : BVec Q}
    (hu : ∀ q, u (Sum.inl q) = 0) : localMat V *ᵥ u = u := by
  funext p
  rcases p with q | q
  · rw [localMat_mulVec_inl, (hV q).1, (hV q).2.1, hu q]; ring
  · rw [localMat_mulVec_inr, (hV q).2.2, hu q]; ring

lemma symp_localMat {V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)} (hV : IsIS V) (v w : BVec Q) :
    symp (localMat V *ᵥ v) w = symp v w + ∑ q, V q 1 0 * v (Sum.inl q) * w (Sum.inl q) := by
  rw [symp_apply, symp_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [localMat_mulVec_inl, localMat_mulVec_inr, (hV q).1, (hV q).2.1, (hV q).2.2]
  ring

end General

section Low

variable {k : ℕ}

/-- `[[I, 0], [B, I]]`. -/
def low (B : Matrix (Fin k) (Fin k) (ZMod 2)) : BMat (Fin k) := fromBlocks 1 0 B 1

lemma low_mul (B B' : Matrix (Fin k) (Fin k) (ZMod 2)) : low B * low B' = low (B + B') := by
  simp [low, fromBlocks_multiply, add_comm]

lemma low_zero : low (0 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
  simp [low, fromBlocks_one]

lemma low_mem {B : Matrix (Fin k) (Fin k) (ZMod 2)} (hB : Bᵀ = B) :
    low B ∈ symplecticGroup (Fin k) (ZMod 2) := by
  rw [low, SymplecticGroup.fromBlocks_mem_iff]
  simp [hB]

lemma low_mulVec {B : Matrix (Fin k) (Fin k) (ZMod 2)} {v : BVec (Fin k)}
    (hv : ∀ i, v (Sum.inl i) = 0) : low B *ᵥ v = v := by
  funext p
  rcases p with i | i <;> simp [low, mulVec, dotProduct, Fintype.sum_sum_type, hv, one_apply]

lemma single_apply' (i j : Fin k) (c : ZMod 2) (m l : Fin k) :
    single i j c m l = if m = i ∧ l = j then c else 0 := by
  rw [single_apply]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

end Low

section HEdgeSec

variable {k : ℕ}

/-- The vertex qubit `{a}`. -/
def sing (a : Fin k) : HEdge k 2 := ⟨{a}, by simp⟩

/-- The qubit `{a, b}`. -/
def pr (a b : Fin k) : HEdge k 2 :=
  ⟨{a, b}, Finset.card_pos.mpr (Finset.insert_nonempty _ _),
    (Finset.card_insert_le _ _).trans (by simp)⟩

@[simp] lemma sing_val (a : Fin k) : (sing a).1 = {a} := rfl
@[simp] lemma pr_val (a b : Fin k) : (pr a b).1 = {a, b} := rfl

lemma sing_inj {a b : Fin k} : sing a = sing b ↔ a = b := by
  constructor
  · intro h
    have := congrArg Subtype.val h
    simpa using this
  · rintro rfl; rfl

lemma sing_ne_pr {a b c : Fin k} (hab : a ≠ b) : sing c ≠ pr a b := by
  intro h
  have := congrArg (fun A : HEdge k 2 => A.1.card) h
  simp [Finset.card_pair hab] at this

lemma pr_inj_right {a b c : Fin k} (hb : b ≠ a) (h : pr a b = pr a c) : b = c := by
  have h1 := congrArg Subtype.val h
  have : b ∈ ({a, c} : Finset (Fin k)) := by
    rw [← pr_val, ← h1]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  tauto

lemma cases_edge (B : HEdge k 2) : (∃ a, B = sing a) ∨ (∃ a b, a ≠ b ∧ B = pr a b) := by
  obtain ⟨s, h1, h2⟩ := B
  have : s.card = 1 ∨ s.card = 2 := by omega
  rcases this with h | h
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact Or.inl ⟨a, rfl⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    exact Or.inr ⟨a, b, hab, rfl⟩

/-- The Z-stabilizer generator of `c3Cz` attached to the hyperedge `A`. -/
def gen (A : HEdge k 2) : HEdge k 2 → ZMod 2 :=
  fun B => (if B = A then 1 else 0) + if ∃ i ∈ A.1, B.1 = {i} then 1 else 0

lemma c3Cz_eq : c3Cz k 2 =
    Submodule.span (ZMod 2) {v | ∃ A : HEdge k 2, 2 ≤ A.1.card ∧ v = gen A} := rfl

lemma gen_pr {a b : Fin k} (hab : a ≠ b) :
    gen (pr a b) = Pi.single (pr a b) 1 + Pi.single (sing a) 1 + Pi.single (sing b) 1 := by
  funext B
  have h : (∃ i ∈ (pr a b).1, B.1 = {i}) ↔ (B.1 = {a} ∨ B.1 = {b}) := by
    simp
  simp only [gen, Pi.add_apply, Pi.single_apply]
  rw [if_congr h rfl rfl]
  have e1 : B = sing a ↔ B.1 = {a} := Subtype.ext_iff
  have e2 : B = sing b ↔ B.1 = {b} := Subtype.ext_iff
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  by_cases h1 : B.1 = {a}
  · have h2 : ¬ B.1 = {b} := by
      rw [h1]; intro h'; exact hab (Finset.singleton_inj.mp h')
    simp [h1, h2, hab]
  · by_cases h2 : B.1 = {b}
    · simp [h1, h2, Ne.symm hab]
    · simp [h1, h2]

lemma dot_eq (w x : HEdge k 2 → ZMod 2) : dotForm (HEdge k 2) w x = ∑ B, w B * x B := by
  simp [dotForm, Matrix.toBilin'_apply', dotProduct]

lemma dot_gen_pr {a b : Fin k} (hab : a ≠ b) (x : HEdge k 2 → ZMod 2) :
    dotForm (HEdge k 2) (gen (pr a b)) x = x (pr a b) + x (sing a) + x (sing b) := by
  rw [dot_eq, gen_pr hab]
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

lemma gen_mem {a b : Fin k} (hab : a ≠ b) : gen (pr a b) ∈ c3Cz k 2 := by
  rw [c3Cz_eq]
  exact Submodule.subset_span ⟨pr a b, by simp [Finset.card_pair hab], rfl⟩

lemma zmod2_key : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide

lemma mem_dotPerp_iff {x : HEdge k 2 → ZMod 2} :
    x ∈ dotPerp (c3Cz k 2) ↔ ∀ a b : Fin k, a ≠ b → x (pr a b) = x (sing a) + x (sing b) := by
  constructor
  · intro hx a b hab
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) _ (gen_mem hab)
    rw [dot_gen_pr hab, add_assoc, zmod2_key] at h
    exact h
  · intro hx
    rw [dotPerp, LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [c3Cz_eq] at hw
    have hle : Submodule.span (ZMod 2) {v | ∃ A : HEdge k 2, 2 ≤ A.1.card ∧ v = gen A} ≤
        LinearMap.ker ((dotForm (HEdge k 2)).flip x) := by
      rw [Submodule.span_le]
      rintro v ⟨A, hA, rfl⟩
      rcases cases_edge A with ⟨c, rfl⟩ | ⟨a, b, hab, rfl⟩
      · simp at hA
      · show dotForm (HEdge k 2) (gen (pr a b)) x = 0
        rw [dot_gen_pr hab, add_assoc, zmod2_key]
        exact hx a b hab
    exact hle hw

/-- The indicator of the vertex qubits. -/
def x1 : HEdge k 2 → ZMod 2 := fun A => if A.1.card = 1 then 1 else 0

lemma x1_mem : (x1 : HEdge k 2 → ZMod 2) ∈ dotPerp (c3Cz k 2) := by
  rw [mem_dotPerp_iff]
  intro a b hab
  simp only [x1, pr_val, sing_val, Finset.card_pair hab, Finset.card_singleton]
  decide

/-- The X part of `X̄_i`. -/
def xv (i : Fin k) : HEdge k 2 → ZMod 2 := fun A => if i ∈ A.1 then 1 else 0

lemma xv_mem (i : Fin k) : xv i ∈ dotPerp (c3Cz k 2) := by
  rw [mem_dotPerp_iff]
  intro a b hab
  simp only [xv, pr_val, sing_val, Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : i = a
  · have hb : ¬ i = b := fun hb => hab (ha.symm.trans hb)
    simp [ha, hb, hab]
  · by_cases hb : i = b
    · simp [ha, hb, Ne.symm hab]
    · simp [ha, hb]

lemma card_one : Fintype.card {A : HEdge k 2 // A.1.card = 1} = k := by
  have e : {A : HEdge k 2 // A.1.card = 1} ≃ {s : Finset (Fin k) // s.card = 1} :=
    { toFun := fun A => ⟨A.1.1, A.2⟩
      invFun := fun s => ⟨⟨s.1, by have := s.2; omega, by have := s.2; omega⟩, s.2⟩
      left_inv := fun A => rfl
      right_inv := fun s => rfl }
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin, Nat.choose_one_right]

lemma card_two : Fintype.card {A : HEdge k 2 // 2 ≤ A.1.card} = k.choose 2 := by
  have e : {A : HEdge k 2 // 2 ≤ A.1.card} ≃ {s : Finset (Fin k) // s.card = 2} :=
    { toFun := fun A => ⟨A.1.1, le_antisymm A.1.2.2 A.2⟩
      invFun := fun s => ⟨⟨s.1, by have := s.2; omega, by have := s.2; omega⟩, s.2.symm.le⟩
      left_inv := fun A => rfl
      right_inv := fun s => rfl }
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

lemma card_HEdge : Fintype.card (HEdge k 2) = k + k.choose 2 := by
  have hiff : ∀ A : HEdge k 2, ¬ A.1.card = 1 ↔ 2 ≤ A.1.card := by
    intro A
    obtain ⟨s, h1, h2⟩ := A
    show ¬ s.card = 1 ↔ 2 ≤ s.card
    omega
  have h := Fintype.card_congr ((Equiv.sumCompl (fun A : HEdge k 2 => A.1.card = 1)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight hiff)))
  rw [h, Fintype.card_sum, card_one, card_two]

lemma card_formula : k + k.choose 2 = k * (k + 1) / 2 := by
  have h1 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ' k 1
  have h2 := Nat.choose_two_right (k + 1)
  rw [Nat.choose_one_right] at h1
  rw [← h1, h2, Nat.add_sub_cancel, mul_comm]

/-- The stabilizer space `{(0 | z) : z ∈ c3Cz}`. -/
def space (k : ℕ) : Submodule (ZMod 2) (BVec (HEdge k 2)) :=
  (⊥ : Submodule (ZMod 2) (HEdge k 2 → ZMod 2)).comap (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inl) ⊓
  (c3Cz k 2).comap (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inr)

lemma mem_space {v : BVec (HEdge k 2)} :
    v ∈ space k ↔ xPart v ∈ (⊥ : Submodule (ZMod 2) (HEdge k 2 → ZMod 2)) ∧
      zPart v ∈ c3Cz k 2 := Iff.rfl

lemma space_x {v : BVec (HEdge k 2)} (hv : v ∈ space k) (A : HEdge k 2) : v (Sum.inl A) = 0 :=
  congrFun ((Submodule.mem_bot (ZMod 2)).mp (mem_space.mp hv).1) A

/-- `z ↦ (0 | z)`. -/
def zEmb (k : ℕ) : (HEdge k 2 → ZMod 2) →ₗ[ZMod 2] BVec (HEdge k 2) where
  toFun z := Sum.elim 0 z
  map_add' z w := by funext p; cases p <;> simp
  map_smul' c z := by funext p; cases p <;> simp

lemma zEmb_inj : Function.Injective (zEmb k) := by
  intro z w h
  funext A
  exact congrFun h (Sum.inr A)

lemma space_eq_map : space k = (c3Cz k 2).map (zEmb k) := by
  ext v
  rw [mem_space, Submodule.mem_map]
  constructor
  · rintro ⟨hx, hz⟩
    refine ⟨zPart v, hz, ?_⟩
    funext p
    rcases p with A | A
    · exact (congrFun ((Submodule.mem_bot (ZMod 2)).mp hx) A).symm
    · rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(Submodule.mem_bot (ZMod 2)).mpr rfl, hz⟩

lemma finrank_c3Cz : Module.finrank (ZMod 2) (c3Cz k 2) = k.choose 2 := by
  have hspan : c3Cz k 2 = Submodule.span (ZMod 2)
      (Set.range (fun A : {A : HEdge k 2 // 2 ≤ A.1.card} => gen A.1)) := by
    rw [c3Cz_eq]
    congr 1
    ext v
    constructor
    · rintro ⟨A, hA, rfl⟩; exact ⟨⟨A, hA⟩, rfl⟩
    · rintro ⟨⟨A, hA⟩, rfl⟩; exact ⟨A, hA, rfl⟩
  have hli : LinearIndependent (ZMod 2) (fun A : {A : HEdge k 2 // 2 ≤ A.1.card} => gen A.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c0
    obtain ⟨A, hA⟩ := c0
    have h := congrFun hg A
    rw [Finset.sum_apply] at h
    have hA2 : A.1.card = 2 := le_antisymm A.2.2 hA
    have key : ∀ c : {A : HEdge k 2 // 2 ≤ A.1.card},
        (g c • gen c.1) A = if c = ⟨A, hA⟩ then g c else 0 := by
      intro c
      have hne : ¬ ∃ i ∈ c.1.1, A.1 = {i} := by
        rintro ⟨i, -, hi⟩
        rw [hi] at hA2; simp at hA2
      simp only [Pi.smul_apply, smul_eq_mul, gen, if_neg hne, add_zero]
      by_cases hc : c = ⟨A, hA⟩
      · subst hc; simp
      · rw [if_neg hc, if_neg (fun h => hc (Subtype.ext h.symm))]; ring
    rw [Finset.sum_congr rfl (fun c _ => key c), Finset.sum_ite_eq'] at h
    simpa using h
  rw [hspan, finrank_span_eq_card hli, card_two]

lemma space_iso : IsTotallyIsotropic (space k) := by
  intro u hu v hv
  rw [symp_apply]
  apply Finset.sum_eq_zero
  intro A _
  rw [space_x hu A, space_x hv A]
  ring

end HEdgeSec

/-- The code `C` of Corollary 12. -/
def code (k : ℕ) (hk : 2 ≤ k) : CSSCode (HEdge k 2) k where
  space := space k
  isotropic := space_iso
  finrank_add := by
    rw [space_eq_map, ← (Submodule.equivMapOfInjective (zEmb k) zEmb_inj (c3Cz k 2)).finrank_eq,
      finrank_c3Cz, card_HEdge, add_comm]
  one_le_k := by omega
  cx := ⊥
  cz := c3Cz k 2
  space_eq := fun _ => Iff.rfl

section BasisSec

variable {k : ℕ}

@[simp] lemma basis_ll (j : Fin k) (A : HEdge k 2) :
    c3Basis k 2 (Sum.inl j) (Sum.inl A) = if j ∈ A.1 then 1 else 0 := rfl
@[simp] lemma basis_lr (j : Fin k) (A : HEdge k 2) : c3Basis k 2 (Sum.inl j) (Sum.inr A) = 0 := rfl
@[simp] lemma basis_rl (j : Fin k) (A : HEdge k 2) : c3Basis k 2 (Sum.inr j) (Sum.inl A) = 0 := rfl
@[simp] lemma basis_rr (j : Fin k) (A : HEdge k 2) :
    c3Basis k 2 (Sum.inr j) (Sum.inr A) = if A.1 = {j} then 1 else 0 := rfl

lemma sum_sing (f : HEdge k 2 → ZMod 2) (j : Fin k) :
    ∑ A : HEdge k 2, (if A.1 = {j} then f A else 0) = f (sing j) := by
  rw [Fintype.sum_eq_single (sing j)]
  · simp
  · intro A hA
    rw [if_neg]
    intro h; exact hA (Subtype.ext h)

lemma basis_symp (a b : Fin k ⊕ Fin k) :
    symp (c3Basis k 2 a) (c3Basis k 2 b) = omegaMat (Fin k) a b := by
  rw [symp_apply]
  rcases a with i | i <;> rcases b with j | j
  · simp [omegaMat]
  · simp only [basis_ll, basis_lr, basis_rl, basis_rr, mul_zero, add_zero, mul_ite, mul_one]
    rw [sum_sing]
    simp [omegaMat, one_apply]
  · simp only [basis_ll, basis_lr, basis_rl, basis_rr, zero_mul, zero_add, ite_mul, one_mul]
    rw [sum_sing]
    rcases eq_or_ne i j with rfl | h
    · simp [omegaMat]
    · simp [omegaMat, one_apply, h, Ne.symm h]
  · simp [omegaMat]

end BasisSec

/-- The logical basis (D39). -/
def basis (k : ℕ) (hk : 2 ≤ k) : LogicalBasis (code k hk).toStabilizerCode where
  vec := c3Basis k 2
  mem_perp := by
    intro a
    rw [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    have hu' : u ∈ space k := hu
    change symp u (c3Basis k 2 a) = 0
    rw [symp_apply]
    rcases a with i | i
    · simp only [space_x hu', zero_mul, zero_add, basis_lr, basis_ll]
      have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp (xv_mem i)) (zPart u)
        (mem_space.mp hu').2
      rw [dot_eq] at h
      exact h
    · simp [space_x hu']
  symp_vec := basis_symp

@[simp] lemma basis_vec (k : ℕ) (hk : 2 ≤ k) : (basis k hk).vec = c3Basis k 2 := rfl

section Dist

variable {k : ℕ}

lemma sum_single_mul (P : HEdge k 2) (x : HEdge k 2 → ZMod 2) :
    ∑ B, (Pi.single P (1 : ZMod 2) : HEdge k 2 → ZMod 2) B * x B = x P := by
  rw [Fintype.sum_eq_single P]
  · simp
  · intro B hB; simp [hB]

lemma x1_weight : hweight (x1 : HEdge k 2 → ZMod 2) = k := by
  unfold hweight
  have : (Finset.univ.filter fun A : HEdge k 2 => x1 A ≠ 0) =
      Finset.univ.filter fun A : HEdge k 2 => A.1.card = 1 := by
    ext A; simp [x1]
  rw [this, ← Fintype.card_subtype, card_one]

lemma weight_ge {x : HEdge k 2 → ZMod 2} (hx : x ∈ dotPerp (c3Cz k 2)) (hne : x ≠ 0) :
    k ≤ hweight x := by
  rw [mem_dotPerp_iff] at hx
  obtain ⟨i0, hi0⟩ : ∃ i0, x (sing i0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    funext B
    rcases cases_edge B with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact hcon a
    · rw [hx a b hab, hcon a, hcon b, add_zero]; rfl
  let f : Fin k → HEdge k 2 := fun j => if x (sing j) ≠ 0 then sing j else pr i0 j
  have hmaps : ∀ j, x (f j) ≠ 0 := by
    intro j
    by_cases hj : x (sing j) ≠ 0
    · simp only [f, if_pos hj]; exact hj
    · have hj0 : i0 ≠ j := fun h => hj (h ▸ hi0)
      simp only [f, if_neg hj]
      rw [hx i0 j hj0]
      push Not at hj
      rw [hj, add_zero]; exact hi0
  have hinj : Function.Injective f := by
    intro j j' h
    by_cases hj : x (sing j) ≠ 0 <;> by_cases hj' : x (sing j') ≠ 0
    · simp only [f, if_pos hj, if_pos hj'] at h; exact sing_inj.mp h
    · have hj0 : i0 ≠ j' := fun h => hj' (h ▸ hi0)
      simp only [f, if_pos hj, if_neg hj'] at h
      exact absurd h (sing_ne_pr hj0)
    · have hj0 : i0 ≠ j := fun h => hj (h ▸ hi0)
      simp only [f, if_neg hj, if_pos hj'] at h
      exact absurd h.symm (sing_ne_pr hj0)
    · have hj0 : i0 ≠ j := fun h => hj (h ▸ hi0)
      simp only [f, if_neg hj, if_neg hj'] at h
      exact pr_inj_right (Ne.symm hj0) h
  unfold hweight
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn f (fun j _ => by simp [hmaps j])
        (fun a _ b _ h => hinj h)

lemma distX_code (hk : 2 ≤ k) : distX (code k hk) = k := by
  unfold distX
  change sInf {w | ∃ x ∈ dotPerp (c3Cz k 2),
    x ∉ (⊥ : Submodule (ZMod 2) (HEdge k 2 → ZMod 2)) ∧ hweight x = w} = k
  have hx1ne : (x1 : HEdge k 2 → ZMod 2) ∉ (⊥ : Submodule (ZMod 2) (HEdge k 2 → ZMod 2)) := by
    rw [Submodule.mem_bot]
    intro h
    have := congrFun h (sing ⟨0, by omega⟩)
    simp [x1] at this
  apply le_antisymm
  · exact Nat.sInf_le ⟨x1, x1_mem, hx1ne, x1_weight⟩
  · refine le_csInf ⟨k, x1, x1_mem, hx1ne, x1_weight⟩ ?_
    rintro w ⟨x, hx, hne, rfl⟩
    exact weight_ge hx (fun h => hne (h ▸ Submodule.zero_mem _))

lemma distZ_code (hk : 2 ≤ k) : distZ (code k hk) = 1 := by
  unfold distZ
  change sInf {w | ∃ z ∈ dotPerp (⊥ : Submodule (ZMod 2) (HEdge k 2 → ZMod 2)),
    z ∉ c3Cz k 2 ∧ hweight z = w} = 1
  set S := {w | ∃ z ∈ dotPerp (⊥ : Submodule (ZMod 2) (HEdge k 2 → ZMod 2)),
    z ∉ c3Cz k 2 ∧ hweight z = w} with hS
  have hperp : ∀ z, z ∈ dotPerp (⊥ : Submodule (ZMod 2) (HEdge k 2 → ZMod 2)) := by
    intro z
    rw [dotPerp, LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [(Submodule.mem_bot _).mp hw]
    simp
  have hnot : (Pi.single (sing (⟨0, by omega⟩ : Fin k)) 1 : HEdge k 2 → ZMod 2) ∉ c3Cz k 2 := by
    intro hmem
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp x1_mem) _ hmem
    rw [dot_eq, sum_single_mul] at h
    simp [x1] at h
  have hw1 : hweight (Pi.single (sing (⟨0, by omega⟩ : Fin k)) 1 : HEdge k 2 → ZMod 2) = 1 := by
    unfold hweight
    rw [Finset.card_eq_one]
    refine ⟨sing ⟨0, by omega⟩, ?_⟩
    ext B
    simp [Pi.single_apply]
  have hmem1 : 1 ∈ S := ⟨_, hperp _, hnot, hw1⟩
  apply le_antisymm (Nat.sInf_le hmem1)
  by_contra hlt
  push Not at hlt
  have h0 : sInf S = 0 := by omega
  rcases Nat.sInf_eq_zero.mp h0 with h | h
  · obtain ⟨z, -, hz, hw⟩ := h
    apply hz
    have : z = 0 := by
      unfold hweight at hw
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw
      funext B
      have := hw (Finset.mem_univ B)
      push Not at this
      exact this
    rw [this]; exact Submodule.zero_mem _
  · rw [h] at hmem1; exact hmem1

end Dist

section Trans

variable {k : ℕ}

/-- The lower-left block of the logical action of a transversal `{I, S}` gate. -/
def bmat (V : HEdge k 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun m j => ∑ A : HEdge k 2,
    V A 1 0 * (if j ∈ A.1 then 1 else 0) * (if m ∈ A.1 then 1 else 0)

lemma autMat_one (V : HEdge k 2 → GL (Fin 2) (ZMod 2)) :
    autMat 1 V = localMat (fun A => (V A : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  rw [autMat, permMat_one, Matrix.one_mul]

lemma logicalMat_eq (hk : 2 ≤ k) (V : HEdge k 2 → GL (Fin 2) (ZMod 2))
    (hV : IsIS (fun A => (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)))) :
    logicalMat (basis k hk) (autMat 1 V) =
      low (bmat (fun A => (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)))) := by
  ext a c
  rw [logicalMat, Matrix.of_apply, autMat_one, symp_localMat hV, basis_vec, basis_symp]
  rcases a with m | m <;> rcases c with j | j
  · rcases eq_or_ne m j with rfl | h
    · simp [omegaMat, low]
    · simp [omegaMat, low, one_apply, h, Ne.symm h]
  · simp [omegaMat, low]
  · simp [omegaMat, low, bmat]
  · rcases eq_or_ne m j with rfl | h
    · simp [omegaMat, low]
    · simp [omegaMat, low, one_apply, h, Ne.symm h]

lemma preserves_of (hk : 2 ≤ k) (V : HEdge k 2 → GL (Fin 2) (ZMod 2))
    (hV : IsIS (fun A => (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)))) :
    Preserves (code k hk).toStabilizerCode (autMat 1 V) := by
  have hfix : ∀ u ∈ space k, autMat 1 V *ᵥ u = u := fun u hu => by
    rw [autMat_one]; exact localMat_fix hV (space_x hu)
  show (space k).map (Matrix.toLin' (autMat 1 V)) = space k
  ext v
  simp only [Submodule.mem_map, Matrix.toLin'_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [hfix u hu]; exact hu
  · intro hv; exact ⟨v, hv, hfix v hv⟩

lemma exists_stab (hk : 2 ≤ k) (q : HEdge k 2) : ∃ z ∈ c3Cz k 2, z q = 1 := by
  rcases cases_edge q with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
  · obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) a
    refine ⟨gen (pr a b), gen_mem (Ne.symm hb), ?_⟩
    rw [gen_pr (Ne.symm hb)]
    have h1 : sing a ≠ pr a b := sing_ne_pr (Ne.symm hb)
    have h2 : sing a ≠ sing b := fun h => hb (sing_inj.mp h).symm
    simp [Pi.single_apply, h1, h2]
  · refine ⟨gen (pr a b), gen_mem hab, ?_⟩
    rw [gen_pr hab]
    have h1 : pr a b ≠ sing a := (sing_ne_pr hab).symm
    have h2 : pr a b ≠ sing b := (sing_ne_pr hab).symm
    simp [Pi.single_apply, h1, h2]

lemma IS_of_preserves (hk : 2 ≤ k) (V : HEdge k 2 → GL (Fin 2) (ZMod 2))
    (hpres : Preserves (code k hk).toStabilizerCode (autMat 1 V)) :
    IsIS (fun A => (V A : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro q
  show (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = 1 ∧ (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 0 ∧
    (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = 1
  obtain ⟨z, hz, hzq⟩ := exists_stab hk q
  have hs : zEmb k z ∈ space k := by rw [space_eq_map]; exact Submodule.mem_map_of_mem hz
  have hpres' : (space k).map (Matrix.toLin' (autMat 1 V)) = space k := hpres
  have hMs : autMat 1 V *ᵥ zEmb k z ∈ space k := by
    rw [← hpres']
    exact ⟨zEmb k z, hs, rfl⟩
  have h01 : (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 0 := by
    have := space_x hMs q
    rw [autMat_one, localMat_mulVec_inl] at this
    simpa [zEmb, hzq] using this
  have hd := det_eq_one (V q)
  rw [h01, zero_mul, sub_zero] at hd
  refine ⟨?_, h01, ?_⟩
  · revert hd
    generalize (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = x
    generalize (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = y
    revert x y; decide
  · revert hd
    generalize (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = x
    generalize (V q : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = y
    revert x y; decide

lemma TransL_le_U (hk : 2 ≤ k) : TransL (basis k hk) ≤ U (Fin k) := by
  rw [TransL, Subgroup.closure_le]
  rintro g ⟨M, ⟨V, rfl⟩, hpres, hg⟩
  have hIS := IS_of_preserves hk V hpres
  rw [logicalMat_eq hk V hIS] at hg
  rw [SetLike.mem_coe, U, mem_fixingSubgroup_iff]
  intro v hv
  change toBMat g *ᵥ v = v
  rw [hg]
  exact low_mulVec hv

/-- The phase gate as an element of `GL(2, F₂)`. -/
def gS : GL (Fin 2) (ZMod 2) := ⟨cS, cS, by decide, by decide⟩

lemma cI_eq : cI = 1 := by decide

lemma val_ite (c : Prop) [Decidable c] :
    ((if c then gS else 1 : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      if c then cS else cI := by
  split_ifs
  · rfl
  · rw [cI_eq]; rfl

lemma IS_of_val {V : HEdge k 2 → GL (Fin 2) (ZMod 2)} (c : HEdge k 2 → Prop) [DecidablePred c]
    (hV : ∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) = if c A then cS else cI) :
    IsIS (fun A => (V A : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro A
  show (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = 1 ∧ (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 0 ∧
    (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = 1
  rw [hV A]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

lemma b10_of_val {V : HEdge k 2 → GL (Fin 2) (ZMod 2)} (c : HEdge k 2 → Prop) [DecidablePred c]
    (hV : ∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) = if c A then cS else cI) (A : HEdge k 2) :
    (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = if c A then 1 else 0 := by
  rw [hV A]; split_ifs <;> rfl

lemma sMat_eq (i : Fin k) : sMat i = low (single i i 1) := by
  ext p q
  rcases p with m | m <;> rcases q with l | l <;>
    simp only [sMat, onQubit, localMat_ll, localMat_lr, localMat_rl, localMat_rr, low,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      single_apply', one_apply, Matrix.zero_apply, Function.update_apply] <;>
    split_ifs <;> simp_all [cS, cI]

lemma czMat_eq (i j : Fin k) : czMat i j = low (single j i 1 + single i j 1) := by
  ext p q
  rcases p with m | m <;> rcases q with l | l <;>
    simp [czMat, low, single_apply', one_apply]

lemma S_impl (hk : 2 ≤ k) (i : Fin k) : ∃ V : HEdge k 2 → GL (Fin 2) (ZMod 2),
    (∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) = if A.1 = {i} then cS else cI) ∧
    Preserves (code k hk).toStabilizerCode (autMat 1 V) ∧
    logicalMat (basis k hk) (autMat 1 V) = sMat i := by
  let V : HEdge k 2 → GL (Fin 2) (ZMod 2) := fun A => if A.1 = {i} then gS else 1
  have hV : ∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) = if A.1 = {i} then cS else cI :=
    fun A => val_ite _
  have hIS := IS_of_val _ hV
  refine ⟨V, hV, preserves_of hk _ hIS, ?_⟩
  rw [logicalMat_eq hk _ hIS, sMat_eq]
  congr 1
  ext m j
  simp only [bmat, of_apply, b10_of_val _ hV, ite_mul, one_mul, zero_mul]
  rw [sum_sing]
  simp only [sing_val, Finset.mem_singleton, single_apply']
  by_cases hm : m = i <;> by_cases hj : j = i <;> simp [hm, hj]

lemma sum_three {i j : Fin k} (hij : i ≠ j) (f : HEdge k 2 → ZMod 2) :
    ∑ A : HEdge k 2, (if A.1 = {i} ∨ A.1 = {j} ∨ A.1 = {i, j} then f A else 0) =
      f (sing i) + f (sing j) + f (pr i j) := by
  have h1 : sing i ≠ sing j := fun h => hij (sing_inj.mp h)
  have h2 : sing i ≠ pr i j := sing_ne_pr hij
  have h3 : sing j ≠ pr i j := sing_ne_pr hij
  have key : ∀ A : HEdge k 2, (if A.1 = {i} ∨ A.1 = {j} ∨ A.1 = {i, j} then f A else 0) =
      (if A = sing i then f A else 0) + (if A = sing j then f A else 0) +
        (if A = pr i j then f A else 0) := by
    intro A
    have e1 : A = sing i ↔ A.1 = {i} := Subtype.ext_iff
    have e2 : A = sing j ↔ A.1 = {j} := Subtype.ext_iff
    have e3 : A = pr i j ↔ A.1 = {i, j} := Subtype.ext_iff
    by_cases a1 : A = sing i
    · subst a1; simp [h1, h2]
    · by_cases a2 : A = sing j
      · subst a2; simp [Ne.symm h1, h3, Ne.symm hij]
      · by_cases a3 : A = pr i j
        · subst a3; simp [Ne.symm h2, Ne.symm h3]
        · rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
          simp [a1, a2, a3, e1, e2, e3]
  rw [Finset.sum_congr rfl (fun A _ => key A), Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

lemma key4 (P1 P2 P3 P4 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
    (h12 : ¬ (P1 ∧ P2)) (h34 : ¬ (P3 ∧ P4)) :
    ((if P1 then (if P3 then (1 : ZMod 2) else 0) else 0) +
      (if P2 then (if P4 then 1 else 0) else 0) +
      (if P1 ∨ P2 then (if P3 ∨ P4 then 1 else 0) else 0)) =
    (if P4 ∧ P1 then 1 else 0) + (if P3 ∧ P2 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> by_cases h4 : P4 <;>
    simp only [h1, h2, h3, h4, if_true, if_false, true_or, or_true, or_false, false_or, and_true,
      true_and, and_false, false_and, not_true, not_false_eq_true] at h12 h34 ⊢ <;>
    first | exact absurd trivial h12 | exact absurd trivial h34 | decide

lemma CZ_impl (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j) : ∃ V : HEdge k 2 → GL (Fin 2) (ZMod 2),
    (∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      if A.1 = {i} ∨ A.1 = {j} ∨ A.1 = {i, j} then cS else cI) ∧
    Preserves (code k hk).toStabilizerCode (autMat 1 V) ∧
    logicalMat (basis k hk) (autMat 1 V) = czMat i j := by
  let V : HEdge k 2 → GL (Fin 2) (ZMod 2) :=
    fun A => if A.1 = {i} ∨ A.1 = {j} ∨ A.1 = {i, j} then gS else 1
  have hV : ∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      if A.1 = {i} ∨ A.1 = {j} ∨ A.1 = {i, j} then cS else cI := fun A => val_ite _
  have hIS := IS_of_val _ hV
  refine ⟨V, hV, preserves_of hk _ hIS, ?_⟩
  rw [logicalMat_eq hk _ hIS, czMat_eq]
  congr 1
  ext m l
  simp only [bmat, of_apply, b10_of_val _ hV, ite_mul, one_mul, zero_mul]
  rw [sum_three hij]
  simp only [sing_val, pr_val, Finset.mem_singleton, Finset.mem_insert, Matrix.add_apply,
    single_apply']
  exact key4 (l = i) (l = j) (m = i) (m = j) (fun h => hij (h.1.symm.trans h.2))
    (fun h => hij (h.1.symm.trans h.2))

end Trans

section Decomp

variable {k : ℕ}

/-- `B` is realized by an element of `⟨S_k, CZ_k⟩`. -/
def PP (B : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  ∃ g ∈ genBy (gatesS (Fin k) ∪ gatesCZ (Fin k)), toBMat g = low B

lemma PP_zero : PP (0 : Matrix (Fin k) (Fin k) (ZMod 2)) :=
  ⟨1, one_mem _, by rw [low_zero]; rfl⟩

lemma PP_add {B B' : Matrix (Fin k) (Fin k) (ZMod 2)} (h : PP B) (h' : PP B') : PP (B + B') := by
  obtain ⟨g, hg, hgB⟩ := h
  obtain ⟨g', hg', hgB'⟩ := h'
  exact ⟨g * g', mul_mem hg hg', by rw [← low_mul, ← hgB, ← hgB']; rfl⟩

lemma PP_S (i : Fin k) : PP (single i i (1 : ZMod 2)) := by
  have hmem : sMat i ∈ symplecticGroup (Fin k) (ZMod 2) := by
    rw [sMat_eq]; exact low_mem (by rw [transpose_single])
  exact ⟨⟨sMat i, hmem⟩, Subgroup.subset_closure (Or.inl ⟨i, rfl⟩), sMat_eq i⟩

lemma PP_CZ {i j : Fin k} (hij : i ≠ j) : PP (single i j (1 : ZMod 2) + single j i 1) := by
  have hmem : czMat j i ∈ symplecticGroup (Fin k) (ZMod 2) := by
    rw [czMat_eq]
    exact low_mem (by rw [transpose_add, transpose_single, transpose_single, add_comm])
  exact ⟨⟨czMat j i, hmem⟩, Subgroup.subset_closure (Or.inr ⟨j, i, Ne.symm hij, rfl⟩), czMat_eq j i⟩

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma PP_sym_part (M : Matrix (Fin k) (Fin k) (ZMod 2)) : PP (M + Mᵀ) := by
  refine Matrix.induction_on' M ?_ ?_ ?_
  · simpa using (PP_zero : PP (0 : Matrix (Fin k) (Fin k) (ZMod 2)))
  · intro p q hp hq
    have : p + q + (p + q)ᵀ = (p + pᵀ) + (q + qᵀ) := by rw [transpose_add]; abel
    rw [this]; exact PP_add hp hq
  · intro i j x
    rw [transpose_single]
    rcases zmod2_cases x with rfl | rfl
    · simpa using (PP_zero : PP (0 : Matrix (Fin k) (Fin k) (ZMod 2)))
    · by_cases hij : i = j
      · subst hij
        have : single i i (1 : ZMod 2) + single i i 1 = 0 := by
          rw [← single_add, show (1 : ZMod 2) + 1 = 0 from rfl, single_zero]
        rw [this]; exact PP_zero
      · exact PP_CZ hij

lemma PP_diag (d : Fin k → ZMod 2) : PP (diagonal d) := by
  have hd : diagonal d = ∑ i, single i i (d i) := by
    ext p q
    rw [Matrix.sum_apply, diagonal_apply]
    simp only [single_apply']
    by_cases hpq : p = q
    · subst hpq
      rw [Fintype.sum_eq_single p]
      · simp
      · intro b hb; simp [Ne.symm hb]
    · rw [if_neg hpq]
      symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hpq (h1.trans h2.symm)
  rw [hd]
  refine Finset.sum_induction _ PP (fun _ _ => PP_add) PP_zero ?_
  intro i _
  rcases zmod2_cases (d i) with h | h <;> rw [h]
  · rw [single_zero]; exact PP_zero
  · exact PP_S i

lemma PP_symm {B : Matrix (Fin k) (Fin k) (ZMod 2)} (hB : Bᵀ = B) : PP B := by
  set Lo : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j => if j < i then B i j else 0
    with hLo
  have hdec : B = (Lo + Loᵀ) + diagonal (fun i => B i i) := by
    ext p q
    simp only [hLo, Matrix.add_apply, transpose_apply, of_apply, diagonal_apply]
    have hBpq : B q p = B p q := by rw [← transpose_apply B p q, hB]
    rcases lt_trichotomy p q with h | rfl | h
    · rw [if_neg (not_lt.mpr h.le), if_pos h, if_neg h.ne, hBpq]; ring
    · simp
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_neg h.ne']; ring
  rw [hdec]
  exact PP_add (PP_sym_part Lo) (PP_diag _)

lemma U_le_gen : U (Fin k) ≤ genBy (gatesS (Fin k) ∪ gatesCZ (Fin k)) := by
  intro g hg
  rw [U, mem_fixingSubgroup_iff] at hg
  have hcol : ∀ p j, toBMat g p (Sum.inr j) = if p = Sum.inr j then 1 else 0 := by
    intro p j
    have hz : (Pi.single (Sum.inr j) 1 : BVec (Fin k)) ∈ Zlag (Fin k) := by
      intro i; simp
    have h2 := congrFun (hg _ hz) p
    change (toBMat g *ᵥ Pi.single (Sum.inr j) 1) p = _ at h2
    simpa [mulVec, dotProduct, Pi.single_apply] using h2
  set A := (toBMat g).toBlocks₁₁ with hA
  set B := (toBMat g).toBlocks₂₁ with hB
  have hform : toBMat g = fromBlocks A 0 B 1 := by
    ext p q
    rcases p with i | i <;> rcases q with j | j
    · rfl
    · simp [hcol]
    · rfl
    · simp [hcol, one_apply]
  have hmem : fromBlocks A 0 B 1 ∈ symplecticGroup (Fin k) (ZMod 2) := by
    rw [← hform]; exact g.2
  rw [SymplecticGroup.fromBlocks_mem_iff] at hmem
  obtain ⟨h1, -, h3⟩ := hmem
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero, Matrix.mul_one] at h3
  have hA1 : A = 1 := by rw [← transpose_transpose A, h3, transpose_one]
  rw [hA1, transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
  obtain ⟨g', hg', hg'B⟩ := PP_symm h1.symm
  have : g = g' := Subtype.ext (by
    show toBMat g = toBMat g'
    rw [hform, hA1, hg'B]; rfl)
  rw [this]; exact hg'

lemma gen_le_TransL (hk : 2 ≤ k) :
    genBy (gatesS (Fin k) ∪ gatesCZ (Fin k)) ≤ TransL (basis k hk) := by
  rw [genBy, Subgroup.closure_le]
  rintro g (⟨i, hi⟩ | ⟨i, j, hij, hg⟩)
  · obtain ⟨V, -, hpres, hlog⟩ := S_impl hk i
    exact Subgroup.subset_closure ⟨autMat 1 V, ⟨V, rfl⟩, hpres, by rw [hlog]; exact hi.symm⟩
  · obtain ⟨V, -, hpres, hlog⟩ := CZ_impl hk hij
    exact Subgroup.subset_closure ⟨autMat 1 V, ⟨V, rfl⟩, hpres, by rw [hlog]; exact hg⟩

lemma TransL_eq_U (hk : 2 ≤ k) : TransL (basis k hk) = U (Fin k) :=
  le_antisymm (TransL_le_U hk) (U_le_gen.trans (gen_le_TransL hk))

lemma TransL_eq_gen (hk : 2 ≤ k) :
    TransL (basis k hk) = genBy (gatesS (Fin k) ∪ gatesCZ (Fin k)) :=
  le_antisymm ((TransL_le_U hk).trans U_le_gen) (gen_le_TransL hk)

end Decomp

end P2M_b89153f9

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (HEdge k 2) = k * (k + 1) / 2 ∧
    ∃ C : CSSCode (HEdge k 2) k, C.cx = ⊥ ∧ C.cz = c3Cz k 2 ∧ distX C = k ∧ distZ C = 1 ∧
      ∃ L : LogicalBasis C.toStabilizerCode, L.vec = c3Basis k 2 ∧
        TransL L = U (Fin k) ∧ TransL L = genBy (gatesS (Fin k) ∪ gatesCZ (Fin k)) ∧
        (∀ i : Fin k, ∃ V : HEdge k 2 → GL (Fin 2) (ZMod 2),
          (∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) = if A.1 = {i} then cS else cI) ∧
          Preserves C.toStabilizerCode (autMat 1 V) ∧ logicalMat L (autMat 1 V) = sMat i) ∧
        (∀ i j : Fin k, i ≠ j → ∃ V : HEdge k 2 → GL (Fin 2) (ZMod 2),
          (∀ A, (V A : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
            if A.1 = {i} ∨ A.1 = {j} ∨ A.1 = {i, j} then cS else cI) ∧
          Preserves C.toStabilizerCode (autMat 1 V) ∧ logicalMat L (autMat 1 V) = czMat i j) := by
  refine ⟨?_, P2M_b89153f9.code k hk, rfl, rfl, P2M_b89153f9.distX_code hk,
    P2M_b89153f9.distZ_code hk, P2M_b89153f9.basis k hk, rfl, P2M_b89153f9.TransL_eq_U hk,
    P2M_b89153f9.TransL_eq_gen hk, fun i => P2M_b89153f9.S_impl hk i,
    fun i j hij => P2M_b89153f9.CZ_impl hk hij⟩
  rw [P2M_b89153f9.card_HEdge, P2M_b89153f9.card_formula]


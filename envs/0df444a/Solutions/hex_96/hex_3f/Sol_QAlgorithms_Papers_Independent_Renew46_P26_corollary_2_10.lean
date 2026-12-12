-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Renew46.P26.corollary_2_10
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:45:48.788089+00:00
-- url     : https://prove2.me/submissions/5d838c00-d846-4127-9655-4afd0a790363

import Definitions.hex_51.hex_e9.Def_QAlgorithms_Papers_Independent_Renew46_P26

open QAlgorithms.Papers.Independent.Renew46.P26
open scoped BigOperators

noncomputable section
namespace P26Cor210

/-! ### Adjacent centralizers -/

open Equiv Equiv.Perm

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
abbrev groupBasis {n : ℕ} : PermN n →* SymmetricAlgebra n := MonoidAlgebra.of ℂ _

/-- Reverse each cycle about a chosen point, using the specified point on its own cycle. -/
lemma exists_cycle_reversal {α : Type*} (g : Equiv.Perm α) (x : α) :
    ∃ r : Equiv.Perm α, r x = x ∧ r * g * r⁻¹ = g⁻¹ := by
  classical
  let key : α → Quotient (SameCycle.setoid g) := Quotient.mk _
  have key_eq {a b : α} (h : g.SameCycle a b) : key a = key b := Quotient.sound h
  let base (a : α) : α := if key a = key x then x else (key a).out
  have hbase (a : α) : g.SameCycle (base a) a := by
    dsimp only [base]
    split_ifs with h
    · exact Quotient.exact h.symm
    · exact Quotient.exact (Quotient.out_eq (key a))
  have base_pow (a : α) (j : ℤ) : base ((g ^ j) a) = base a := by
    dsimp only [base]
    rw [key_eq (show g.SameCycle a ((g ^ j) a) from ⟨j, rfl⟩).symm]
  let reverse (a : α) : α := (g ^ (-(hbase a).choose)) (base a)
  have pow_eq_neg (a : α) (i j : ℤ) (h : (g ^ i) a = (g ^ j) a) :
      (g ^ (-i)) a = (g ^ (-j)) a := by
    have hh := congrArg (fun t : α => (g ^ (-i - j)) t) h
    simpa only [← mul_apply, ← zpow_add, show -i - j + i = -j by omega,
      show -i - j + j = -i by omega] using hh.symm
  have reverse_pow (a : α) (j : ℤ) :
      reverse ((g ^ j) (base a)) = (g ^ (-j)) (base a) := by
    let b := (g ^ j) (base a)
    have hba : base b = base a := by
      change base ((g ^ j) (base a)) = base a
      rw [base_pow]
      dsimp only [base]
      rw [key_eq (hbase a)]
    let k : ℤ := (hbase b).choose
    have hk : (g ^ k) (base b) = b := (hbase b).choose_spec
    change (g ^ (-k)) (base b) = _
    rw [hba] at hk ⊢
    exact pow_eq_neg (base a) k j hk
  have reverse_zpow (a : α) (j : ℤ) : reverse ((g ^ j) a) = (g ^ (-j)) (reverse a) := by
    conv_lhs => rw [← (hbase a).choose_spec, ← mul_apply, ← zpow_add, reverse_pow]
    simp only [reverse, ← mul_apply, ← zpow_add, neg_add_rev, add_comm]
  have hr : Function.Involutive reverse := by
    intro a
    change reverse ((g ^ (-(hbase a).choose)) (base a)) = a
    rw [reverse_pow, neg_neg, (hbase a).choose_spec]
  let r : Equiv.Perm α := ⟨reverse, reverse, hr, hr⟩
  refine ⟨r, ?_, ?_⟩
  · have hb : base x = x := by simp [base]
    change reverse x = x
    simpa only [zpow_zero, one_apply, hb, neg_zero] using reverse_pow x 0
  · have hmul : r * g = g⁻¹ * r := by
      apply Equiv.ext
      intro a
      change reverse (g a) = g⁻¹ (reverse a)
      simpa using reverse_zpow a 1
    rw [hmul, mul_assoc, mul_inv_cancel, mul_one]

abbrev inclPerm (n : ℕ) : PermN n →* PermN (n + 1) :=
  Equiv.Perm.viaEmbeddingHom (prefixEmbedding (Nat.le_succ n))

lemma inclPerm_surj_fixing {n : ℕ} (g : PermN (n + 1)) (hg : g (Fin.last n) = Fin.last n) :
    ∃ h : PermN n, inclPerm n h = g := by
  let e := finSuccAboveEquiv (Fin.last n)
  have he (i : Fin n) : (e i).val = prefixEmbedding (Nat.le_succ n) i := by
    change (Fin.last n).succAbove i = prefixEmbedding (Nat.le_succ n) i
    rw [Fin.succAbove_last]
    rfl
  let k := g.subtypePerm (p := (· ≠ Fin.last n)) (fun a => by
    exact ⟨fun h ha => h (ha ▸ hg), fun h ha => h (g.injective (ha.trans hg.symm))⟩)
  refine ⟨(Equiv.permCongr e).symm k, ?_⟩
  apply Equiv.ext
  intro a
  by_cases ha : a = Fin.last n
  · subst a
    change ((Equiv.permCongr e).symm k).viaEmbedding (prefixEmbedding _) _ = _
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem, hg]
    rintro ⟨j, hj⟩
    exact (e j).2 ((he j).trans hj)
  · obtain ⟨j, hj⟩ := e.surjective ⟨a, ha⟩
    have hj' : prefixEmbedding (Nat.le_succ n) j = a :=
      (he j).symm.trans (congrArg Subtype.val hj)
    rw [← hj']
    change ((Equiv.permCongr e).symm k).viaEmbedding (prefixEmbedding _) (prefixEmbedding _ j) = _
    rw [Equiv.Perm.viaEmbedding_apply, ← he, ← he]
    exact congrArg Subtype.val (e.apply_symm_apply (k (e j)))

lemma prefix_groupBasis {n : ℕ} (g : PermN n) :
    prefixInclusion (Nat.le_succ n) (groupBasis g) = groupBasis (inclPerm n g) := by
  simp [prefixInclusion, MonoidAlgebra.of_apply]

private def conjugate {n : ℕ} (g : PermN n) : SymmetricAlgebra n ≃ₐ[ℂ] SymmetricAlgebra n :=
  MonoidAlgebra.domCongr ℂ ℂ (MulAut.conj g)

private lemma conjugate_basis {n : ℕ} (g p : PermN n) :
    conjugate g (groupBasis p) = groupBasis (g * p * g⁻¹) := by
  simp [conjugate]

private lemma conjugate_coeff {n : ℕ} (g : PermN n) (a : SymmetricAlgebra n) (p : PermN n) :
    (conjugate g a).coeff p = a.coeff (g⁻¹ * p * g) := by
  simp [conjugate]

private lemma conjugate_eq_mul {n : ℕ} (g : PermN n) (a : SymmetricAlgebra n) :
    conjugate g a = groupBasis g * a * groupBasis g⁻¹ := by
  induction a using MonoidAlgebra.induction_on with
  | of p => simp only [conjugate_basis, map_mul]
  | add a b ha hb => simp [ha, hb, mul_add, add_mul]
  | smul r a ha => simp [ha]

private lemma conjugate_fixed {n : ℕ} (g : PermN n) (a : SymmetricAlgebra n)
    (h : Commute (groupBasis g) a) : conjugate g a = a := by
  rw [conjugate_eq_mul, h.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private def reverseBasis (n : ℕ) : SymmetricAlgebra n →ₗ[ℂ] SymmetricAlgebra n :=
  MonoidAlgebra.mapDomainLinearMap ℂ ℂ Inv.inv

private lemma reverseBasis_groupBasis {n : ℕ} (g : PermN n) :
    reverseBasis n (groupBasis g) = groupBasis g⁻¹ := by
  simp [reverseBasis, MonoidAlgebra.of_apply]

private lemma reverseBasis_mul {n : ℕ} (a b : SymmetricAlgebra n) :
    reverseBasis n (a * b) = reverseBasis n b * reverseBasis n a := by
  induction a using MonoidAlgebra.induction_on with
  | of p =>
    induction b using MonoidAlgebra.induction_on with
    | of q => rw [← map_mul, reverseBasis_groupBasis, mul_inv_rev, map_mul,
        reverseBasis_groupBasis, reverseBasis_groupBasis]
    | add b c hb hc => simp only [mul_add, map_add, hb, hc, add_mul]
    | smul r b hb => simp only [Algebra.mul_smul_comm, map_smul, hb, Algebra.smul_mul_assoc]
  | add a c ha hc => simp only [add_mul, map_add, ha, hc, mul_add]
  | smul r a ha => simp only [Algebra.smul_mul_assoc, map_smul, ha, Algebra.mul_smul_comm]

private lemma reverseBasis_coeff {n : ℕ} (a : SymmetricAlgebra n) (g : PermN n) :
    (reverseBasis n a).coeff g = a.coeff g⁻¹ := by
  induction a using MonoidAlgebra.induction_on with
  | of p =>
    rw [reverseBasis_groupBasis]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      inv_eq_iff_eq_inv]
  | add p q hp hq => simp [hp, hq]
  | smul r p hp => simp [hp]

abbrev adjacentCentralizer (n : ℕ) : Subalgebra ℂ (SymmetricAlgebra (n + 1)) :=
  Subalgebra.centralizer ℂ (prefixAlgebra (Nat.le_succ n) : Set (SymmetricAlgebra (n + 1)))

private lemma reverseBasis_fixed {n : ℕ} {a : SymmetricAlgebra (n + 1)}
    (ha : a ∈ adjacentCentralizer n) : reverseBasis (n + 1) a = a := by
  ext p
  rw [reverseBasis_coeff]
  obtain ⟨g, hg, hgp⟩ := exists_cycle_reversal p (Fin.last n)
  obtain ⟨k, rfl⟩ := inclPerm_surj_fixing g hg
  have hc : Commute (groupBasis (inclPerm n k⁻¹)) a := by
    rw [← prefix_groupBasis]
    exact ((Subalgebra.mem_centralizer_iff (R := ℂ)).mp ha) _ ⟨_, rfl⟩
  have hh := congrArg (fun c : SymmetricAlgebra (n + 1) => c.coeff p)
    (conjugate_fixed _ _ hc)
  simpa only [conjugate_coeff, map_inv, inv_inv, hgp] using hh

lemma adjacentCentralizer_commutative (n : ℕ) : IsCommutativeSubalgebra (adjacentCentralizer n) := by
  intro a ha b hb
  rw [← reverseBasis_fixed ((adjacentCentralizer n).mul_mem ha hb), reverseBasis_mul,
    reverseBasis_fixed ha, reverseBasis_fixed hb]

end P26Cor210
namespace P26Cor210

/-! ### Semisimple blocks -/

abbrev Vec (d : ℕ) := Fin d → ℂ

structure Blocks (n : ℕ) where
  count : ℕ
  dim : Fin count → ℕ
  positive : ∀ i, 0 < dim i
  equiv : SymmetricAlgebra n ≃ₐ[ℂ] (∀ i, Module.End ℂ (Vec (dim i)))

def blocks (n : ℕ) : Blocks n := by
  classical
  haveI : NeZero (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
  exact Classical.choice (by
    obtain ⟨m, d, hd, ⟨e⟩⟩ :=
      IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (SymmetricAlgebra n)
    exact ⟨⟨m, d, fun i => Nat.pos_of_ne_zero (hd i).out,
      e.trans (AlgEquiv.piCongrRight fun _ => Matrix.toLinAlgEquiv')⟩⟩)

namespace Blocks
variable {n : ℕ} (S : Blocks n)

abbrev Index := Fin S.count
abbrev Space (i : S.Index) := Vec (S.dim i)

def action (i : S.Index) : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (S.Space i) :=
  (Pi.evalAlgHom ℂ _ i).comp S.equiv.toAlgHom

def liftEnd (i : S.Index) (F : Module.End ℂ (S.Space i)) : SymmetricAlgebra n :=
  S.equiv.symm (Pi.single i F)

@[simp] lemma action_liftEnd (i : S.Index) (F : Module.End ℂ (S.Space i)) :
    S.action i (S.liftEnd i F) = F := by
  change S.equiv (S.equiv.symm (Pi.single i F)) i = F
  simp

@[simp] lemma action_liftEnd_other {i k : S.Index} (h : k ≠ i)
    (F : Module.End ℂ (S.Space i)) : S.action k (S.liftEnd i F) = 0 := by
  change S.equiv (S.equiv.symm (Pi.single i F)) k = 0
  simp [h]

lemma ext_action {a b : SymmetricAlgebra n} (h : ∀ i, S.action i a = S.action i b) : a = b :=
  S.equiv.injective (funext h)

lemma liftEnd_mul (i : S.Index) (F G : Module.End ℂ (S.Space i)) :
    S.liftEnd i (F * G) = S.liftEnd i F * S.liftEnd i G := by
  rw [liftEnd, Pi.single_mul, map_mul]
  rfl

lemma liftEnd_act_mul (i : S.Index) (a : SymmetricAlgebra n) (F : Module.End ℂ (S.Space i)) :
    S.liftEnd i (S.action i a * F) = a * S.liftEnd i F := by
  apply S.ext_action
  intro k
  by_cases hk : k = i
  · subst k
    simp
  · simp [hk]

lemma liftEnd_mul_act (i : S.Index) (a : SymmetricAlgebra n) (F : Module.End ℂ (S.Space i)) :
    S.liftEnd i (F * S.action i a) = S.liftEnd i F * a := by
  apply S.ext_action
  intro k
  by_cases hk : k = i
  · subst k
    simp
  · simp [hk]

lemma liftEnd_sum {ι : Type*} (i : S.Index) (f : ι → Module.End ℂ (S.Space i)) (s : Finset ι) :
    S.liftEnd i (∑ j ∈ s, f j) = ∑ j ∈ s, S.liftEnd i (f j) := by
  apply S.ext_action
  intro k
  by_cases hk : k = i
  · subst k
    simp
  · simp [hk]

lemma liftEnd_smul (i : S.Index) (c : ℂ) (F : Module.End ℂ (S.Space i)) :
    S.liftEnd i (c • F) = c • S.liftEnd i F := by
  apply S.ext_action
  intro k
  by_cases hk : k = i
  · subst k
    simp
  · simp [hk]

abbrev centralProjection (i : S.Index) : SymmetricAlgebra n := S.liftEnd i 1

lemma centralProjection_mem_center (i : S.Index) :
    S.centralProjection i ∈ Subalgebra.center ℂ (SymmetricAlgebra n) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  rw [← S.liftEnd_act_mul, ← S.liftEnd_mul_act, mul_one, one_mul]

lemma centralProjection_idem (i : S.Index) :
    S.centralProjection i * S.centralProjection i = S.centralProjection i := by
  rw [← S.liftEnd_mul, mul_one]

lemma sum_centralProjection : ∑ i, S.centralProjection i = 1 := by
  apply S.ext_action
  intro k
  rw [map_sum, map_one, Finset.sum_eq_single k]
  · simp
  · intro j _ h
    exact S.action_liftEnd_other (Ne.symm h) 1
  · simp

lemma liftEnd_comm_of_comm (i : S.Index) {a : SymmetricAlgebra n}
    {F : Module.End ℂ (S.Space i)} (h : Commute (S.action i a) F) :
    Commute a (S.liftEnd i F) := by
  show a * _ = _ * a
  rw [← S.liftEnd_act_mul, ← S.liftEnd_mul_act, h.eq]

private def coord (i : S.Index) (j : Fin (S.dim i)) : S.Space i →ₗ[ℂ] ℂ :=
  LinearMap.proj j

private abbrev unitVector (i : S.Index) (j : Fin (S.dim i)) : S.Space i := Pi.single j 1

private abbrev column (i : S.Index) (j : Fin (S.dim i)) (w : S.Space i) :
    Module.End ℂ (S.Space i) := (S.coord i j).smulRight w

private lemma column_apply (i : S.Index) (j : Fin (S.dim i)) (w v : S.Space i) :
    S.column i j w v = v j • w := rfl

private lemma col_mul (i : S.Index) (j : Fin (S.dim i)) (F : Module.End ℂ (S.Space i))
    (w : S.Space i) : F * S.column i j w = S.column i j (F w) := by
  apply LinearMap.ext
  intro v
  simp only [Module.End.mul_apply, column_apply, map_smul]

private lemma col_smul (i : S.Index) (j : Fin (S.dim i)) (c : ℂ) (v : S.Space i) :
    S.column i j (c • v) = c • S.column i j v := by
  apply LinearMap.ext
  intro w
  simp only [column_apply, LinearMap.smul_apply, smul_smul, mul_comm]

private lemma col_add (i : S.Index) (j : Fin (S.dim i)) (v w : S.Space i) :
    S.column i j (v + w) = S.column i j v + S.column i j w := by
  apply LinearMap.ext
  intro x
  simp only [column_apply, LinearMap.add_apply, smul_add]

private lemma sum_diag_columns (i : S.Index) :
    ∑ j, S.column i j (S.unitVector i j) = 1 := by
  apply LinearMap.ext
  intro v
  ext j
  simp only [LinearMap.sum_apply, Module.End.one_apply, column_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [Pi.single_eq_of_ne h.symm]
  · simp

section Intertwiner
variable {D : ℕ} (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D))

/-- Apply a column endomorphism to a fixed vector to produce an equivariant map. -/
def columnIntertwiner (i : S.Index) (j : Fin (S.dim i)) (v : Vec D) :
    S.Space i →ₗ[ℂ] Vec D where
  toFun w := ρ (S.liftEnd i (S.column i j w)) v
  map_add' w w' := by
    rw [S.col_add]
    have h : S.liftEnd i (S.column i j w + S.column i j w') =
        S.liftEnd i (S.column i j w) + S.liftEnd i (S.column i j w') := by
      apply S.ext_action
      intro k
      by_cases hk : k = i
      · subst k
        simp
      · simp [hk]
    rw [h, map_add, LinearMap.add_apply]
  map_smul' c w := by
    rw [RingHom.id_apply, S.col_smul, S.liftEnd_smul, map_smul, LinearMap.smul_apply]

lemma columnIntertwiner_equivariant (i : S.Index) (j : Fin (S.dim i)) (v : Vec D) :
    S.columnIntertwiner ρ i j v ∈ intertwiningSpace ρ (S.action i) := by
  intro a w
  change ρ (S.liftEnd i (S.column i j (S.action i a w))) v =
    ρ a (ρ (S.liftEnd i (S.column i j w)) v)
  rw [← S.col_mul, S.liftEnd_act_mul, map_mul, Module.End.mul_apply]

lemma columnIntertwiner_sum (i : S.Index) (v : Vec D) :
    (∑ j, S.columnIntertwiner ρ i j v (S.unitVector i j)) =
      ρ (S.centralProjection i) v := by
  change (∑ j, ρ (S.liftEnd i (S.column i j (S.unitVector i j))) v) = _
  rw [← LinearMap.sum_apply, ← map_sum, ← S.liftEnd_sum, S.sum_diag_columns]

lemma block_action_irreducible (i : S.Index) : IsIrreducibleAlgebra (S.action i) := by
  refine ⟨S.positive i, fun U hU => or_iff_not_imp_left.mpr fun h => ?_⟩
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! ha
    exact hv₀ (funext ha)
  apply top_unique
  intro w _
  have he := hU (S.liftEnd i (S.column i j ((v j)⁻¹ • w))) v hv
  rwa [S.action_liftEnd, S.column_apply, smul_smul, mul_inv_cancel₀ hj, one_smul] at he

lemma injective_of_nonzero_intertwiner (i : S.Index) {f : S.Space i →ₗ[ℂ] Vec D}
    (hf : f ∈ intertwiningSpace ρ (S.action i)) (hne : f ≠ 0) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  rcases (S.block_action_irreducible i).2 f.ker (fun a v hv => by
    change f (S.action i a v) = 0
    rw [hf a v, show f v = 0 from hv, map_zero]) with h | h
  · exact h
  · exfalso
    exact hne (LinearMap.ker_eq_top.mp h)

lemma exists_intertwiner_into (i : S.Index) (U : Submodule ℂ (Vec D))
    (hU : ∀ a v, v ∈ U → ρ a v ∈ U) {v : Vec D} (hv : v ∈ U)
    (hne : ρ (S.centralProjection i) v ≠ 0) :
    ∃ f : S.Space i →ₗ[ℂ] Vec D,
      f ∈ intertwiningSpace ρ (S.action i) ∧ Function.Injective f ∧ f.range ≤ U := by
  obtain ⟨j, hj⟩ : ∃ j, S.columnIntertwiner ρ i j v (S.unitVector i j) ≠ 0 := by
    by_contra! h
    apply hne
    rw [← S.columnIntertwiner_sum, Finset.sum_eq_zero fun j _ => h j]
  refine ⟨S.columnIntertwiner ρ i j v, S.columnIntertwiner_equivariant ρ i j v,
    S.injective_of_nonzero_intertwiner ρ i (S.columnIntertwiner_equivariant ρ i j v) ?_, ?_⟩
  · intro he
    exact hj (DFunLike.congr_fun he _)
  · rintro _ ⟨w, rfl⟩
    exact hU _ _ hv

end Intertwiner

end Blocks
end P26Cor210
namespace P26Cor210

/-! ### Irreducible classes and multiplicity-free restriction -/

namespace Blocks
variable {n : ℕ} (S : Blocks n)

def rep (i : S.Index) : IrreducibleRepresentative n :=
  ⟨S.dim i, S.action i, S.block_action_irreducible i⟩

def irrepClass (i : S.Index) : IrreducibleClass n := ⟦S.rep i⟧

lemma irrepClass_injective : Function.Injective S.irrepClass := by
  intro i j h
  by_contra hn
  obtain ⟨e, he⟩ := Quotient.exact h
  change S.Space i ≃ₗ[ℂ] S.Space j at e
  change (∀ a v, e (S.action i a v) = S.action j a (e v)) at he
  let c : Fin (S.dim i) := ⟨0, S.positive i⟩
  have hv := he (S.centralProjection i) (S.unitVector i c)
  simp only [S.action_liftEnd, S.action_liftEnd_other (Ne.symm hn), Module.End.one_apply,
    LinearMap.zero_apply, map_eq_zero_iff _ e.injective] at hv
  have hc := congrFun hv c
  simp at hc

lemma irrepClass_surjective : Function.Surjective S.irrepClass := by
  intro C
  let p := classRepresentative C
  have hp : ⟦p⟧ = C := Quotient.out_eq C
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp p.simple.1
  let v : Vec p.dimension := Pi.single j 1
  have hv : v ≠ 0 := by
    intro e
    have hh := congrFun e j
    simp [v] at hh
  obtain ⟨i, hi⟩ : ∃ i, p.action (S.centralProjection i) v ≠ 0 := by
    by_contra! he
    apply hv
    have hh := congrArg (fun a : SymmetricAlgebra n => p.action a v) S.sum_centralProjection
    simpa only [map_sum, LinearMap.sum_apply, map_one, Module.End.one_apply, he,
      Finset.sum_const_zero] using hh.symm
  obtain ⟨f, hf, hinj, -⟩ := S.exists_intertwiner_into p.action i ⊤ (by simp) (by simp) hi
  have hr : f.range = ⊤ := by
    rcases p.simple.2 f.range (fun a _ ⟨w, hw⟩ => ⟨S.action i a w, by rw [hf a w, hw]⟩) with h | h
    · exfalso
      have hzero := DFunLike.congr_fun (LinearMap.range_eq_bot.mp h) (S.unitVector i ⟨0, S.positive i⟩)
      have hunit := hinj (hzero.trans (map_zero f).symm)
      have hc := congrFun hunit (⟨0, S.positive i⟩ : Fin (S.dim i))
      simp at hc
    · exact h
  refine ⟨i, (Quotient.sound ?_).trans hp⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, LinearMap.range_eq_top.mp hr⟩, hf⟩

def classEquiv : S.Index ≃ IrreducibleClass n :=
  Equiv.ofBijective S.irrepClass ⟨S.irrepClass_injective, S.irrepClass_surjective⟩

lemma exists_equiv_rep (C : IrreducibleClass n) :
    EquivalentRepresentatives (S.rep (S.classEquiv.symm C)) (classRepresentative C) :=
  Quotient.exact ((S.classEquiv.apply_symm_apply C).trans (Quotient.out_eq C).symm)

lemma intertwiner_range_le {D : ℕ} (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D))
    (i : S.Index) {f : S.Space i →ₗ[ℂ] Vec D} (hf : f ∈ intertwiningSpace ρ (S.action i)) :
    f.range ≤ (ρ (S.centralProjection i)).range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨f v, ?_⟩
  rw [← hf (S.centralProjection i) v, S.action_liftEnd, Module.End.one_apply]

lemma iSup_intertwiner_range {D : ℕ} (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D))
    (C : IrreducibleClass n) :
    (⨆ f : intertwiningSpace ρ (classRepresentative C).action, f.val.range) =
      (ρ (S.centralProjection (S.classEquiv.symm C))).range := by
  obtain ⟨e, he⟩ := S.exists_equiv_rep C
  let i := S.classEquiv.symm C
  change S.Space i ≃ₗ[ℂ] Vec (classRepresentative C).dimension at e
  change (∀ a v, e (S.action i a v) = (classRepresentative C).action a (e v)) at he
  change (⨆ f : intertwiningSpace ρ (classRepresentative C).action, f.val.range) =
    (ρ (S.centralProjection i)).range
  apply le_antisymm
  · apply iSup_le
    intro f
    let g := f.val.comp e.toLinearMap
    have hg : g ∈ intertwiningSpace ρ (S.action i) := by
      intro a v
      change f.val (e (S.action i a v)) = ρ a (f.val (e v))
      rw [he a v, f.property a (e v)]
    have h := S.intertwiner_range_le ρ i hg
    rintro _ ⟨v, rfl⟩
    apply h
    exact ⟨e.symm v, by simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]⟩
  · rintro _ ⟨v, rfl⟩
    rw [← S.columnIntertwiner_sum ρ i v]
    apply Submodule.sum_mem
    intro j _
    let g := S.columnIntertwiner ρ i j v
    have hg := S.columnIntertwiner_equivariant ρ i j v
    let f := g.comp e.symm.toLinearMap
    have hf : f ∈ intertwiningSpace ρ (classRepresentative C).action := by
      intro a w
      change g (e.symm ((classRepresentative C).action a w)) = ρ a (g (e.symm w))
      rw [← hg a (e.symm w)]
      congr 1
      apply e.injective
      simpa using (he a (e.symm w)).symm
    apply (le_iSup (fun f : intertwiningSpace ρ (classRepresentative C).action => f.val.range) ⟨f, hf⟩)
    exact ⟨e (S.unitVector i j), by simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, g]⟩

end Blocks

variable {n D : ℕ}

/-- Maschke's theorem supplies a commuting projection onto each invariant subspace. -/
lemma exists_invariant_projection (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D))
    (U : Submodule ℂ (Vec D)) (hU : ∀ a v, v ∈ U → ρ a v ∈ U) :
    ∃ P : Module.End ℂ (Vec D), (∀ a, Commute (ρ a) P) ∧ P.range = U ∧
      ∀ v ∈ U, P v = v := by
  classical
  let : Module (SymmetricAlgebra n) (Vec D) := Module.compHom _ ρ.toRingHom
  have : IsScalarTower ℂ (SymmetricAlgebra n) (Vec D) :=
    IsScalarTower.of_algebraMap_smul fun c v => by
      change ρ (algebraMap ℂ _ c) v = c • v
      rw [AlgHom.commutes]
      rfl
  let R : Submodule (SymmetricAlgebra n) (Vec D) :=
    { U.toAddSubmonoid with smul_mem' := hU }
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
  obtain ⟨Q, hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl R
  let P := (R.projection Q hQ).restrictScalars ℂ
  have hp (v : Vec D) (hv : v ∈ U) : P v = v := Submodule.projection_apply_left hQ ⟨v, hv⟩
  refine ⟨P, ?_, le_antisymm ?_ ?_, hp⟩
  · intro a
    apply LinearMap.ext
    intro v
    exact ((R.projection Q hQ).map_smul a v).symm
  · rintro _ ⟨v, rfl⟩
    exact Submodule.projection_apply_mem hQ v
  · intro v hv
    exact ⟨v, hp v hv⟩

lemma range_stable_of_commute (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D))
    {P : Module.End ℂ (Vec D)} (hP : ∀ a, Commute (ρ a) P) :
    ∀ a v, v ∈ P.range → ρ a v ∈ P.range := by
  rintro a _ ⟨v, rfl⟩
  exact ⟨ρ a v, DFunLike.congr_fun (hP a).eq.symm v⟩

lemma ker_stable_of_commute (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D))
    {P : Module.End ℂ (Vec D)} (hP : ∀ a, Commute (ρ a) P) :
    ∀ a v, v ∈ P.ker → ρ a v ∈ P.ker := by
  intro a v hv
  change P (ρ a v) = 0
  rw [show P (ρ a v) = ρ a (P v) from DFunLike.congr_fun (hP a).eq.symm v]
  rw [show P v = 0 from hv, map_zero]

lemma centralProjection_apply_of_range (S : Blocks n)
    (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D)) (i : S.Index)
    {v : Vec D} (h : v ∈ (ρ (S.centralProjection i)).range) :
    ρ (S.centralProjection i) v = v := by
  obtain ⟨w, rfl⟩ := h
  rw [← Module.End.mul_apply, ← map_mul, S.centralProjection_idem]

lemma range_stable_of_intertwiner (S : Blocks n)
    (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D)) (i : S.Index)
    {f : S.Space i →ₗ[ℂ] Vec D} (hf : f ∈ intertwiningSpace ρ (S.action i)) :
    ∀ a v, v ∈ f.range → ρ a v ∈ f.range := by
  rintro a _ ⟨v, rfl⟩
  exact ⟨S.action i a v, hf a v⟩

/-- If the commutant is commutative, each nonzero isotypic range is a single copy. -/
lemma single_copy (S : Blocks n)
    (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec D))
    (hcomm : ∀ P F : Module.End ℂ (Vec D),
      (∀ a, Commute (ρ a) P) → (∀ a, Commute (ρ a) F) → Commute P F)
    (i : S.Index) (hne : (ρ (S.centralProjection i)).range ≠ ⊥) :
    ∃ f : S.Space i →ₗ[ℂ] Vec D, f ∈ intertwiningSpace ρ (S.action i) ∧
      Function.Injective f ∧ f.range = (ρ (S.centralProjection i)).range := by
  let e := ρ (S.centralProjection i)
  have he (a : SymmetricAlgebra n) : Commute (ρ a) e :=
    (show Commute a (S.centralProjection i) from
      (Subalgebra.mem_center_iff.mp (S.centralProjection_mem_center i)) a).map ρ
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv' : e v ≠ 0 := (centralProjection_apply_of_range S ρ i hv).trans_ne hv₀
  obtain ⟨f, hf, hinj, hle⟩ := S.exists_intertwiner_into ρ i e.range
    (range_stable_of_commute ρ he) hv hv'
  refine ⟨f, hf, hinj, le_antisymm hle ?_⟩
  intro w hw
  by_contra hnot
  obtain ⟨P, hP, hPr, hPf⟩ := exists_invariant_projection ρ f.range
    (range_stable_of_intertwiner S ρ i hf)
  have hPw : P w ∈ f.range := hPr ▸ (show P w ∈ P.range from ⟨w, rfl⟩)
  have heP : e (P w) = P w := centralProjection_apply_of_range S ρ i (hle hPw)
  have hPw' : P (P w) = P w := hPf _ hPw
  let x := w - P w
  have hx : x ∈ P.ker := by
    change P (w - P w) = 0
    rw [map_sub, hPw', sub_self]
  have hx' : e x ≠ 0 := by
    change e (w - P w) ≠ 0
    rw [map_sub, heP, centralProjection_apply_of_range S ρ i hw, sub_ne_zero]
    exact fun h => hnot (h.symm ▸ hPw)
  obtain ⟨g, hg, hginj, hgle⟩ := S.exists_intertwiner_into ρ i P.ker
    (ker_stable_of_commute ρ hP) hx hx'
  let F := (g.comp (LinearEquiv.ofInjective f hinj).symm.toLinearMap).comp
    (P.codRestrict f.range (fun v => hPr ▸ (show P v ∈ P.range from ⟨v, rfl⟩)))
  have hF (v w) (hv : P v = f w) : F v = g w := by
    change g ((LinearEquiv.ofInjective f hinj).symm ⟨P v, _⟩) = g w
    congr 1
    apply (LinearEquiv.ofInjective f hinj).injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext hv
  have hFc (a : SymmetricAlgebra n) : Commute (ρ a) F := by
    apply LinearMap.ext
    intro v
    change ρ a (F v) = F (ρ a v)
    have hr : P v ∈ f.range := hPr ▸ (show P v ∈ P.range from ⟨v, rfl⟩)
    obtain ⟨w, hw⟩ := hr
    rw [hF v w hw.symm, ← hg a w, hF (ρ a v) (S.action i a w)]
    rw [hf a w, hw]
    exact DFunLike.congr_fun (hP a).eq.symm v
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp (S.positive i)
  let v : S.Space i := Pi.single j 1
  have hpv := hPf (f v) (show f v ∈ f.range from ⟨v, rfl⟩)
  have hres := DFunLike.congr_fun (hcomm P F hP hFc).eq (f v)
  change P (F (f v)) = F (P (f v)) at hres
  rw [hpv, hF (f v) v hpv] at hres
  have hk : P (g v) = 0 := hgle ⟨v, rfl⟩
  have heq := hginj (hres.symm.trans hk |>.trans (map_zero g).symm)
  have hc := congrFun heq j
  simp [v] at hc

end P26Cor210
namespace P26Cor210

lemma prefix_incl_groupBasis {m n : ℕ} (h : m ≤ n) (g : PermN m) :
    prefixInclusion h (groupBasis g) = groupBasis (g.viaEmbedding (prefixEmbedding h)) := by
  simp [prefixInclusion, MonoidAlgebra.of_apply, Equiv.Perm.viaEmbeddingHom_apply]

lemma prefix_inclusion_trans {m n p : ℕ} (h : m ≤ n) (k : n ≤ p) (a : SymmetricAlgebra m) :
    prefixInclusion k (prefixInclusion h a) = prefixInclusion (h.trans k) a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change prefixInclusion k (prefixInclusion h (groupBasis g)) = _
    simp only [prefix_incl_groupBasis]
    congr 1
    apply Equiv.ext
    intro i
    by_cases hi : i.val < m
    · let x : Fin m := ⟨i.val, hi⟩
      have hx : prefixEmbedding (h.trans k) x = i := Fin.ext rfl
      have hxx : prefixEmbedding k (prefixEmbedding h x) = prefixEmbedding (h.trans k) x := rfl
      rw [← hx, ← hxx, Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, hxx,
        Equiv.Perm.viaEmbedding_apply]
      rfl
    · have hn : i ∉ Set.range (prefixEmbedding (h.trans k)) := by
        rintro ⟨j, rfl⟩
        exact hi j.isLt
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hn]
      by_cases hk : i.val < n
      · let j : Fin n := ⟨i.val, hk⟩
        have hj : prefixEmbedding k j = i := Fin.ext rfl
        rw [← hj, Equiv.Perm.viaEmbedding_apply]
        have hj' : j ∉ Set.range (prefixEmbedding h) := by
          rintro ⟨x, hx⟩
          exact hi (show j.val < m by rw [← hx]; exact x.isLt)
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hj']
      · apply Equiv.Perm.viaEmbedding_apply_of_notMem
        rintro ⟨j, rfl⟩
        exact hk j.isLt
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]

lemma prefix_inclusion_refl {n : ℕ} (a : SymmetricAlgebra n) : prefixInclusion (le_refl n) a = a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change prefixInclusion (le_refl n) (groupBasis g) = _
    rw [prefix_incl_groupBasis]
    congr 1
    apply Equiv.ext
    intro x
    have he (i : Fin n) : prefixEmbedding (le_refl n) i = i := Fin.ext rfl
    calc
      _ = (g.viaEmbedding (prefixEmbedding (le_refl n))) (prefixEmbedding (le_refl n) x) :=
        congrArg _ (he x).symm
      _ = _ := (Equiv.Perm.viaEmbedding_apply _ _ _).trans (he (g x))
  | add a b ha hb => simp [ha, hb]
  | smul r a ha => simp [ha]

lemma prefix_center_commute {m k n : ℕ} (hm : m ≤ n) (hk : k ≤ n)
    {a : SymmetricAlgebra m} {b : SymmetricAlgebra k}
    (ha : a ∈ Subalgebra.center ℂ (SymmetricAlgebra m))
    (hb : b ∈ Subalgebra.center ℂ (SymmetricAlgebra k)) :
    Commute (prefixInclusion hm a) (prefixInclusion hk b) := by
  rcases le_total m k with h | h
  · rw [← prefix_inclusion_trans h hk]
    exact (show Commute (prefixInclusion h a) b from Subalgebra.mem_center_iff.mp hb _).map _
  · rw [← prefix_inclusion_trans h hm]
    exact (show Commute (prefixInclusion h b) a from Subalgebra.mem_center_iff.mp ha _).symm.map _

lemma gz_commutative (n : ℕ) : IsCommutativeSubalgebra (gzAlgebra n) := by
  intro x hx y hy
  have aux (b : SymmetricAlgebra n)
      (hb : ∃ m, ∃ h : m ≤ n, b ∈ prefixCenter h) :
      gzAlgebra n ≤ Subalgebra.centralizer ℂ ({b} : Set (SymmetricAlgebra n)) := by
    apply Algebra.adjoin_le
    rintro a ⟨i, hi, a', ha', rfl⟩
    obtain ⟨j, hj, b', hb', rfl⟩ := hb
    exact (Subalgebra.mem_centralizer_iff (R := ℂ)).mpr fun c hc =>
      (Set.mem_singleton_iff.mp hc).symm ▸ (prefix_center_commute hj hi hb' ha').eq
  have hall : gzAlgebra n ≤ Subalgebra.centralizer ℂ ({x} : Set (SymmetricAlgebra n)) := by
    apply Algebra.adjoin_le
    intro b hb
    exact (Subalgebra.mem_centralizer_iff (R := ℂ)).mpr fun c hc =>
      (Set.mem_singleton_iff.mp hc).symm ▸
        (((Subalgebra.mem_centralizer_iff (R := ℂ)).mp (aux b hb hx)) b (Set.mem_singleton b)).symm
  exact ((Subalgebra.mem_centralizer_iff (R := ℂ)).mp (hall hy)) x (Set.mem_singleton x)

lemma restriction_commutant_comm {n : ℕ} (k : (blocks (n + 1)).Index)
    (P F : Module.End ℂ ((blocks (n + 1)).Space k))
    (hP : ∀ a, Commute ((blocks (n + 1)).action k (prefixInclusion (Nat.le_succ n) a)) P)
    (hF : ∀ a, Commute ((blocks (n + 1)).action k (prefixInclusion (Nat.le_succ n) a)) F) :
    Commute P F := by
  let S := blocks (n + 1)
  have mem (T : Module.End ℂ (S.Space k))
      (h : ∀ a, Commute (S.action k (prefixInclusion (Nat.le_succ n) a)) T) :
      S.liftEnd k T ∈ adjacentCentralizer n := by
    apply (Subalgebra.mem_centralizer_iff (R := ℂ)).mpr
    rintro _ ⟨a, rfl⟩
    exact (S.liftEnd_comm_of_comm k (h a)).eq
  have h : Commute (S.liftEnd k P) (S.liftEnd k F) :=
    adjacentCentralizer_commutative n _ (mem P hP) _ (mem F hF)
  simpa only [S.action_liftEnd] using h.map (S.action k)

lemma restriction_copy {n : ℕ} (j : (blocks n).Index) (k : (blocks (n + 1)).Index)
    (hne : ((blocks (n + 1)).action k
        (prefixInclusion (Nat.le_succ n) ((blocks n).centralProjection j))).range ≠ ⊥) :
    ∃ f : (blocks n).Space j →ₗ[ℂ] (blocks (n + 1)).Space k,
      f ∈ intertwiningSpace ((blocks (n + 1)).action k |>.comp (prefixInclusion (Nat.le_succ n)))
        ((blocks n).action j) ∧ Function.Injective f ∧
      f.range = ((blocks (n + 1)).action k
        (prefixInclusion (Nat.le_succ n) ((blocks n).centralProjection j))).range :=
  single_copy (blocks n) (((blocks (n + 1)).action k).comp (prefixInclusion (Nat.le_succ n)))
    (restriction_commutant_comm k) j hne

lemma equivalent_ranges_eq_bot {n d e : ℕ}
    (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec d))
    (σ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec e))
    (f : Vec d ≃ₗ[ℂ] Vec e) (hf : ∀ a v, f (ρ a v) = σ a (f v)) (a : SymmetricAlgebra n) :
    (ρ a).range = ⊥ ↔ (σ a).range = ⊥ := by
  simp only [LinearMap.range_eq_bot, LinearMap.ext_iff, LinearMap.zero_apply]
  exact ⟨fun h v => by rw [← f.apply_symm_apply v, ← hf, h, map_zero],
    fun h v => f.injective (by rw [hf, h, map_zero])⟩

lemma intertwiner_iSup_ne_bot_iff {n d e : ℕ}
    (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec d))
    (σ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec e)) :
    (⨆ f : intertwiningSpace ρ σ, f.val.range) ≠ ⊥ ↔
      0 < Module.finrank ℂ (intertwiningSpace ρ σ) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ne_eq, Submodule.finrank_eq_zero]
  apply not_congr
  constructor
  · intro h
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    let g : intertwiningSpace ρ σ := ⟨f, hf⟩
    have hle : f.range ≤ ⊥ := h ▸ (le_iSup (fun g : intertwiningSpace ρ σ => g.val.range) g)
    exact LinearMap.range_eq_bot.mp (le_bot_iff.mp hle)
  · intro h
    apply le_antisymm _ bot_le
    refine iSup_le fun f => ?_
    have hf : f.val = 0 := (Submodule.eq_bot_iff _).mp h _ f.property
    rw [hf, LinearMap.range_zero]

lemma branching_iff_range {n : ℕ} (j : (blocks n).Index) (k : (blocks (n + 1)).Index) :
    0 < branchingMultiplicity ((blocks n).classEquiv j) ((blocks (n + 1)).classEquiv k) ↔
      ((blocks (n + 1)).action k
        (prefixInclusion (Nat.le_succ n) ((blocks n).centralProjection j))).range ≠ ⊥ := by
  let S := blocks (n + 1)
  let T := blocks n
  let C := T.classEquiv j
  let D := S.classEquiv k
  let ρ := (classRepresentative D).action
  let h := Nat.le_succ n
  change 0 < Module.finrank ℂ (intertwiningSpace (ρ.comp (prefixInclusion h))
    (classRepresentative C).action) ↔ _
  rw [← intertwiner_iSup_ne_bot_iff, T.iSup_intertwiner_range]
  have hj : T.classEquiv.symm C = j := T.classEquiv.symm_apply_apply _
  rw [hj]
  change (ρ (prefixInclusion h (T.centralProjection j))).range ≠ ⊥ ↔ _
  obtain ⟨e, he⟩ := S.exists_equiv_rep D
  have hk : S.classEquiv.symm D = k := S.classEquiv.symm_apply_apply _
  revert e he
  rw [hk]
  intro e he
  exact not_congr (equivalent_ranges_eq_bot (S.action k) ρ e he _).symm

end P26Cor210
namespace P26Cor210

/-! ### Path projections -/

open scoped IsMulCommutative

instance gzIsMulCommutative (n : ℕ) : IsMulCommutative (gzAlgebra n) :=
  ⟨⟨fun a b => Subtype.ext (gz_commutative n a.1 a.2 b.1 b.2)⟩⟩

abbrev BlockIndex (n : ℕ) := (blocks n).Index
abbrev BlockPath (n : ℕ) := (i : Fin (n + 1)) → BlockIndex i.val

def vertexProjection {m n : ℕ} (h : m ≤ n) (j : BlockIndex m) : gzAlgebra n :=
  ⟨prefixInclusion h ((blocks m).centralProjection j),
    Algebra.subset_adjoin ⟨m, h, (blocks m).centralProjection j,
      (blocks m).centralProjection_mem_center j, rfl⟩⟩

lemma sum_vertexProjection {m n : ℕ} (h : m ≤ n) :
    ∑ j, vertexProjection h j = 1 := by
  apply Subtype.ext
  change (gzAlgebra n).val (∑ j, vertexProjection h j) = (gzAlgebra n).val 1
  rw [map_sum, map_one]
  change (∑ j, prefixInclusion h ((blocks m).centralProjection j)) = 1
  rw [← map_sum, (blocks m).sum_centralProjection, map_one]

lemma vertexProjection_mul_same {m n : ℕ} (h : m ≤ n) (j : BlockIndex m) :
    vertexProjection h j * vertexProjection h j = vertexProjection h j := by
  apply Subtype.ext
  change prefixInclusion h _ * prefixInclusion h _ = prefixInclusion h _
  rw [← map_mul, (blocks m).centralProjection_idem]

lemma vertexProjection_mul_ne {m n : ℕ} (h : m ≤ n) {j k : BlockIndex m} (hne : j ≠ k) :
    vertexProjection h j * vertexProjection h k = 0 := by
  have hmul : (blocks m).centralProjection j * (blocks m).centralProjection k = 0 := by
    apply (blocks m).ext_action
    intro i
    by_cases hi : i = j
    · subst i
      simp [hne]
    · simp [hi]
  apply Subtype.ext
  change prefixInclusion h _ * prefixInclusion h _ = 0
  rw [← map_mul, hmul, map_zero]

def pathProjection {n : ℕ} (p : BlockPath n) : gzAlgebra n :=
  ∏ i : Fin (n + 1), vertexProjection (Nat.le_of_lt_succ i.isLt) (p i)

lemma pathProjection_idem {n : ℕ} (p : BlockPath n) :
    pathProjection p * pathProjection p = pathProjection p := by
  unfold pathProjection
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => vertexProjection_mul_same _ _

lemma pathProjection_mul_ne {n : ℕ} {p q : BlockPath n} (h : p ≠ q) :
    pathProjection p * pathProjection q = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! hc
    exact h (funext hc)
  unfold pathProjection
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (vertexProjection_mul_ne _ hi)

lemma sum_pathProjection (n : ℕ) : ∑ p : BlockPath n, pathProjection p = 1 := by
  classical
  unfold pathProjection
  rw [← Fintype.prod_sum]
  simp only [sum_vertexProjection, Finset.prod_const_one]

lemma pathProjection_mul_vertex {n : ℕ} (p : BlockPath n) (i : Fin (n + 1)) :
    vertexProjection (Nat.le_of_lt_succ i.isLt) (p i) * pathProjection p = pathProjection p := by
  let t := fun j : Fin (n + 1) => vertexProjection (Nat.le_of_lt_succ j.isLt) (p j)
  change t i * (∏ j, t j) = ∏ j, t j
  conv_lhs => rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i), ← mul_assoc]
  rw [show t i * t i = t i from vertexProjection_mul_same _ _, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

def dropLast {n : ℕ} (p : BlockPath (n + 1)) : BlockPath n := fun i => p i.castSucc

def blockEdge {n : ℕ} (j : BlockIndex n) (k : BlockIndex (n + 1)) : Prop :=
  ((blocks (n + 1)).action k (prefixInclusion (Nat.le_succ n) ((blocks n).centralProjection j))).range ≠ ⊥

def IsBlockPath {n : ℕ} (p : BlockPath n) : Prop :=
  ∀ i : Fin n, blockEdge (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

lemma isBlockPath_succ {n : ℕ} (p : BlockPath (n + 1)) :
    IsBlockPath p ↔ IsBlockPath (dropLast p) ∧ blockEdge (dropLast p (Fin.last n)) (p (Fin.last (n + 1))) := by
  constructor
  · intro h
    exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩
  · rintro ⟨h, h'⟩ i
    induction i using Fin.lastCases with
    | cast i => exact h i
    | last => exact h'

lemma coe_pathProjection {n : ℕ} (p : BlockPath n) :
    (pathProjection p).val = (List.ofFn fun i : Fin (n + 1) =>
      prefixInclusion (Nat.le_of_lt_succ i.isLt) ((blocks i.val).centralProjection (p i))).prod := by
  unfold pathProjection
  rw [← List.prod_ofFn]
  change (gzAlgebra n).val (List.ofFn fun i => vertexProjection _ (p i)).prod = _
  rw [map_list_prod, List.map_ofFn]
  rfl

lemma pathProjection_succ {n : ℕ} (p : BlockPath (n + 1)) :
    (pathProjection p).val = prefixInclusion (Nat.le_succ n) (pathProjection (dropLast p)).val *
      (blocks (n + 1)).centralProjection (p (Fin.last (n + 1))) := by
  rw [coe_pathProjection p, List.ofFn_succ', List.prod_concat, prefix_inclusion_refl,
    coe_pathProjection (dropLast p), map_list_prod, List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext i
  exact (prefix_inclusion_trans (Nat.le_of_lt_succ i.isLt) (Nat.le_succ n) _).symm

lemma action_pathProjection_of_ne {n : ℕ} (p : BlockPath n) {k : BlockIndex n}
    (h : k ≠ p (Fin.last n)) : (blocks n).action k (pathProjection p).val = 0 := by
  have hh := congrArg (fun a : gzAlgebra n => (blocks n).action k a.val)
    (pathProjection_mul_vertex p (Fin.last n))
  change (blocks n).action k
    (prefixInclusion (le_refl n) ((blocks n).centralProjection (p (Fin.last n))) *
      (pathProjection p).val) = _ at hh
  rw [prefix_inclusion_refl, map_mul, Blocks.action_liftEnd_other _ h, zero_mul] at hh
  exact hh.symm

lemma block_zero_dim (j : BlockIndex 0) : (blocks 0).dim j = 1 := by
  have hdim : Module.finrank ℂ (SymmetricAlgebra 0) = 1 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 0)) ℂ), Fintype.card_unique]
  let c : Fin ((blocks 0).dim j) := ⟨0, (blocks 0).positive j⟩
  let f : SymmetricAlgebra 0 →ₗ[ℂ] (blocks 0).Space j :=
    (LinearMap.applyₗ' ℂ (Pi.single c 1)).comp ((blocks 0).action j).toLinearMap
  have hf : Function.Surjective f := by
    intro w
    refine ⟨(blocks 0).liftEnd j ((LinearMap.proj c).smulRight w), ?_⟩
    change (blocks 0).action j ((blocks 0).liftEnd j ((LinearMap.proj c).smulRight w))
      (Pi.single c 1) = w
    rw [Blocks.action_liftEnd, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Pi.single_eq_same, one_smul]
  have hl := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_pi, Fintype.card_fin, hdim] at hl
  exact le_antisymm hl ((blocks 0).positive j)

set_option maxHeartbeats 800000 in
open Classical in
lemma action_pathProjection_rank (n : ℕ) (p : BlockPath n) :
    Module.finrank ℂ (((blocks n).action (p (Fin.last n)) (pathProjection p).val).range) =
      if IsBlockPath p then 1 else 0 := by
  classical
  induction n with
  | zero =>
    have hvalid : IsBlockPath p := fun i => Fin.elim0 i
    have hp : (pathProjection p).val = (blocks 0).centralProjection (p (Fin.last 0)) := by
      rw [coe_pathProjection, List.ofFn_succ', List.ofFn_zero, List.concat_nil,
        List.prod_cons, List.prod_nil, mul_one, prefix_inclusion_refl]
      rfl
    rw [if_pos hvalid, hp, Blocks.action_liftEnd]
    change Module.finrank ℂ (LinearMap.id (R := ℂ) (M := (blocks 0).Space (p (Fin.last 0)))).range = 1
    rw [LinearMap.range_id, (Submodule.topEquiv (R := ℂ)).finrank_eq, Module.finrank_pi,
      Fintype.card_fin, block_zero_dim]
  | succ n ih =>
    let q := dropLast p
    let j : BlockIndex n := q (Fin.last n)
    let k : BlockIndex (n + 1) := p (Fin.last (n + 1))
    let h := Nat.le_succ n
    let a := (pathProjection q).val
    let e := (blocks n).centralProjection j
    let ρ := ((blocks (n + 1)).action k).comp (prefixInclusion h)
    have ha : e * a = a := by
      have hh := congrArg Subtype.val (pathProjection_mul_vertex q (Fin.last n))
      change prefixInclusion (le_refl n) e * a = a at hh
      rwa [prefix_inclusion_refl] at hh
    have ha' : a * e = a := ((Subalgebra.mem_center_iff.mp
      ((blocks n).centralProjection_mem_center j)) a).trans ha
    have hρ : ρ a * ρ e = ρ a := by rw [← map_mul, ha']
    have hrange : ((blocks (n + 1)).action k (pathProjection p).val).range = (ρ a).range := by
      rw [pathProjection_succ, map_mul, Blocks.action_liftEnd, mul_one]
      rfl
    change Module.finrank ℂ (((blocks (n + 1)).action k (pathProjection p).val).range) = _
    rw [hrange, isBlockPath_succ]
    by_cases he : blockEdge j k
    · have he' : (ρ e).range ≠ ⊥ := he
      obtain ⟨f, hf, hfinj, hfr⟩ := restriction_copy j k he'
      change f.range = (ρ e).range at hfr
      change (∀ b w, f ((blocks n).action j b w) = ρ b (f w)) at hf
      have hr : (ρ a).range = LinearMap.range (f.comp ((blocks n).action j a)) := by
        apply le_antisymm
        · rintro _ ⟨v, rfl⟩
          obtain ⟨w, hw⟩ : ρ e v ∈ f.range := hfr ▸ (show ρ e v ∈ (ρ e).range from ⟨v, rfl⟩)
          refine ⟨w, ?_⟩
          rw [LinearMap.comp_apply, hf, hw, ← Module.End.mul_apply, hρ]
        · rintro _ ⟨w, rfl⟩
          exact ⟨f w, (hf a w).symm⟩
      have heq : Module.finrank ℂ (LinearMap.range (f.comp ((blocks n).action j a))) =
          Module.finrank ℂ (((blocks n).action j a).range) := by
        rw [LinearMap.range_comp]
        exact (Submodule.equivMapOfInjective f hfinj _).finrank_eq.symm
      rw [hr, heq, ih q]
      have he₀ : blockEdge (dropLast p (Fin.last n)) (p (Fin.last (n + 1))) := he
      simp [he₀, q]
    · have he' : ρ e = 0 := LinearMap.range_eq_bot.mp (not_ne_iff.mp he)
      have hzero : ρ a = 0 := hρ.symm.trans (by rw [he', mul_zero])
      have he₀ : ¬ blockEdge (dropLast p (Fin.last n)) (p (Fin.last (n + 1))) := he
      simp [hzero, he₀]

end P26Cor210
namespace P26Cor210

/-! ### The centralizer of the Gelfand–Tsetlin algebra -/

lemma apply_of_mem_range_idempotent {d : ℕ} {P : Module.End ℂ (Vec d)}
    (hP : P * P = P) {v : Vec d} (hv : v ∈ P.range) : P v = v := by
  obtain ⟨w, rfl⟩ := hv
  exact LinearMap.congr_fun hP w

lemma path_action_idempotent {n d : ℕ} (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec d))
    (p : BlockPath n) : ρ (pathProjection p).val * ρ (pathProjection p).val = ρ (pathProjection p).val :=
  map_mul ρ _ _ |>.symm.trans (congrArg (fun a : gzAlgebra n => ρ a.val) (pathProjection_idem p))

lemma action_pathProjection_invalid {n : ℕ} (p : BlockPath n) (hp : ¬ IsBlockPath p) :
    (pathProjection p).val = 0 := by
  apply (blocks n).ext_action
  intro k
  rw [map_zero]
  by_cases hk : k = p (Fin.last n)
  · subst k
    apply LinearMap.range_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    rw [action_pathProjection_rank, if_neg hp]
  · exact action_pathProjection_of_ne p hk

lemma pathProjection_scalar {n : ℕ} (p : BlockPath n) (x : SymmetricAlgebra n)
    (hx : Commute x (pathProjection p).val) :
    ∃ c : ℂ, x * (pathProjection p).val = c • (pathProjection p).val := by
  classical
  by_cases hp : IsBlockPath p
  · let k : BlockIndex n := p (Fin.last n)
    let a := (pathProjection p).val
    let P := (blocks n).action k a
    let F := (blocks n).action k x
    have hPF : Commute F P := hx.map ((blocks n).action k)
    have hr : Module.finrank ℂ P.range = 1 := by
      change Module.finrank ℂ (((blocks n).action (p (Fin.last n)) (pathProjection p).val).range) = 1
      rw [action_pathProjection_rank, if_pos hp]
    have hn : P.range ≠ ⊥ := by
      intro h
      have hz := (Submodule.finrank_eq_zero (R := ℂ)).mpr h
      exact Nat.zero_ne_one (hz.symm.trans hr)
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hr hv hv₀
    have hFv : F v ∈ P.range := by
      obtain ⟨w, hw⟩ := hv
      exact ⟨F w, (LinearMap.congr_fun hPF.eq w).symm.trans (congrArg F hw)⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hFv)
    refine ⟨c, (blocks n).ext_action fun j => ?_⟩
    rw [map_mul, map_smul]
    by_cases hj : j = k
    · subst j
      apply LinearMap.ext
      intro z
      change F (P z) = c • P z
      have hz : P z ∈ P.range := ⟨z, rfl⟩
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hz)
      rw [← hb, map_smul, ← hc, smul_smul, smul_smul, mul_comm b c]
    · rw [action_pathProjection_of_ne p hj, mul_zero, smul_zero]
  · rw [action_pathProjection_invalid p hp]
    exact ⟨0, by simp⟩

lemma gz_maximal (n : ℕ) : IsMaximalCommutative (gzAlgebra n) := by
  classical
  refine ⟨gz_commutative n, fun D hD hc => le_antisymm ?_ hD⟩
  intro x hx
  choose c h using fun p : BlockPath n => pathProjection_scalar p x (hc x hx _ (hD (pathProjection p).2))
  have hsum : (∑ p : BlockPath n, (pathProjection p).val) = 1 := by
    have hh := congrArg ((gzAlgebra n).val) (sum_pathProjection n)
    rwa [map_sum, map_one] at hh
  have hxsum : x = ∑ p : BlockPath n, c p • (pathProjection p).val := by
    rw [← mul_one x, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => h p
  rw [hxsum]
  exact (gzAlgebra n).sum_mem fun p _ => (gzAlgebra n).smul_mem (pathProjection p).2 (c p)

end P26Cor210
namespace P26Cor210

/-! ### Canonical lines and unit basis -/

lemma mem_range_path_iff {n d : ℕ} (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec d))
    (p : BlockPath n) (v : Vec d) :
    v ∈ (ρ (pathProjection p).val).range ↔
      ∀ i : Fin (n + 1), v ∈ (ρ (vertexProjection (Nat.le_of_lt_succ i.isLt) (p i)).val).range := by
  constructor
  · rintro ⟨w, rfl⟩ i
    refine ⟨ρ (pathProjection p).val w, ?_⟩
    have h := congrArg (fun a : gzAlgebra n => ρ a.val) (pathProjection_mul_vertex p i)
    change ρ (_ * _) = ρ (pathProjection p).val at h
    rw [map_mul] at h
    exact LinearMap.congr_fun h w
  · intro h
    have hv (i : Fin (n + 1)) : ρ (vertexProjection (Nat.le_of_lt_succ i.isLt) (p i)).val v = v := by
      apply apply_of_mem_range_idempotent _ (h i)
      exact (map_mul ρ _ _).symm.trans (congrArg (fun a : gzAlgebra n => ρ a.val)
        (vertexProjection_mul_same _ _))
    have hprod : ∀ l : List (Module.End ℂ (Vec d)), (∀ P ∈ l, P v = v) → l.prod v = v := by
      intro l
      induction l with
      | nil => simp
      | cons P l ih =>
        intro hl
        rw [List.prod_cons, Module.End.mul_apply, ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))]
        exact hl P List.mem_cons_self
    refine ⟨v, ?_⟩
    rw [coe_pathProjection, map_list_prod, List.map_ofFn]
    apply hprod
    intro P hP
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    exact hv i

def toBlockPath {n : ℕ} (T : BranchingPath n) : BlockPath n :=
  fun i => (blocks i.val).classEquiv.symm (T.vertex i)

lemma toBlockPath_valid {n : ℕ} (T : BranchingPath n) : IsBlockPath (toBlockPath T) := by
  intro i
  apply (branching_iff_range _ _).mp
  simpa only [toBlockPath, Equiv.apply_symm_apply] using T.edge i

def fromBlockPath {n : ℕ} (p : BlockPath n) (hp : IsBlockPath p) : BranchingPath n where
  vertex i := (blocks i.val).classEquiv (p i)
  edge i := (branching_iff_range _ _).mpr (hp i)

lemma canonicalLine_eq_range {n : ℕ} (C : IrreducibleClass n) (T : BranchingPath n) :
    canonicalLine C T = ((classRepresentative C).action (pathProjection (toBlockPath T)).val).range := by
  ext v
  rw [canonicalLine, Submodule.mem_iInf, mem_range_path_iff]
  apply forall_congr'
  intro i
  rw [restrictedIsotypic, (blocks i.val).iSup_intertwiner_range]
  rfl

lemma equivariant_range_equiv {n d e : ℕ}
    (ρ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec d))
    (σ : SymmetricAlgebra n →ₐ[ℂ] Module.End ℂ (Vec e))
    (f : Vec d ≃ₗ[ℂ] Vec e) (hf : ∀ a v, f (ρ a v) = σ a (f v)) (a : SymmetricAlgebra n) :
    Module.finrank ℂ (ρ a).range = Module.finrank ℂ (σ a).range := by
  have hr : (ρ a).range.map f.toLinearMap = (σ a).range := by
    rw [← LinearMap.range_comp]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨f v, (hf a v).symm⟩
    · rintro _ ⟨w, rfl⟩
      exact ⟨f.symm w, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hf,
        LinearEquiv.apply_symm_apply]⟩
  rw [← hr]
  exact (Submodule.equivMapOfInjective f.toLinearMap f.injective _).finrank_eq

lemma branch_finrank {n : ℕ} (C : IrreducibleClass n) (T : BranchingPathsToClass C) :
    Module.finrank ℂ (canonicalLine C T.val) = 1 := by
  let k := (blocks n).classEquiv.symm C
  let p := toBlockPath T.val
  have hp : p (Fin.last n) = k := congrArg ((blocks n).classEquiv.symm) T.property
  obtain ⟨e, he⟩ := (blocks n).exists_equiv_rep C
  rw [canonicalLine_eq_range, ← equivariant_range_equiv _ _ e he]
  change Module.finrank ℂ (((blocks n).action k (pathProjection p).val).range) = 1
  rw [← hp, action_pathProjection_rank, if_pos (toBlockPath_valid _)]

lemma blockPath_injective {n : ℕ} (C : IrreducibleClass n) :
    Function.Injective (fun T : BranchingPathsToClass C => toBlockPath T.val) := by
  intro T U h
  apply Subtype.ext
  have hv : T.val.vertex = U.val.vertex := by
    funext i
    exact (blocks i.val).classEquiv.symm.injective (congrFun h i)
  cases T with
  | mk T hT =>
    cases U with
    | mk U hU =>
      cases T
      cases U
      cases hv
      rfl

lemma action_path_wrong_endpoint {n : ℕ} (C : IrreducibleClass n) (p : BlockPath n)
    (h : p (Fin.last n) ≠ (blocks n).classEquiv.symm C) :
    (classRepresentative C).action (pathProjection p).val = 0 := by
  obtain ⟨e, he⟩ := (blocks n).exists_equiv_rep C
  apply LinearMap.range_eq_bot.mp
  apply (equivalent_ranges_eq_bot _ _ e he _).mp
  change ((blocks n).action ((blocks n).classEquiv.symm C) (pathProjection p).val).range = ⊥
  rw [action_pathProjection_of_ne p (Ne.symm h), LinearMap.range_zero]

/-- In the specified block only actual paths with the prescribed endpoint contribute. -/
lemma sum_branchProjection {n : ℕ} (C : IrreducibleClass n) :
    ∃ F : Fintype (BranchingPathsToClass C),
      letI := F
      ∑ T : BranchingPathsToClass C,
        (classRepresentative C).action (pathProjection (toBlockPath T.val)).val = 1 := by
  classical
  let : Finite (BranchingPathsToClass C) := Finite.of_injective _ (blockPath_injective C)
  let : Fintype (BranchingPathsToClass C) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  let ρ := (classRepresentative C).action
  let P (p : BlockPath n) := ρ (pathProjection p).val
  let f : BranchingPathsToClass C → BlockPath n := fun T => toBlockPath T.val
  have hs : ∑ p : BlockPath n, P p = 1 := by
    change ∑ p : BlockPath n, (ρ.comp (gzAlgebra n).val) (pathProjection p) = 1
    rw [← map_sum, sum_pathProjection, map_one]
  change ∑ T : BranchingPathsToClass C, P (f T) = 1
  rw [← hs]
  rw [← Finset.sum_filter_of_ne (p := fun p => IsBlockPath p ∧ p (Fin.last n) =
    (blocks n).classEquiv.symm C) (fun p _ hp => ?_)]
  · refine Finset.sum_bij (fun T _ => f T) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T _
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, toBlockPath_valid T.val,
        congrArg ((blocks n).classEquiv.symm) T.property⟩
    · intro T _ U _ he
      exact blockPath_injective C he
    · intro p hp
      obtain ⟨_, hp₁, hp₂⟩ := Finset.mem_filter.mp hp
      have hend : (fromBlockPath p hp₁).vertex (Fin.last n) = C := by
        change (blocks n).classEquiv (p (Fin.last n)) = C
        rw [hp₂, Equiv.apply_symm_apply]
      refine ⟨⟨fromBlockPath p hp₁, hend⟩, Finset.mem_univ _, ?_⟩
      funext i
      exact (blocks i.val).classEquiv.symm_apply_apply (p i)
  · have hvalid : IsBlockPath p := by
      by_contra h
      exact hp (by simp [P, action_pathProjection_invalid p h])
    refine ⟨hvalid, ?_⟩
    by_contra h
    exact hp (action_path_wrong_endpoint C p h)

end P26Cor210
namespace P26Cor210

open Classical in
lemma branchProjection_on_line {n : ℕ} (C : IrreducibleClass n)
    (T U : BranchingPathsToClass C) {v : Vec (classRepresentative C).dimension}
    (hv : v ∈ canonicalLine C U.val) :
    (classRepresentative C).action (pathProjection (toBlockPath T.val)).val v =
      if T = U then v else 0 := by
  classical
  let ρ := (classRepresentative C).action
  rw [canonicalLine_eq_range] at hv
  split_ifs with h
  · subst T
    exact apply_of_mem_range_idempotent (path_action_idempotent ρ _) hv
  · obtain ⟨w, rfl⟩ := hv
    have hne : toBlockPath T.val ≠ toBlockPath U.val := fun h' => h (blockPath_injective C h')
    have hmul := congrArg (fun a : gzAlgebra n => ρ a.val) (pathProjection_mul_ne hne)
    change ρ (_ * _) = ρ 0 at hmul
    rw [map_mul, map_zero] at hmul
    exact LinearMap.congr_fun hmul w

lemma exists_pathBasis {n : ℕ} (C : IrreducibleClass n) :
    ∃ B : Module.Basis (BranchingPathsToClass C) ℂ (Vec (classRepresentative C).dimension),
      ∀ T, B T ∈ canonicalLine C T.val := by
  classical
  obtain ⟨F, hsum⟩ := sum_branchProjection C
  let : Fintype (BranchingPathsToClass C) := F
  let ρ := (classRepresentative C).action
  let P (T : BranchingPathsToClass C) := ρ (pathProjection (toBlockPath T.val)).val
  have hsum' : (∑ T, P T) = 1 := hsum
  have hne (T : BranchingPathsToClass C) : canonicalLine C T.val ≠ ⊥ := by
    intro h
    have hz := (Submodule.finrank_eq_zero (R := ℂ)).mpr h
    exact Nat.zero_ne_one (hz.symm.trans (branch_finrank C T))
  choose b hb hbn using fun T => Submodule.exists_mem_ne_zero_of_ne_bot (hne T)
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc T
    have h := congrArg (P T) hc
    simp only [map_sum, map_smul, map_zero, P, ρ, branchProjection_on_line C T _ (hb _)] at h
    rw [Finset.sum_eq_single T] at h
    · simpa [hbn T] using h
    · intro U _ hU
      simp [Ne.symm hU]
    · simp
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    intro v _
    have hv : ∑ T, P T v = v := by
      rw [← LinearMap.sum_apply, hsum', Module.End.one_apply]
    rw [← hv]
    apply Submodule.sum_mem
    intro T _
    have hP : P T v ∈ canonicalLine C T.val := by
      rw [canonicalLine_eq_range]
      exact ⟨v, rfl⟩
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (branch_finrank C T) (hb T) (hbn T)] at hP
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self T)) hP
  exact ⟨Module.Basis.mk hli hsp, fun T => by simpa only [Module.Basis.mk_apply] using hb T⟩

lemma hermitianPair_self_real {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (v : Vec d) :
    ((hermitianPair H v v).re : ℂ) = hermitianPair H v v := by
  apply Complex.conj_eq_iff_re.mp
  unfold hermitianPair
  simp only [Finset.mul_sum, map_sum, map_mul, ← Complex.star_def, star_star, hH.apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma hermitianPair_real_smul {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (v : Vec d) (r : ℝ) :
    hermitianPair H ((r : ℂ) • v) ((r : ℂ) • v) = (r : ℂ) * r * hermitianPair H v v := by
  unfold hermitianPair
  simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma normalize_basis {n : ℕ} (C : IrreducibleClass n)
    (H : InvariantHermitian (classRepresentative C).action) :
    ∃ B : Module.Basis (BranchingPathsToClass C) ℂ (Vec (classRepresentative C).dimension),
      ∀ T : BranchingPathsToClass C, B T ∈ canonicalLine C T.val ∧
        hermitianPair H.gram (B T) (B T) = 1 ∧
        ∀ v ∈ canonicalLine C T.val, ∃ c : ℂ, v = c • B T := by
  classical
  obtain ⟨B, hB⟩ := exists_pathBasis C
  let r (T : BranchingPathsToClass C) : ℝ := (hermitianPair H.gram (B T) (B T)).re.sqrt
  have hr (T : BranchingPathsToClass C) : 0 < r T := Real.sqrt_pos.2 (H.positive _ (B.ne_zero T))
  let u (T : BranchingPathsToClass C) : ℂˣ :=
    Units.mk0 ((r T)⁻¹ : ℝ) (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hr T).ne'))
  let B' := B.unitsSMul u
  refine ⟨B', fun T => ⟨?_, ?_, ?_⟩⟩
  · rw [Module.Basis.unitsSMul_apply]
    exact Submodule.smul_mem _ _ (hB T)
  · rw [Module.Basis.unitsSMul_apply]
    change hermitianPair H.gram ((((r T)⁻¹ : ℝ) : ℂ) • B T) ((((r T)⁻¹ : ℝ) : ℂ) • B T) = 1
    rw [hermitianPair_real_smul, ← hermitianPair_self_real H.hermitian (B T),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have hs : r T * r T = (hermitianPair H.gram (B T) (B T)).re :=
      Real.mul_self_sqrt (H.positive _ (B.ne_zero T)).le
    rw [← hs]
    field_simp [(hr T).ne']
  · have hmem : B' T ∈ canonicalLine C T.val := by
      rw [Module.Basis.unitsSMul_apply]
      exact Submodule.smul_mem _ _ (hB T)
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (branch_finrank C T) hmem (B'.ne_zero T)]
    exact fun v hv => (Submodule.mem_span_singleton.mp hv).imp (fun _ h => h.symm)

end P26Cor210

/-- Corollary 2.10. The Gelfand–Tsetlin algebra is maximal commutative, and
its canonical path lines yield a unit basis for the specified Hermitian pairing. -/
theorem solution (n : ℕ) :
    IsMaximalCommutative (gzAlgebra n) ∧
    (∀ C : IrreducibleClass n,
      ∀ H : InvariantHermitian (classRepresentative C).action,
      ∃ B : Module.Basis (BranchingPathsToClass C) ℂ (Fin (classRepresentative C).dimension → ℂ),
        ∀ T : BranchingPathsToClass C, B T ∈ canonicalLine C T.val ∧
          hermitianPair H.gram (B T) (B T) = 1 ∧
          ∀ v ∈ canonicalLine C T.val, ∃ c : ℂ, v = c • B T) :=
  ⟨P26Cor210.gz_maximal n, P26Cor210.normalize_basis⟩

-- Prove2me | solution 1 for OracleDistill.theorem_4a
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:53:28.789143+00:00
-- url     : https://prove2.me/submissions/59691c27-7e91-4092-a166-0bd3a7b5a57a

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_91.hex_3e.Def_OracleDistill_QueryProblems
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Theorems.hex_a9.hex_5b.Thm_OracleDistill_lemma_1
import Theorems.hex_d8.hex_d7.Thm_OracleDistill_lemma_3
import Theorems.hex_d9.hex_b8.Thm_OracleDistill_theorem_1b
import Theorems.hex_cf.hex_a8.Thm_OracleDistill_theorem_6
import Theorems.hex_96.hex_7d.Thm_OracleDistill_lemma_20
import Theorems.hex_1b.hex_26.Thm_OracleDistill_lemma_43
import Theorems.hex_1c.hex_1c.Thm_OracleDistill_lemma_47
import Theorems.hex_21.hex_9a.Thm_OracleDistill_lemma_48
import Theorems.hex_a2.hex_a5.Thm_OracleDistill_corollary_8_2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace W94

variable {a b c d ι κ : Type}

theorem krausMap_apply [Fintype a] [Fintype ι] (K : ι → Matrix b a ℂ) (X : Matrix a a ℂ) :
    krausMap K X = ∑ i, K i * X * (K i)ᴴ := rfl

theorem conjChan_apply [Fintype a] (V : Matrix b a ℂ) (X : Matrix a a ℂ) :
    conjChan V X = V * X * Vᴴ := rfl

theorem conjChan_eq_krausMap [Fintype a] (V : Matrix b a ℂ) :
    conjChan V = krausMap (fun _ : Unit => V) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]

theorem krausMap_comp [Fintype a] [Fintype b] [Fintype ι] [Fintype κ]
    (A : ι → Matrix c b ℂ) (B : κ → Matrix b a ℂ) :
    krausMap A ∘ₗ krausMap B = krausMap (fun p : ι × κ => A p.1 * B p.2) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem krausMap_comp_conjChan [Fintype a] [Fintype b] [Fintype ι]
    (A : ι → Matrix c b ℂ) (V : Matrix b a ℂ) :
    krausMap A ∘ₗ conjChan V = krausMap (fun i => A i * V) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem conjChan_comp_krausMap [Fintype a] [Fintype b] [Fintype ι]
    (V : Matrix c b ℂ) (A : ι → Matrix b a ℂ) :
    conjChan V ∘ₗ krausMap A = krausMap (fun i => V * A i) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]

theorem krausMap_equiv [Fintype a] [Fintype ι] [Fintype κ] (e : ι ≃ κ) (K : κ → Matrix b a ℂ) :
    krausMap (fun i => K (e i)) = krausMap K := by
  apply LinearMap.ext; intro X
  simp only [krausMap_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- permutation matrix of an equivalence -/
noncomputable def permMat (e : a ≃ b) : Matrix b a ℂ := Matrix.of fun y x => if y = e x then 1 else 0

theorem sum_ite_equiv [Fintype a] (e : a ≃ b) (y : b) (f : a → ℂ) :
    (∑ x, if y = e x then f x else 0) = f (e.symm y) := by
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; rw [if_neg]; rintro rfl; simp at hx
  · simp

theorem permMat_mul_apply [Fintype a] (e : a ≃ b) (X : Matrix a c ℂ) (y : b) (z : c) :
    (permMat e * X) y z = X (e.symm y) z := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  exact sum_ite_equiv e y (fun x => X x z)

theorem mul_permMat_conjTranspose_apply [Fintype a] (e : a ≃ b) (X : Matrix c a ℂ) (z : c) (y : b) :
    (X * (permMat e)ᴴ) z y = X z (e.symm y) := by
  simp only [Matrix.mul_apply, permMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : ∀ x, X z x * star (if y = e x then (1 : ℂ) else 0) = if y = e x then X z x else 0 := by
    intro x; split_ifs <;> simp
  simp only [this]
  exact sum_ite_equiv e y (fun x => X z x)

theorem mul_permMat_apply [Fintype a] [Fintype b] (e : a ≃ b) (X : Matrix c b ℂ) (z : c) (x : a) :
    (X * permMat e) z x = X z (e x) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp

theorem reindexChan_eq [Fintype a] [Fintype b] (e : a ≃ b) : reindexChan e = conjChan (permMat e) := by
  apply LinearMap.ext; intro X
  ext y y'
  rw [conjChan_apply, mul_permMat_conjTranspose_apply, permMat_mul_apply]
  rfl

theorem krausMap_single_apply [Fintype a] [DecidableEq a] [Fintype ι] (K : ι → Matrix b a ℂ) (x y : a) (i j : b) :
    krausMap K (Matrix.single x y 1) i j = ∑ p, K p i x * star (K p j y) := by
  simp only [krausMap_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · intro u _ hu
    rw [Finset.sum_eq_zero]; · simp
    intro v _; simp [Ne.symm hu]
  · simp

theorem superop_ext [Fintype a] [DecidableEq a] {Φ Ψ : Superop a b}
    (h : ∀ u v : a, Φ (Matrix.single u v 1) = Ψ (Matrix.single u v 1)) : Φ = Ψ := by
  apply LinearMap.ext; intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, map_add, hp, hq]
  | h_std_basis i j x =>
    have : Matrix.single i j x = x • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]

theorem tensorMap_single_apply [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) (u v : a × c) (i j : b × d) :
    tensorMap Φ Ψ (Matrix.single u v 1) i j =
      Φ (Matrix.single u.1 v.1 1) i.1 j.1 * Ψ (Matrix.single u.2 v.2 1) i.2 j.2 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u.1, Finset.sum_eq_single v.1, Finset.sum_eq_single u.2,
    Finset.sum_eq_single v.2]
  · simp
  all_goals first
    | (intro x _ hx; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        apply Finset.sum_eq_zero; intro w _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | simp

theorem piMap_single_apply {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Φ : ι → Superop α β) (u v : ι → α) (y₁ y₂ : ι → β) :
    piMap Φ (Matrix.single u v 1) y₁ y₂ = ∏ i, Φ i (Matrix.single (u i) (v i) 1) (y₁ i) (y₂ i) := by
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [Matrix.single_apply, Ne.symm hx]
  · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Ne.symm hx]
  · simp

theorem tensorMap_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    [Fintype κ] (A : ι → Matrix b a ℂ) (B : κ → Matrix d c ℂ) :
    tensorMap (krausMap A) (krausMap B) = krausMap (fun p : ι × κ => A p.1 ⊗ₖ B p.2) := by
  apply superop_ext; intro u v
  ext i j
  rw [tensorMap_single_apply, krausMap_single_apply, krausMap_single_apply, krausMap_single_apply,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [kroneckerMap_apply, star_mul']
  ring

theorem piMap_krausMap {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype κ] (K : ι → κ → Matrix β α ℂ) :
    piMap (fun i => krausMap (K i)) =
      krausMap (fun s : ι → κ => Matrix.of fun (y : ι → β) (x : ι → α) => ∏ i, K i (s i) (y i) (x i)) := by
  apply superop_ext; intro u v
  ext y₁ y₂
  rw [piMap_single_apply, krausMap_single_apply]
  simp only [krausMap_single_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem idS_eq_krausMap [Fintype a] [DecidableEq a] :
    idS a = krausMap (fun _ : Unit => (1 : Matrix a a ℂ)) := by
  apply LinearMap.ext; intro X; simp [krausMap_apply]

theorem tensorMap_id_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (B : ι → Matrix d c ℂ) :
    tensorMap (idS a) (krausMap B) = krausMap (fun i => (1 : Matrix a a ℂ) ⊗ₖ B i) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.punitProd ι).symm (fun p : Unit × ι => (1 : Matrix a a ℂ) ⊗ₖ B p.2)).symm

theorem tensorMap_krausMap_id [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (A : ι → Matrix b a ℂ) :
    tensorMap (krausMap A) (idS c) = krausMap (fun i => A i ⊗ₖ (1 : Matrix c c ℂ)) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.prodPUnit ι).symm (fun p : ι × Unit => A p.1 ⊗ₖ (1 : Matrix c c ℂ))).symm

theorem krausMap_unique [Fintype a] [Fintype ι] [Unique ι] (K : ι → Matrix b a ℂ) :
    krausMap K = conjChan (K default) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]

/-! completeness -/

def KComplete [Fintype b] [Fintype ι] [DecidableEq a] (K : ι → Matrix b a ℂ) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

theorem kc_comp [Fintype b] [Fintype c] [Fintype ι] [Fintype κ] [DecidableEq a] [DecidableEq b]
    (A : ι → Matrix c b ℂ) (B : κ → Matrix b a ℂ) (hA : KComplete A) (hB : KComplete B) :
    KComplete (fun p : ι × κ => A p.1 * B p.2) := by
  unfold KComplete at *
  have key : ∀ y, ∑ x, (B y)ᴴ * (A x)ᴴ * (A x * B y) = (B y)ᴴ * B y := by
    intro y
    calc ∑ x, (B y)ᴴ * (A x)ᴴ * (A x * B y) = (B y)ᴴ * (∑ x, (A x)ᴴ * A x) * B y := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Matrix.mul_assoc]
      _ = (B y)ᴴ * B y := by rw [hA, Matrix.mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_mul]
  simp only [key]
  exact hB

theorem kc_comp_isom [Fintype b] [Fintype c] [Fintype ι] [DecidableEq a] [DecidableEq b]
    (A : ι → Matrix c b ℂ) (V : Matrix b a ℂ) (hA : KComplete A) (hV : Vᴴ * V = 1) :
    KComplete (fun i => A i * V) := by
  unfold KComplete at *
  calc ∑ i, (A i * V)ᴴ * (A i * V) = Vᴴ * (∑ i, (A i)ᴴ * A i) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hV]

theorem kc_isom_comp [Fintype b] [Fintype c] [Fintype ι] [DecidableEq a] [DecidableEq b]
    (V : Matrix c b ℂ) (A : ι → Matrix b a ℂ) (hA : KComplete A) (hV : Vᴴ * V = 1) :
    KComplete (fun i => V * A i) := by
  unfold KComplete at *
  calc ∑ i, (V * A i)ᴴ * (V * A i) = ∑ i, (A i)ᴴ * A i := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    _ = 1 := hA

theorem kc_kron [Fintype b] [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq a] [DecidableEq c]
    (A : ι → Matrix b a ℂ) (B : κ → Matrix d c ℂ) (hA : KComplete A) (hB : KComplete B) :
    KComplete (fun p : ι × κ => A p.1 ⊗ₖ B p.2) := by
  unfold KComplete at *
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply]
  rw [← Finset.sum_mul_sum]
  have h1 := congrFun (congrFun hA x) x'
  have h2 := congrFun (congrFun hB y) y'
  rw [Matrix.sum_apply] at h1 h2
  rw [h1, h2]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

theorem kc_pi {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β]
    [Fintype κ] (K : ι → κ → Matrix β α ℂ) (hK : ∀ i, KComplete (K i)) :
    KComplete (fun s : ι → κ => Matrix.of fun (y : ι → β) (x : ι → α) => ∏ i, K i (s i) (y i) (x i)) := by
  unfold KComplete at *
  ext x x'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib]
  have h1 : ∀ i, ∑ q, ∑ b, star (K i q b (x i)) * K i q b (x' i) = (1 : Matrix α α ℂ) (x i) (x' i) := by
    intro i
    have := congrFun (congrFun (hK i) (x i)) (x' i)
    rw [Matrix.sum_apply] at this
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  calc ∑ s : ι → κ, ∑ y : ι → β, ∏ i, star (K i (s i) (y i) (x i)) * K i (s i) (y i) (x' i)
        = ∑ t : ι → κ × β, ∏ i, star (K i (t i).1 (t i).2 (x i)) * K i (t i).1 (t i).2 (x' i) := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => κ) (fun _ => β)).symm
            _ _ (fun _ => rfl)
    _ = ∏ i, ∑ p : κ × β, star (K i p.1 p.2 (x i)) * K i p.1 p.2 (x' i) :=
          (Fintype.prod_sum (fun i (p : κ × β) => star (K i p.1 p.2 (x i)) * K i p.1 p.2 (x' i))).symm
    _ = ∏ i, (1 : Matrix α α ℂ) (x i) (x' i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.sum_prod_type]; exact h1 i
    _ = (1 : Matrix (ι → α) (ι → α) ℂ) x x' := by
          simp only [Matrix.one_apply]
          rw [Finset.prod_boole]
          simp [funext_iff]

theorem kc_unit_one [DecidableEq a] [Fintype a] : KComplete (fun _ : Unit => (1 : Matrix a a ℂ)) := by
  simp [KComplete]

theorem permMat_isom [Fintype a] [Fintype b] [DecidableEq a] (e : a ≃ b) : (permMat e)ᴴ * permMat e = 1 := by
  ext x x'
  rw [mul_permMat_apply]
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.one_apply, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : x = x'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem isChannel_of [Fintype a] [Fintype b] [DecidableEq a] [Fintype ι] (K : ι → Matrix b a ℂ)
    (hK : KComplete K) : IsChannel (krausMap K) := by
  refine ⟨Fintype.card ι, fun i => K ((Fintype.equivFin ι).symm i), ?_, ?_⟩
  · unfold KComplete at hK
    rw [← hK]
    exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)
  · exact (krausMap_equiv (Fintype.equivFin ι).symm K).symm

theorem kc_one_kron [Fintype b] [Fintype c] [Fintype ι] [DecidableEq a] [DecidableEq c]
    (K : ι → Matrix b a ℂ) (hK : KComplete K) :
    KComplete (fun i => (1 : Matrix c c ℂ) ⊗ₖ K i) := by
  unfold KComplete at *
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul]
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply]
  rw [← Finset.mul_sum]
  have h2 := congrFun (congrFun hK y) y'
  rw [Matrix.sum_apply] at h2
  rw [h2]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]


theorem conjChan_comp_conjChan {a b c : Type} [Fintype a] [Fintype b] (V : Matrix c b ℂ)
    (W : Matrix b a ℂ) : conjChan V ∘ₗ conjChan W = conjChan (V * W) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, conjChan_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]


end W94

namespace W94

instance uniqueUnitProd : Unique (Unit × Unit) := { default := ((), ()), uniq := fun _ => rfl }

section gen
variable {a b c d : Type}

lemma expand_apply3 [Fintype a] [DecidableEq a] (Φ : Superop a b) (σ : Matrix a a ℂ) (i j : b) :
    Φ σ i j = ∑ a₁, ∑ a₂, σ a₁ a₂ * Φ (single a₁ a₂ 1) i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₂ _
  have : single a₁ a₂ (σ a₁ a₂) = σ a₁ a₂ • single a₁ a₂ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul]

lemma tensorMap_kron [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) (A : Matrix a a ℂ) (B : Matrix c c ℂ) :
    tensorMap Φ Ψ (A ⊗ₖ B) = Φ A ⊗ₖ Ψ B := by
  ext i j
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, kroneckerMap_apply]
  rw [expand_apply3 Φ A, expand_apply3 Ψ B]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro a₂ _
  apply Finset.sum_congr rfl; intro c₁ _
  apply Finset.sum_congr rfl; intro c₂ _
  ring

lemma single_kron [DecidableEq a] [DecidableEq c] (u v : a × c) :
    (Matrix.single u v (1 : ℂ)) = Matrix.single u.1 v.1 (1 : ℂ) ⊗ₖ Matrix.single u.2 v.2 (1 : ℂ) := by
  ext i j
  rw [kroneckerMap_apply]
  simp only [Matrix.single_apply, Prod.ext_iff]
  by_cases h1 : u.1 = i.1 <;> by_cases h2 : v.1 = j.1 <;> by_cases h3 : u.2 = i.2 <;>
    by_cases h4 : v.2 = j.2 <;> simp [h1, h2, h3, h4]

lemma tensorMap_comp {e f : Type} [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    [Fintype b] [Fintype d] [DecidableEq b] [DecidableEq d]
    (Φ₁ : Superop b e) (Ψ₁ : Superop d f) (Φ₂ : Superop a b) (Ψ₂ : Superop c d) :
    tensorMap Φ₁ Ψ₁ ∘ₗ tensorMap Φ₂ Ψ₂ = tensorMap (Φ₁ ∘ₗ Φ₂) (Ψ₁ ∘ₗ Ψ₂) := by
  apply superop_ext; intro u v
  rw [LinearMap.comp_apply, single_kron, tensorMap_kron, tensorMap_kron, tensorMap_kron]
  rfl

lemma conjChan_kron [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (A : Matrix b a ℂ) (B : Matrix d c ℂ) :
    conjChan (A ⊗ₖ B) = tensorMap (conjChan A) (conjChan B) := by
  rw [conjChan_eq_krausMap A, conjChan_eq_krausMap B, tensorMap_krausMap, krausMap_unique]

lemma tensor_conj_id {R : Type} [Fintype a] [DecidableEq a] [Fintype R] [DecidableEq R]
    (W : Matrix b a ℂ) :
    tensorMap (conjChan W) (idS R) = conjChan (W ⊗ₖ (1 : Matrix R R ℂ)) := by
  rw [conjChan_eq_krausMap, tensorMap_krausMap_id, krausMap_unique]

lemma tensorMap_id_id [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] :
    tensorMap (idS a) (idS c) = idS (a × c) := by
  rw [idS_eq_krausMap, idS_eq_krausMap, tensorMap_krausMap, krausMap_unique, idS_eq_krausMap,
    krausMap_unique]
  simp

/-! channels -/

lemma isChannel_conj [Fintype a] [Fintype b] [DecidableEq a] (V : Matrix b a ℂ)
    (hV : Vᴴ * V = 1) : IsChannel (conjChan V) := by
  rw [conjChan_eq_krausMap]
  exact isChannel_of _ (by simp [KComplete, hV])

lemma isChannel_comp' [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {Φ : Superop b c} {Ψ : Superop a b} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) :
    IsChannel (Φ ∘ₗ Ψ) := by
  obtain ⟨k, K, hK, rfl⟩ := hΦ
  obtain ⟨k', K', hK', rfl⟩ := hΨ
  rw [krausMap_comp]
  exact isChannel_of _ (kc_comp K K' hK hK')

lemma isChannel_tensor [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq a] [DecidableEq c] {Φ : Superop a b} {Ψ : Superop c d}
    (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) : IsChannel (tensorMap Φ Ψ) := by
  obtain ⟨k, K, hK, rfl⟩ := hΦ
  obtain ⟨k', K', hK', rfl⟩ := hΨ
  rw [tensorMap_krausMap]
  exact isChannel_of _ (kc_kron K K' hK hK')

lemma isChannel_idS [Fintype a] [DecidableEq a] : IsChannel (idS a) := by
  rw [idS_eq_krausMap]; exact isChannel_of _ kc_unit_one

lemma isChannel_ptraceLeft [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] :
    IsChannel (ptraceLeft : Superop (c × a) a) := by
  have h : (ptraceLeft : Superop (c × a) a) = krausMap (fun k : c =>
      (Matrix.of fun (i : a) (p : c × a) => if p = (k, i) then (1 : ℂ) else 0)) := by
    apply LinearMap.ext; intro X; ext i j
    simp only [ptraceLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, krausMap_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_eq_single (k, j)]
    · rw [Finset.sum_eq_single (k, i)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · intro p _ hp; simp [hp]
    · simp
  rw [h]
  apply isChannel_of
  unfold KComplete
  ext p p'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rcases p with ⟨k1, i1⟩
  rcases p' with ⟨k2, i2⟩
  rw [Finset.sum_eq_single k1]
  · rw [Finset.sum_eq_single i1]
    · by_cases h : (k1, i1) = (k2, i2)
      · simp [h]
      · simp only [if_true, star_one, one_mul]
        rw [if_neg h, if_neg (fun h' => h h'.symm)]
    · intro b _ hb; simp [Prod.ext_iff, Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro i _
    simp [Prod.ext_iff, Ne.symm hb]
  · simp

end gen

section tensor
variable {a b R : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype R] [DecidableEq R]
lemma tensor_id_apply (Φ : Superop a b) (X : Matrix (a × R) (a × R) ℂ) (i j : b × R) :
    tensorMap Φ (idS R) X i j = ∑ a₁, ∑ a₂, X (a₁, i.2) (a₂, j.2) * Φ (single a₁ a₂ 1) i.1 j.1 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, idS, LinearMap.id_apply]
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro a₂ _
  rw [Finset.sum_eq_single i.2]
  · rw [Finset.sum_eq_single j.2]
    · simp
    · intro c _ hc; simp [Matrix.single_apply, hc]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero; intro c' _
    simp [Matrix.single_apply, hc]
  · simp

lemma tensor_sub2 (Λ₁ Λ₂ : Superop a b) (X : Matrix (a × R) (a × R) ℂ) :
    tensorMap (Λ₁ - Λ₂) (idS R) X = tensorMap Λ₁ (idS R) X - tensorMap Λ₂ (idS R) X := by
  ext i j
  rw [Matrix.sub_apply, tensor_id_apply, tensor_id_apply, tensor_id_apply]
  simp only [LinearMap.sub_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
end tensor


/-! ## Part A: Stinespring dilation -/

theorem stinespring {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix S S ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (i0 : ι) :
    ∃ U : Matrix (S × ι) (S × ι) ℂ, Uᴴ * U = 1 ∧ ∀ s' i s, U (s', i) (s, i0) = K i s' s := by
  classical
  let v : S × ι → EuclideanSpace ℂ (S × ι) := fun p => WithLp.toLp 2 (fun q : S × ι => K q.2 q.1 p.1)
  have hv : Orthonormal ℂ (({p : S × ι | p.2 = i0} : Set (S × ι)).restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨p, hp⟩ ⟨p', hp'⟩
    show inner ℂ (v p) (v p') = _
    simp only [Set.mem_setOf_eq] at hp hp'
    rw [PiLp.inner_apply]
    have h1 : ∀ q : S × ι, inner ℂ ((v p) q) ((v p') q) = star (K q.2 q.1 p.1) * K q.2 q.1 p'.1 := by
      intro q; simp [v, RCLike.inner_apply, mul_comm]
    simp only [h1]
    have h2 : (∑ q : S × ι, star (K q.2 q.1 p.1) * K q.2 q.1 p'.1) =
        (∑ i, (K i)ᴴ * K i) p.1 p'.1 := by
      rw [Matrix.sum_apply, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro i _
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h2, hK, Matrix.one_apply]
    have : (⟨p, hp⟩ : {p : S × ι | p.2 = i0}) = ⟨p', hp'⟩ ↔ p.1 = p'.1 := by
      constructor
      · intro h; rw [Subtype.mk.injEq] at h; rw [h]
      · intro h; apply Subtype.ext; exact Prod.ext h (hp.trans hp'.symm)
    by_cases hpp : p.1 = p'.1
    · rw [if_pos hpp, if_pos (this.mpr hpp)]
    · rw [if_neg hpp, if_neg (fun h => hpp (this.mp h))]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun α β => b β α, ?_, ?_⟩
  · have hb' := b.orthonormal
    rw [orthonormal_iff_ite] at hb'
    ext β γ
    rw [Matrix.mul_apply, Matrix.one_apply, ← hb' β γ, PiLp.inner_apply]
    apply Finset.sum_congr rfl; intro α _
    simp [Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
  · intro s' i s
    simp only [Matrix.of_apply]
    rw [hb (s, i0) rfl]


/-! ## Part B: generic superoperator lemmas -/

section genB
variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
  [DecidableEq c]

lemma isChannel_reindex (e : a ≃ b) : IsChannel (reindexChan e) := by
  rw [reindexChan_eq]; exact isChannel_conj _ (permMat_isom e)

lemma channel_trace {Φ : Superop a b} (h : IsChannel Φ) (X : Matrix a a ℂ) :
    (Φ X).trace = X.trace := by
  obtain ⟨k, K, hK, rfl⟩ := h
  rw [krausMap_apply, Matrix.trace_sum]
  have : ∀ i, (K i * X * (K i)ᴴ).trace = ((K i)ᴴ * K i * X).trace := by
    intro i; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

lemma ptrace_append (σ : Matrix c c ℂ) (X : Matrix a a ℂ) :
    ptraceRight (appendRight σ X) = σ.trace • X := by
  ext i j
  simp only [ptraceRight, appendRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

lemma tensor_id_append (Φ : Superop a b) (σ : Matrix c c ℂ) (X : Matrix a a ℂ) :
    tensorMap Φ (idS c) (appendRight σ X) = appendRight σ (Φ X) := by
  ext i j
  rw [tensor_id_apply]
  simp only [appendRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [expand_apply3 Φ X, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a₂ _
  ring

lemma ptrace_tensor_id (Φ : Superop a b) (Y : Matrix (a × c) (a × c) ℂ) :
    ptraceRight (tensorMap Φ (idS c) Y) = Φ (ptraceRight Y) := by
  ext i j
  simp only [ptraceRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [expand_apply3 Φ _ i j]
  simp only [tensor_id_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [Finset.sum_comm]

lemma trace_kron_one_mul (M : Matrix a a ℂ) (Z : Matrix (a × c) (a × c) ℂ) :
    ((M ⊗ₖ (1 : Matrix c c ℂ)) * Z).trace = (M * ptraceRight Z).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ptraceRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp

lemma reindex_single (e : a ≃ b) (u v : a) :
    reindexChan e (Matrix.single u v (1 : ℂ)) = Matrix.single (e u) (e v) 1 := by
  ext x y
  simp only [reindexChan, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.single_apply, Equiv.eq_symm_apply]

lemma reindex_comp_symm (e : a ≃ b) : reindexChan e.symm ∘ₗ reindexChan e = idS a := by
  apply LinearMap.ext; intro X; ext x y
  simp [reindexChan]

lemma reindex_symm_comp (e : a ≃ b) : reindexChan e ∘ₗ reindexChan e.symm = idS b := by
  apply LinearMap.ext; intro X; ext x y
  simp [reindexChan]

end genB

section assoc
variable {O E G : Type} [Fintype O] [DecidableEq O] [Fintype E] [DecidableEq E] [Fintype G]
  [DecidableEq G]

lemma tensor_assoc (Λ : Superop O O) :
    tensorMap Λ (idS (E × G)) = reindexChan (Equiv.prodAssoc O E G) ∘ₗ
      tensorMap (tensorMap Λ (idS E)) (idS G) ∘ₗ reindexChan (Equiv.prodAssoc O E G).symm := by
  apply superop_ext; intro u v
  simp only [LinearMap.comp_apply, reindex_single]
  ext i j
  rw [tensorMap_single_apply]
  simp only [reindexChan, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [tensorMap_single_apply, tensorMap_single_apply]
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  rcases i with ⟨i1, i2, i3⟩
  rcases j with ⟨j1, j2, j3⟩
  simp only [Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, idS, LinearMap.id_apply,
    Matrix.single_apply, Prod.mk.injEq]
  by_cases h2 : u2 = i2 <;> by_cases h3 : u3 = i3 <;> by_cases h4 : v2 = j2 <;>
    by_cases h5 : v3 = j3 <;> simp [h2, h3, h4, h5]

end assoc

/-! ## Part C: chains and unitary channels -/

/-- `V_t ∘ Q ∘ V_{t-1} ∘ ⋯ ∘ Q ∘ V_0`. -/
def runChain {S : Type} (Vs : ℕ → Superop S S) (Q : Superop S S) : ℕ → Superop S S
  | 0 => Vs 0
  | t + 1 => Vs (t + 1) ∘ₗ Q ∘ₗ runChain Vs Q t

lemma runChain_conj {S S' : Type} (R : Superop S S') (R' : Superop S' S)
    (hRR : R' ∘ₗ R = LinearMap.id) (Vs : ℕ → Superop S S) (Vs' : ℕ → Superop S' S')
    (Q : Superop S S) (Q' : Superop S' S') (hV : ∀ t, Vs' t = R ∘ₗ Vs t ∘ₗ R')
    (hQ : Q' = R ∘ₗ Q ∘ₗ R') : ∀ t, runChain Vs' Q' t = R ∘ₗ runChain Vs Q t ∘ₗ R' := by
  intro t
  induction t with
  | zero => exact hV 0
  | succ t ih =>
    have h : ∀ Y, R' (R Y) = Y := fun Y => by
      have := congrArg (fun F => F Y) hRR
      simpa using this
    show Vs' (t + 1) ∘ₗ Q' ∘ₗ runChain Vs' Q' t = R ∘ₗ (Vs (t + 1) ∘ₗ Q ∘ₗ runChain Vs Q t) ∘ₗ R'
    rw [ih, hV, hQ]
    apply LinearMap.ext; intro X
    simp only [LinearMap.comp_apply, h]

/-- A unitary (isometric) channel. -/
def IsUChan {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (Φ : Superop a b) : Prop :=
  ∃ V : Matrix b a ℂ, Vᴴ * V = 1 ∧ Φ = conjChan V

lemma isUChan_comp {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] {Φ : Superop b c} {Ψ : Superop a b}
    (h1 : IsUChan Φ) (h2 : IsUChan Ψ) : IsUChan (Φ ∘ₗ Ψ) := by
  obtain ⟨V, hV, rfl⟩ := h1
  obtain ⟨W, hW, rfl⟩ := h2
  refine ⟨V * W, ?_, conjChan_comp_conjChan V W⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hW]

lemma isUChan_reindex {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) : IsUChan (reindexChan e) := ⟨permMat e, permMat_isom e, reindexChan_eq e⟩

lemma isUChan_tensor_id {a c : Type} [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c]
    {Φ : Superop a a} (h : IsUChan Φ) : IsUChan (tensorMap Φ (idS c)) := by
  obtain ⟨V, hV, rfl⟩ := h
  refine ⟨V ⊗ₖ (1 : Matrix c c ℂ), ?_, tensor_conj_id V⟩
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.one_kronecker_one]

lemma isChannel_of_isUChan {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    {Φ : Superop a b} (h : IsUChan Φ) : IsChannel Φ := by
  obtain ⟨V, hV, rfl⟩ := h; exact isChannel_conj V hV


/-! ## Part D: from channel chains to query algorithms -/

lemma appendRight_eq_kron {a c : Type} (σ : Matrix c c ℂ) (X : Matrix a a ℂ) :
    appendRight σ X = X ⊗ₖ σ := by
  ext i j; rfl

lemma proj_psd {ι : Type} [Fintype ι] (v : ι → ℂ) : (proj v).PosSemidef := by
  have : proj v = (Matrix.of fun i (_ : Unit) => v i) * (Matrix.of fun i (_ : Unit) => v i)ᴴ := by
    ext i j; simp [proj, Matrix.mul_apply]
  rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _

lemma trace_proj_ket {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) : (proj (ket i0)).trace = 1 := by
  simp [Matrix.trace, proj, ket]

lemma trace_reindex' {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b) (A : Matrix a a ℂ) :
    (reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

lemma reindex_mul' {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b) (A B : Matrix a a ℂ) :
    reindex e e A * reindex e e B = reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))

lemma stine_trace {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (K : ι → Matrix S S ℂ) (i0 : ι) (U : Matrix (S × ι) (S × ι) ℂ)
    (hU : ∀ s' i s, U (s', i) (s, i0) = K i s' s) (X : Matrix S S ℂ) :
    ptraceRight (conjChan U (appendRight (proj (ket i0)) X)) = krausMap K X := by
  have hA : ∀ s o t o', appendRight (proj (ket i0)) X (s, o) (t, o') =
      if o = i0 ∧ o' = i0 then X s t else 0 := by
    intro s o t o'
    simp only [appendRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, proj, ket]
    by_cases h1 : o = i0 <;> by_cases h2 : o' = i0 <;> simp [h1, h2]
  ext s' s''
  simp only [ptraceRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, conjChan_apply,
    krausMap_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hA]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_eq_single i0]
  · rw [hU]
    congr 1
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_eq_single i0]
    · simp [hU]
    · intro o _ ho; simp [ho]
    · simp
  · intro o' _ ho'
    simp [ho']
  · simp

section extract
variable {O Y : Type} [Fintype O] [DecidableEq O] [Fintype Y]

theorem convert_one {E : Type} [Fintype E] [DecidableEq E] (T j : ℕ)
    (ρ0 : Matrix (O × E) (O × E) ℂ) (hρ : IsDensity ρ0)
    (Vs : ℕ → Superop (O × E) (O × E)) (hV : ∀ t, IsChannel (Vs t))
    (M : Y → Matrix (O × E) (O × E) ℂ) (hM : ∀ y, (M y).PosSemidef) (hMs : ∑ y, M y = 1) :
    ∃ (E' : Type) (_ : Fintype E') (_ : DecidableEq E') (ρ0' : Matrix (O × E') (O × E') ℂ)
      (Vs' : ℕ → Superop (O × E') (O × E')) (M' : Y → Matrix (O × E') (O × E') ℂ),
      IsDensity ρ0' ∧ (∀ t, IsChannel (Vs' t)) ∧ (∀ y, (M' y).PosSemidef) ∧ ∑ y, M' y = 1 ∧
      IsUChan (Vs' j) ∧ (∀ t, IsUChan (Vs t) → IsUChan (Vs' t)) ∧
      ∀ (Λ : Superop O O) (y : Y), (M' y * runChain Vs' (tensorMap Λ (idS E')) T ρ0').trace =
        (M y * runChain Vs (tensorMap Λ (idS E)) T ρ0).trace := by
  obtain ⟨k, K, hK, hVj⟩ := hV j
  let K' : Option (Fin k) → Matrix (O × E) (O × E) ℂ := fun o => match o with
    | none => 0
    | some i => K i
  have hK' : ∑ o, (K' o)ᴴ * K' o = 1 := by rw [Fintype.sum_option]; simp [K', hK]
  have hKK : krausMap K' = Vs j := by
    rw [hVj]; apply LinearMap.ext; intro X; simp [krausMap_apply, Fintype.sum_option, K']
  obtain ⟨U, hU1, hU⟩ := stinespring K' hK' none
  let e := Equiv.prodAssoc O E (Option (Fin k))
  let P : Matrix (Option (Fin k)) (Option (Fin k)) ℂ := proj (ket none)
  let W : ℕ → Superop ((O × E) × Option (Fin k)) ((O × E) × Option (Fin k)) := fun t =>
    if t = j then conjChan U else tensorMap (Vs t) (idS (Option (Fin k)))
  have hWj : W j = conjChan U := by simp [W]
  have hWt : ∀ t, t ≠ j → W t = tensorMap (Vs t) (idS (Option (Fin k))) := by
    intro t ht; simp [W, ht]
  refine ⟨E × Option (Fin k), inferInstance, inferInstance, reindexChan e (appendRight P ρ0),
    fun t => reindexChan e ∘ₗ W t ∘ₗ reindexChan e.symm,
    fun y => reindex e e (M y ⊗ₖ (1 : Matrix (Option (Fin k)) (Option (Fin k)) ℂ)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · show (reindex e e (appendRight P ρ0)).PosSemidef
      rw [appendRight_eq_kron]
      exact (hρ.1.kronecker (proj_psd _)).submatrix _
    · show (reindex e e (appendRight P ρ0)).trace = 1
      rw [trace_reindex', appendRight_eq_kron, Matrix.trace_kronecker, hρ.2, trace_proj_ket,
        mul_one]
  · intro t
    refine isChannel_comp' (isChannel_reindex e) (isChannel_comp' ?_ (isChannel_reindex e.symm))
    by_cases ht : t = j
    · rw [ht, hWj]; exact isChannel_conj U hU1
    · rw [hWt t ht]; exact isChannel_tensor (hV t) isChannel_idS
  · intro y
    exact ((hM y).kronecker Matrix.PosSemidef.one).submatrix _
  · ext p q
    simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    rw [← Matrix.sum_apply, hMs]
    rw [← Matrix.kroneckerMap_apply (· * ·) (1 : Matrix (O × E) (O × E) ℂ)
      (1 : Matrix (Option (Fin k)) (Option (Fin k)) ℂ), Matrix.one_kronecker_one]
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  · show IsUChan (reindexChan e ∘ₗ W j ∘ₗ reindexChan e.symm)
    rw [hWj]
    exact isUChan_comp (isUChan_reindex e) (isUChan_comp ⟨U, hU1, rfl⟩ (isUChan_reindex e.symm))
  · intro t ht
    show IsUChan (reindexChan e ∘ₗ W t ∘ₗ reindexChan e.symm)
    refine isUChan_comp (isUChan_reindex e) (isUChan_comp ?_ (isUChan_reindex e.symm))
    by_cases htj : t = j
    · rw [htj, hWj]; exact ⟨U, hU1, rfl⟩
    · rw [hWt t htj]; exact isUChan_tensor_id ht
  · intro Λ y
    set Q := tensorMap Λ (idS E) with hQdef
    set Qh := tensorMap Q (idS (Option (Fin k))) with hQh
    have hQ : tensorMap Λ (idS (E × Option (Fin k))) =
        reindexChan e ∘ₗ Qh ∘ₗ reindexChan e.symm := tensor_assoc Λ
    rw [runChain_conj (reindexChan e) (reindexChan e.symm) (reindex_comp_symm e) W _ Qh _
      (fun t => rfl) hQ T]
    have hcancel : ∀ X, reindexChan e.symm (reindexChan e X) = X := by
      intro X; ext; simp [reindexChan]
    simp only [LinearMap.comp_apply, hcancel]
    show (reindex e e (M y ⊗ₖ 1) * reindex e e (runChain W Qh T (appendRight P ρ0))).trace = _
    rw [reindex_mul', trace_reindex', trace_kron_one_mul]
    have trP : P.trace = 1 := trace_proj_ket _
    have below : ∀ t, t < j → runChain W Qh t (appendRight P ρ0) =
        appendRight P (runChain Vs Q t ρ0) := by
      intro t
      induction t with
      | zero =>
        intro h0
        show W 0 (appendRight P ρ0) = appendRight P (Vs 0 ρ0)
        rw [hWt 0 (by omega), tensor_id_append]
      | succ t ih =>
        intro ht
        show W (t + 1) (Qh (runChain W Qh t (appendRight P ρ0))) =
          appendRight P (Vs (t + 1) (Q (runChain Vs Q t ρ0)))
        rw [ih (by omega), hWt (t + 1) (by omega), hQh, tensor_id_append, tensor_id_append]
    have atj : ptraceRight (runChain W Qh j (appendRight P ρ0)) = runChain Vs Q j ρ0 := by
      cases j with
      | zero =>
        show ptraceRight (W 0 (appendRight P ρ0)) = Vs 0 ρ0
        rw [hWj, stine_trace K' none U hU, hKK]
      | succ j' =>
        show ptraceRight (W (j' + 1) (Qh (runChain W Qh j' (appendRight P ρ0)))) =
          Vs (j' + 1) (Q (runChain Vs Q j' ρ0))
        rw [below j' (by omega), hQh, tensor_id_append, hWj, stine_trace K' none U hU, hKK]
    have above : ∀ t, j ≤ t → ptraceRight (runChain W Qh t (appendRight P ρ0)) =
        runChain Vs Q t ρ0 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact atj
      | succ t ht ih =>
        show ptraceRight (W (t + 1) (Qh (runChain W Qh t (appendRight P ρ0)))) =
          Vs (t + 1) (Q (runChain Vs Q t ρ0))
        rw [hWt (t + 1) (by omega), ptrace_tensor_id, hQh, ptrace_tensor_id, ih]
    by_cases hTj : T < j
    · rw [below T hTj, ptrace_append, trP, one_smul]
    · rw [above T (by omega)]


theorem convert_upto {E : Type} [Fintype E] [DecidableEq E] (T : ℕ)
    (ρ0 : Matrix (O × E) (O × E) ℂ) (hρ : IsDensity ρ0)
    (Vs : ℕ → Superop (O × E) (O × E)) (hV : ∀ t, IsChannel (Vs t))
    (M : Y → Matrix (O × E) (O × E) ℂ) (hM : ∀ y, (M y).PosSemidef) (hMs : ∑ y, M y = 1) :
    ∀ k : ℕ, ∃ (E' : Type) (_ : Fintype E') (_ : DecidableEq E') (ρ0' : Matrix (O × E') (O × E') ℂ)
      (Vs' : ℕ → Superop (O × E') (O × E')) (M' : Y → Matrix (O × E') (O × E') ℂ),
      IsDensity ρ0' ∧ (∀ t, IsChannel (Vs' t)) ∧ (∀ y, (M' y).PosSemidef) ∧ ∑ y, M' y = 1 ∧
      (∀ t, t < k → IsUChan (Vs' t)) ∧
      ∀ (Λ : Superop O O) (y : Y), (M' y * runChain Vs' (tensorMap Λ (idS E')) T ρ0').trace =
        (M y * runChain Vs (tensorMap Λ (idS E)) T ρ0).trace := by
  intro k
  induction k with
  | zero =>
    exact ⟨E, inferInstance, inferInstance, ρ0, Vs, M, hρ, hV, hM, hMs, fun t ht => absurd ht (by omega),
      fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨E1, i1, d1, ρ1, V1, M1, hρ1, hV1, hM1, hMs1, hU1, hP1⟩ := ih
    obtain ⟨E2, i2, d2, ρ2, V2, M2, hρ2, hV2, hM2, hMs2, hUk, hpres, hP2⟩ :=
      convert_one T k ρ1 hρ1 V1 hV1 M1 hM1 hMs1
    refine ⟨E2, i2, d2, ρ2, V2, M2, hρ2, hV2, hM2, hMs2, ?_, ?_⟩
    · intro t ht
      by_cases htk : t = k
      · rw [htk]; exact hUk
      · exact hpres t (hU1 t (by omega))
    · intro Λ y; rw [hP2, hP1]

theorem extract {E : Type} [Fintype E] [DecidableEq E] (T : ℕ)
    (ρ0 : Matrix (O × E) (O × E) ℂ) (hρ : IsDensity ρ0)
    (Vs : ℕ → Superop (O × E) (O × E)) (hV : ∀ t, IsChannel (Vs t))
    (M : Y → Matrix (O × E) (O × E) ℂ) (hM : ∀ y, (M y).PosSemidef) (hMs : ∑ y, M y = 1) :
    ∃ B : QueryAlg O Y T, ∀ (Λ : Superop O O) (y : Y),
      B.outProb Λ y = (M y * runChain Vs (tensorMap Λ (idS E)) T ρ0).trace.re := by
  obtain ⟨E', i', d', ρ', V', M', hρ', hV', hM', hMs', hU', hP'⟩ :=
    convert_upto T ρ0 hρ Vs hV M hM hMs (T + 1)
  have hch : ∀ t : Fin (T + 1), ∃ V : Matrix (O × E') (O × E') ℂ, Vᴴ * V = 1 ∧ V' t = conjChan V :=
    fun t => hU' t t.2
  choose Uc hUc1 hUc2 using hch
  have hmem : ∀ t, Uc t ∈ Matrix.unitaryGroup (O × E') ℂ := by
    intro t
    rw [Matrix.mem_unitaryGroup_iff']
    exact hUc1 t
  let B : QueryAlg O Y T :=
    { W := E', init := ρ', init_density := hρ', U := fun t => ⟨Uc t, hmem t⟩,
      meas := M', meas_psd := hM', meas_sum := hMs' }
  refine ⟨B, ?_⟩
  intro Λ y
  have hstate : ∀ t, t ≤ T → B.stateAt Λ t = runChain V' (tensorMap Λ (idS E')) t ρ' := by
    intro t
    induction t with
    | zero =>
      intro _
      show conjChan (uAt B.U 0) B.init = V' 0 ρ'
      have : uAt B.U 0 = Uc ⟨0, by omega⟩ := by simp [uAt, B]
      rw [this, ← hUc2]
    | succ t ih =>
      intro ht
      show conjChan (uAt B.U (t + 1)) (tensorMap Λ (idS B.W) (B.stateAt Λ t)) =
        V' (t + 1) (tensorMap Λ (idS E') (runChain V' (tensorMap Λ (idS E')) t ρ'))
      rw [ih (by omega)]
      have : uAt B.U (t + 1) = Uc ⟨t + 1, by omega⟩ := by
        simp only [uAt, B]; rw [dif_pos (by omega)]
      rw [this]
      have h2 := hUc2 ⟨t + 1, by omega⟩
      simp only at h2
      rw [h2]
  show (M' y * B.stateAt Λ T).trace.re = _
  rw [hstate T le_rfl, hP']

end extract


/-! ## Part E: realizability calculus -/

section realE
variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
  [DecidableEq c]

lemma isChannel_appendRight (c0 : c) : IsChannel (appendRight (a := a) (proj (ket c0))) := by
  let J : Matrix (a × c) a ℂ := Matrix.of fun p x => if p.1 = x ∧ p.2 = c0 then 1 else 0
  have hJ : Jᴴ * J = 1 := by
    ext x y
    simp only [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single c0]
      · by_cases h : x = y <;> simp [h]
      · intro k _ hk; simp [hk]
      · simp
    · intro b' _ hb; apply Finset.sum_eq_zero; intro k _; simp [hb]
    · simp
  have : appendRight (a := a) (proj (ket c0)) = conjChan J := by
    apply LinearMap.ext; intro X; ext i j
    simp only [appendRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, conjChan_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, J, proj, ket]
    rw [Finset.sum_eq_single j.1]
    · rw [Finset.sum_eq_single i.1]
      · by_cases h1 : i.2 = c0 <;> by_cases h2 : j.2 = c0 <;> simp [h1, h2]
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  rw [this]; exact isChannel_conj J hJ

lemma ptraceRight_eq : (ptraceRight : Superop (a × c) a) =
    ptraceLeft ∘ₗ reindexChan (Equiv.prodComm a c) := by
  apply LinearMap.ext; intro X; ext i j
  simp [ptraceRight, ptraceLeft, reindexChan]

lemma isChannel_ptraceRight : IsChannel (ptraceRight : Superop (a × c) a) := by
  rw [ptraceRight_eq]; exact isChannel_comp' isChannel_ptraceLeft (isChannel_reindex _)

lemma ptraceLeft_prep (σ : Matrix c c ℂ) (X : Matrix a a ℂ) :
    ptraceLeft (reindexChan (Equiv.prodComm a c) (appendRight σ X)) = σ.trace • X := by
  ext i j
  simp only [ptraceLeft, reindexChan, appendRight, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

lemma ptraceLeft_tensor_prep (Λ : Superop c c) (σ : Matrix c c ℂ) (X : Matrix a a ℂ) :
    ptraceLeft (tensorMap Λ (idS a) (reindexChan (Equiv.prodComm a c) (appendRight σ X))) =
      (Λ σ).trace • X := by
  ext i j
  simp only [ptraceLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, tensor_id_apply,
    reindexChan, appendRight, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [expand_apply3 Λ σ k k, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a₂ _
  ring

lemma tensor_reindex_right {O E E' : Type} [Fintype O] [DecidableEq O] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] (g : E ≃ E') (Λ : Superop O O) :
    tensorMap Λ (idS E') = reindexChan (Equiv.prodCongr (Equiv.refl O) g) ∘ₗ
      tensorMap Λ (idS E) ∘ₗ reindexChan (Equiv.prodCongr (Equiv.refl O) g).symm := by
  apply superop_ext; intro u v
  simp only [LinearMap.comp_apply, reindex_single]
  ext i j
  rw [tensorMap_single_apply]
  simp only [reindexChan, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [tensorMap_single_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Prod.map_fst, Prod.map_snd, id_eq, idS, LinearMap.id_apply, Matrix.single_apply,
    Equiv.apply_eq_iff_eq]

lemma tensor_id_left_eq (Ψ : Superop c b) :
    tensorMap (idS a) Ψ = reindexChan (Equiv.prodComm b a) ∘ₗ tensorMap Ψ (idS a) ∘ₗ
      reindexChan (Equiv.prodComm a c) := by
  apply superop_ext; intro u v
  simp only [LinearMap.comp_apply, reindex_single]
  ext i j
  rw [tensorMap_single_apply]
  simp only [reindexChan, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [tensorMap_single_apply]
  simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, idS,
    LinearMap.id_apply]
  ring

lemma runChain_tensor {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    (Vs : ℕ → Superop S S) (Q : Superop S S) (t : ℕ) :
    runChain (fun t => tensorMap (Vs t) (idS G)) (tensorMap Q (idS G)) t =
      tensorMap (runChain Vs Q t) (idS G) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show tensorMap (Vs (t + 1)) (idS G) ∘ₗ tensorMap Q (idS G) ∘ₗ
      runChain (fun t => tensorMap (Vs t) (idS G)) (tensorMap Q (idS G)) t =
        tensorMap (Vs (t + 1) ∘ₗ Q ∘ₗ runChain Vs Q t) (idS G)
    rw [ih, tensorMap_comp, tensorMap_comp]
    rfl

end realE

section realF
variable {O : Type} [Fintype O] [DecidableEq O]

/-- `F Λ = Out ∘ (V_T ∘ (Λ ⊗ id_E) ∘ ⋯ ∘ (Λ ⊗ id_E) ∘ V_0) ∘ In` for every channel `Λ`. -/
def RealW (E : Type) [Fintype E] [DecidableEq E] {S S' : Type} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] (T : ℕ) (F : Superop O O → Superop S S') : Prop :=
  ∃ (In : Superop S (O × E)) (Out : Superop (O × E) S') (Vs : ℕ → Superop (O × E) (O × E)),
    IsChannel In ∧ IsChannel Out ∧ (∀ t, IsChannel (Vs t)) ∧
    ∀ Λ : Superop O O, IsChannel Λ → F Λ = Out ∘ₗ runChain Vs (tensorMap Λ (idS E)) T ∘ₗ In

def Realizes {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] (T : ℕ)
    (F : Superop O O → Superop S S') : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E), Nonempty E ∧ RealW E T F

variable {S S' S'' S0 S1 : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  [Fintype S''] [DecidableEq S''] [Fintype S0] [DecidableEq S0] [Fintype S1] [DecidableEq S1]

lemma realizes_cast {T T' : ℕ} (h : T = T') {F : Superop O O → Superop S S'}
    (hF : Realizes T F) : Realizes T' F := by subst h; exact hF

lemma realizes_congr {T : ℕ} {F G : Superop O O → Superop S S'}
    (h : ∀ Λ, IsChannel Λ → F Λ = G Λ) (hF : Realizes T F) : Realizes T G := by
  obtain ⟨E, i1, i2, hne, In, Out, Vs, hIn, hOut, hV, hFeq⟩ := hF
  exact ⟨E, i1, i2, hne, In, Out, Vs, hIn, hOut, hV, fun Λ hΛ => by rw [← h Λ hΛ, hFeq Λ hΛ]⟩

lemma realizes_pre_post {T : ℕ} {F : Superop O O → Superop S S'} (hF : Realizes T F)
    {Φ : Superop S0 S} {Ψ : Superop S' S1} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) :
    Realizes T (fun Λ => Ψ ∘ₗ F Λ ∘ₗ Φ) := by
  obtain ⟨E, i1, i2, hne, In, Out, Vs, hIn, hOut, hV, hFeq⟩ := hF
  refine ⟨E, i1, i2, hne, In ∘ₗ Φ, Ψ ∘ₗ Out, Vs, isChannel_comp' hIn hΦ, isChannel_comp' hΨ hOut,
    hV, ?_⟩
  intro Λ hΛ; show Ψ ∘ₗ F Λ ∘ₗ Φ = _; rw [hFeq Λ hΛ]; simp only [LinearMap.comp_assoc]

lemma realW_reindex {E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    (g : E ≃ E') {T : ℕ} {F : Superop O O → Superop S S'} (h : RealW E T F) : RealW E' T F := by
  obtain ⟨In, Out, Vs, hIn, hOut, hV, hF⟩ := h
  let pc := Equiv.prodCongr (Equiv.refl O) g
  refine ⟨reindexChan pc ∘ₗ In, Out ∘ₗ reindexChan pc.symm,
    fun t => reindexChan pc ∘ₗ Vs t ∘ₗ reindexChan pc.symm,
    isChannel_comp' (isChannel_reindex _) hIn, isChannel_comp' hOut (isChannel_reindex _),
    fun t => isChannel_comp' (isChannel_reindex _) (isChannel_comp' (hV t) (isChannel_reindex _)),
    ?_⟩
  intro Λ hΛ
  rw [runChain_conj (reindexChan pc) (reindexChan pc.symm) (reindex_comp_symm pc) Vs _
    (tensorMap Λ (idS E)) _ (fun t => rfl) (tensor_reindex_right g Λ) T, hF Λ hΛ]
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply]
  have hc : ∀ Y, reindexChan pc.symm (reindexChan pc Y) = Y := by intro Y; ext; simp [reindexChan]
  rw [hc, hc]

lemma realW_enlarge {E : Type} [Fintype E] [DecidableEq E] (G : Type) [Fintype G] [DecidableEq G]
    [Nonempty G] {T : ℕ} {F : Superop O O → Superop S S'} (h : RealW E T F) :
    RealW (E × G) T F := by
  obtain ⟨In, Out, Vs, hIn, hOut, hV, hF⟩ := h
  let g0 : G := Classical.arbitrary G
  let A := Equiv.prodAssoc O E G
  refine ⟨reindexChan A ∘ₗ appendRight (proj (ket g0)) ∘ₗ In,
    Out ∘ₗ ptraceRight ∘ₗ reindexChan A.symm,
    fun t => reindexChan A ∘ₗ tensorMap (Vs t) (idS G) ∘ₗ reindexChan A.symm,
    isChannel_comp' (isChannel_reindex _) (isChannel_comp' (isChannel_appendRight g0) hIn),
    isChannel_comp' hOut (isChannel_comp' isChannel_ptraceRight (isChannel_reindex _)),
    fun t => isChannel_comp' (isChannel_reindex _)
      (isChannel_comp' (isChannel_tensor (hV t) isChannel_idS) (isChannel_reindex _)), ?_⟩
  intro Λ hΛ
  rw [runChain_conj (reindexChan A) (reindexChan A.symm) (reindex_comp_symm A) _ _
    (tensorMap (tensorMap Λ (idS E)) (idS G)) _ (fun t => rfl) (tensor_assoc Λ) T,
    runChain_tensor, hF Λ hΛ]
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply]
  have hc : ∀ Y, reindexChan A.symm (reindexChan A Y) = Y := by intro Y; ext; simp [reindexChan]
  rw [hc, hc, tensor_id_append, ptrace_append, trace_proj_ket, one_smul]

lemma realW_comp {E : Type} [Fintype E] [DecidableEq E] {T1 T2 : ℕ}
    {F1 : Superop O O → Superop S S'} {F2 : Superop O O → Superop S' S''}
    (h1 : RealW E T1 F1) (h2 : RealW E T2 F2) : RealW E (T1 + T2) (fun Λ => F2 Λ ∘ₗ F1 Λ) := by
  obtain ⟨In1, Out1, V1, hIn1, hOut1, hV1, hF1⟩ := h1
  obtain ⟨In2, Out2, V2, hIn2, hOut2, hV2, hF2⟩ := h2
  let Vs : ℕ → Superop (O × E) (O × E) := fun t =>
    if t < T1 then V1 t else if t = T1 then V2 0 ∘ₗ In2 ∘ₗ Out1 ∘ₗ V1 T1 else V2 (t - T1)
  refine ⟨In1, Out2, Vs, hIn1, hOut2, ?_, ?_⟩
  · intro t
    simp only [Vs]
    split_ifs
    · exact hV1 t
    · exact isChannel_comp' (hV2 0) (isChannel_comp' hIn2 (isChannel_comp' hOut1 (hV1 T1)))
    · exact hV2 _
  intro Λ hΛ
  set Q := tensorMap Λ (idS E)
  have s1 : ∀ t, t < T1 → runChain Vs Q t = runChain V1 Q t := by
    intro t
    induction t with
    | zero => intro h; show Vs 0 = V1 0; simp [Vs, h]
    | succ t ih =>
      intro h
      show Vs (t + 1) ∘ₗ Q ∘ₗ runChain Vs Q t = V1 (t + 1) ∘ₗ Q ∘ₗ runChain V1 Q t
      rw [ih (by omega)]; simp [Vs, h]
  have s2 : runChain Vs Q T1 = V2 0 ∘ₗ In2 ∘ₗ Out1 ∘ₗ runChain V1 Q T1 := by
    cases T1 with
    | zero => show Vs 0 = V2 0 ∘ₗ In2 ∘ₗ Out1 ∘ₗ V1 0; simp [Vs]
    | succ k =>
      show Vs (k + 1) ∘ₗ Q ∘ₗ runChain Vs Q k = V2 0 ∘ₗ In2 ∘ₗ Out1 ∘ₗ
        (V1 (k + 1) ∘ₗ Q ∘ₗ runChain V1 Q k)
      rw [s1 k (by omega)]
      simp only [Vs, lt_irrefl, if_false, if_true]
      simp only [LinearMap.comp_assoc]
  have s3 : ∀ j, runChain Vs Q (T1 + j) = runChain V2 Q j ∘ₗ In2 ∘ₗ Out1 ∘ₗ runChain V1 Q T1 := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, s2]; rfl
    | succ j ih =>
      show Vs (T1 + j + 1) ∘ₗ Q ∘ₗ runChain Vs Q (T1 + j) =
        (V2 (j + 1) ∘ₗ Q ∘ₗ runChain V2 Q j) ∘ₗ In2 ∘ₗ Out1 ∘ₗ runChain V1 Q T1
      rw [ih]
      have : Vs (T1 + j + 1) = V2 (j + 1) := by
        simp only [Vs]; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
      rw [this]; simp only [LinearMap.comp_assoc]
  show F2 Λ ∘ₗ F1 Λ = Out2 ∘ₗ runChain Vs Q (T1 + T2) ∘ₗ In1
  rw [s3, hF1 Λ hΛ, hF2 Λ hΛ]
  simp only [LinearMap.comp_assoc]
  rfl

lemma realizes_comp {T1 T2 : ℕ} {F1 : Superop O O → Superop S S'}
    {F2 : Superop O O → Superop S' S''} (h1 : Realizes T1 F1) (h2 : Realizes T2 F2) :
    Realizes (T1 + T2) (fun Λ => F2 Λ ∘ₗ F1 Λ) := by
  obtain ⟨E1, i1, d1, hne1, h1⟩ := h1
  obtain ⟨E2, i2, d2, hne2, h2⟩ := h2
  refine ⟨E1 × E2, inferInstance, inferInstance, inferInstance, realW_comp ?_ ?_⟩
  · exact realW_enlarge E2 h1
  · exact realW_reindex (Equiv.prodComm E2 E1) (realW_enlarge E1 h2)

lemma realizes_const [Nonempty O] [Nonempty S'] (Φ : Superop S S') (hΦ : IsChannel Φ) :
    Realizes 0 (fun _ : Superop O O => Φ) := by
  let o0 : O := Classical.arbitrary O
  refine ⟨S', inferInstance, inferInstance, inferInstance,
    reindexChan (Equiv.prodComm S' O) ∘ₗ appendRight (proj (ket o0)) ∘ₗ Φ, ptraceLeft,
    fun _ => idS _,
    isChannel_comp' (isChannel_reindex _) (isChannel_comp' (isChannel_appendRight o0) hΦ),
    isChannel_ptraceLeft, fun _ => isChannel_idS, ?_⟩
  intro Λ hΛ
  apply LinearMap.ext; intro X
  show Φ X = ptraceLeft (idS _ (reindexChan (Equiv.prodComm S' O) (appendRight (proj (ket o0)) (Φ X))))
  rw [LinearMap.id_apply, ptraceLeft_prep, trace_proj_ket, one_smul]

lemma realizes_query : Realizes 1 (fun Λ : Superop O O => Λ) := by
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, appendRight (proj (ket ())),
    ptraceRight, fun _ => idS _, isChannel_appendRight (), isChannel_ptraceRight,
    fun _ => isChannel_idS, ?_⟩
  intro Λ hΛ
  apply LinearMap.ext; intro X
  show Λ X = ptraceRight (idS _ (tensorMap Λ (idS Unit) (idS _ (appendRight (proj (ket ())) X))))
  rw [LinearMap.id_apply, LinearMap.id_apply, tensor_id_append, ptrace_append, trace_proj_ket,
    one_smul]

lemma realizes_tensor_id (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] {T : ℕ}
    {F : Superop O O → Superop S S'} (h : Realizes T F) :
    Realizes T (fun Λ => tensorMap (F Λ) (idS R)) := by
  obtain ⟨E, i1, d1, hne, In, Out, Vs, hIn, hOut, hV, hF⟩ := h
  let A := Equiv.prodAssoc O E R
  refine ⟨E × R, inferInstance, inferInstance, inferInstance,
    reindexChan A ∘ₗ tensorMap In (idS R), tensorMap Out (idS R) ∘ₗ reindexChan A.symm,
    fun t => reindexChan A ∘ₗ tensorMap (Vs t) (idS R) ∘ₗ reindexChan A.symm,
    isChannel_comp' (isChannel_reindex _) (isChannel_tensor hIn isChannel_idS),
    isChannel_comp' (isChannel_tensor hOut isChannel_idS) (isChannel_reindex _),
    fun t => isChannel_comp' (isChannel_reindex _)
      (isChannel_comp' (isChannel_tensor (hV t) isChannel_idS) (isChannel_reindex _)), ?_⟩
  intro Λ hΛ
  show tensorMap (F Λ) (idS R) = _
  rw [runChain_conj (reindexChan A) (reindexChan A.symm) (reindex_comp_symm A) _ _
    (tensorMap (tensorMap Λ (idS E)) (idS R)) _ (fun t => rfl) (tensor_assoc Λ) T,
    runChain_tensor, hF Λ hΛ]
  have hc : reindexChan A.symm ∘ₗ reindexChan A = LinearMap.id := reindex_comp_symm A
  calc tensorMap (Out ∘ₗ runChain Vs (tensorMap Λ (idS E)) T ∘ₗ In) (idS R)
      = tensorMap Out (idS R) ∘ₗ tensorMap (runChain Vs (tensorMap Λ (idS E)) T) (idS R) ∘ₗ
          tensorMap In (idS R) := by
        rw [tensorMap_comp, tensorMap_comp]; rfl
    _ = _ := by
        apply LinearMap.ext; intro X
        simp only [LinearMap.comp_apply]
        have hc' : ∀ Y, reindexChan A.symm (reindexChan A Y) = Y := by
          intro Y; ext; simp [reindexChan]
        rw [hc', hc']

lemma realizes_id_tensor (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] {T : ℕ}
    {F : Superop O O → Superop S S'} (h : Realizes T F) :
    Realizes T (fun Λ => tensorMap (idS R) (F Λ)) := by
  have h2 := realizes_pre_post (realizes_tensor_id R h)
    (isChannel_reindex (Equiv.prodComm R S)) (isChannel_reindex (Equiv.prodComm S' R))
  refine realizes_congr ?_ h2
  intro Λ _
  rw [tensor_id_left_eq]

end realF


/-! ## Part F: tensor powers, chains, simulation -/

section partF
variable {O : Type} [Fintype O] [DecidableEq O]

lemma piMap_zero {A : Type} [Fintype A] [DecidableEq A] (Φ : Superop A A) :
    piMap (fun _ : Fin 0 => Φ) = idS _ := by
  apply superop_ext; intro u v
  ext y₁ y₂
  rw [piMap_single_apply]
  have h1 : u = y₁ := Subsingleton.elim _ _
  have h2 : v = y₂ := Subsingleton.elim _ _
  simp [h1, h2]

lemma piMap_succ {A : Type} [Fintype A] [DecidableEq A] (Φ : Superop A A) (L : ℕ) :
    piMap (fun _ : Fin (L + 1) => Φ) =
      reindexChan (Fin.consEquiv (fun _ : Fin (L + 1) => A)) ∘ₗ
        tensorMap Φ (piMap (fun _ : Fin L => Φ)) ∘ₗ
          reindexChan (Fin.consEquiv (fun _ : Fin (L + 1) => A)).symm := by
  apply superop_ext; intro u v
  simp only [LinearMap.comp_apply, reindex_single]
  ext y₁ y₂
  rw [piMap_single_apply]
  simp only [reindexChan, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [tensorMap_single_apply, piMap_single_apply, Fin.prod_univ_succ]
  rfl

lemma realizes_piMap {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty O] {T : ℕ}
    {F : Superop O O → Superop A A} (h : Realizes T F) :
    ∀ L : ℕ, Realizes (L * T) (fun Λ => piMap (fun _ : Fin L => F Λ))
  | 0 => by
      rw [zero_mul]
      exact realizes_congr (fun Λ _ => (piMap_zero (F Λ)).symm)
        (realizes_const (idS _) isChannel_idS)
  | L + 1 => by
      have ih := realizes_piMap h L
      have h1 := realizes_comp (realizes_tensor_id (Fin L → A) h) (realizes_id_tensor A ih)
      have h2 := realizes_pre_post h1
        (isChannel_reindex (Fin.consEquiv (fun _ : Fin (L + 1) => A)).symm)
        (isChannel_reindex (Fin.consEquiv (fun _ : Fin (L + 1) => A)))
      refine realizes_cast (by ring) (realizes_congr ?_ h2)
      intro Λ _
      rw [piMap_succ, tensorMap_comp]
      rfl

lemma realizes_runChain {S : Type} [Fintype S] [DecidableEq S] [Nonempty O] [Nonempty S]
    (Vs : ℕ → Superop S S) (hV : ∀ t, IsChannel (Vs t)) {K : ℕ}
    {G : Superop O O → Superop S S} (hG : Realizes K G) :
    ∀ k : ℕ, Realizes (k * K) (fun Λ => runChain Vs (G Λ) k)
  | 0 => by
      rw [zero_mul]
      exact realizes_congr (fun Λ _ => rfl) (realizes_const (Vs 0) (hV 0))
  | k + 1 => by
      have h1 := realizes_comp (realizes_runChain Vs hV hG k) hG
      have h2 := realizes_pre_post h1 isChannel_idS (hV (k + 1))
      refine realizes_cast (by ring) (realizes_congr ?_ h2)
      intro Λ _
      rfl

lemma density_channel {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] {Φ : Superop a b}
    (h : IsChannel Φ) {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) : IsDensity (Φ ρ) := by
  refine ⟨?_, by rw [channel_trace h, hρ.2]⟩
  obtain ⟨k, K, hK, rfl⟩ := h
  rw [krausMap_apply]
  exact Matrix.posSemidef_sum _ (fun i _ => hρ.1.mul_mul_conjTranspose_same (K i))

lemma dual_meas {a b Y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype Y] {Φ : Superop a b} (h : IsChannel Φ) (M : Y → Matrix b b ℂ)
    (hM : ∀ y, (M y).PosSemidef) (hMs : ∑ y, M y = 1) :
    ∃ M' : Y → Matrix a a ℂ, (∀ y, (M' y).PosSemidef) ∧ ∑ y, M' y = 1 ∧
      ∀ y X, (M y * Φ X).trace = (M' y * X).trace := by
  obtain ⟨k, K, hK, rfl⟩ := h
  refine ⟨fun y => ∑ i, (K i)ᴴ * M y * K i, ?_, ?_, ?_⟩
  · intro y
    exact Matrix.posSemidef_sum _ (fun i _ => (hM y).conjTranspose_mul_mul_same (K i))
  · rw [Finset.sum_comm]
    have : ∀ i, ∑ y, (K i)ᴴ * M y * K i = (K i)ᴴ * K i := by
      intro i; rw [← Matrix.sum_mul, ← Matrix.mul_sum, hMs, Matrix.mul_one]
    simp only [this, hK]
  · intro y X
    rw [krausMap_apply, Finset.mul_sum, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]

lemma stateAt_eq_runChain {Y : Type} [Fintype Y] {T : ℕ} (B : QueryAlg O Y T) (Φ : Superop O O)
    (t : ℕ) : B.stateAt Φ t = runChain (fun t => conjChan (uAt B.U t)) (tensorMap Φ (idS B.W)) t
      B.init := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show conjChan (uAt B.U (t + 1)) (tensorMap Φ (idS B.W) (B.stateAt Φ t)) = _
    rw [ih]; rfl

lemma isChannel_uAt {S : Type} [Fintype S] [DecidableEq S] {T : ℕ}
    (U : Fin (T + 1) → Matrix.unitaryGroup S ℂ) (t : ℕ) : IsChannel (conjChan (uAt U t)) := by
  unfold uAt
  split_ifs with h
  · exact isChannel_conj _ (Matrix.mem_unitaryGroup_iff'.mp (U ⟨t, h⟩).2)
  · exact isChannel_conj _ (by simp)

theorem simulate {Y : Type} [Fintype Y] [Nonempty O] {TQ K : ℕ} (alg : QueryAlg O Y TQ)
    {F : Superop O O → Superop O O} (hF : Realizes K F) :
    ∃ B : QueryAlg O Y (TQ * K), ∀ Λ, IsChannel Λ → ∀ y, B.outProb Λ y = alg.outProb (F Λ) y := by
  have hW : Nonempty alg.W := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := alg.init_density.2
    have : alg.init.trace = 0 := by simp [Matrix.trace]
    rw [this] at h1; exact zero_ne_one h1
  have hG := realizes_tensor_id alg.W hF
  have hC := realizes_runChain (fun t => conjChan (uAt alg.U t)) (isChannel_uAt alg.U) hG TQ
  obtain ⟨E, iE, dE, hE, In, Out, Vs, hIn, hOut, hV, heq⟩ := hC
  obtain ⟨M', hM'psd, hM's, hM'tr⟩ := dual_meas hOut alg.meas alg.meas_psd alg.meas_sum
  obtain ⟨B, hB⟩ := extract (TQ * K) (In alg.init) (density_channel hIn alg.init_density) Vs hV
    M' hM'psd hM's
  refine ⟨B, fun Λ hΛ y => ?_⟩
  rw [hB, ← hM'tr]
  show _ = (alg.meas y * alg.stateAt (F Λ) TQ).trace.re
  have h := heq Λ hΛ
  dsimp only at h
  rw [stateAt_eq_runChain, h]
  rfl

end partF


/-! ## Imported infrastructure (from the accepted proof of Lemma 13) -/
def diagSub (α : Type) [Fintype α] [DecidableEq α] : Submodule ℂ (Matrix α α ℂ) where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  add_mem' := by intro A B hA hB i j h; simp [hA i j h, hB i j h]
  zero_mem' := by intro i j h; simp
  smul_mem' := by intro c A hA i j h; simp [hA i j h]

theorem zSpan_diag {n : ℕ} (M : Matrix (Bits n) (Bits n) ℂ) (hM : M ∈ zSpan n n) :
    M = diagonal fun z => M z z := by
  have h : zSpan n n ≤ diagSub (Bits n) := by
    unfold zSpan
    rw [Submodule.span_le]
    rintro M ⟨b, -, rfl⟩
    intro i j hij
    simp [zStr, Matrix.diagonal_apply, hij]
  have hd := h hM
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [hd i j hij, Matrix.diagonal_apply, if_neg hij]

/-- `Λ^{⊗L}` on the query blocks, for a Kraus map `Λ`. -/
theorem layer_kraus {n m L : ℕ} {ι : Type} [Fintype ι]
    (A : ι → Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ) :
    layer (L := L) (krausMap A) = krausMap (fun κ : Fin L → ι =>
      permMat (eBlocks n m L).symm * ((Matrix.of fun (y x : Fin L → Bits n × Bits m) =>
        ∏ l, A (κ l) (y l) (x l)) ⊗ₖ (1 : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ)) *
        permMat (eBlocks n m L)) := by
  unfold layer
  rw [piMap_krausMap (fun _ : Fin L => A), tensorMap_krausMap_id, reindexChan_eq, reindexChan_eq,
    krausMap_comp_conjChan, conjChan_comp_krausMap]
  congr 1
  funext κ
  rw [Matrix.mul_assoc]

theorem eBlocks_apply {n m L : ℕ} (F : Full n m L) :
    eBlocks n m L F = ((fun l => (F.1.1 l, F.2.1 l)), (F.1.2, F.2.2)) := by
  rcases F with ⟨⟨q, x⟩, ⟨r, y⟩⟩
  simp [eBlocks, Equiv.prodProdProdComm, Equiv.arrowProdEquivProdArrow]

/-- A layer of diagonal block operators is diagonal. -/
theorem layer_diag {n m L : ℕ} {ι : Type} (a : ι → Bits n × Bits m → ℂ) (κ : Fin L → ι) :
    permMat (eBlocks n m L).symm * ((Matrix.of fun (y x : Fin L → Bits n × Bits m) =>
        ∏ l, (diagonal (a (κ l))) (y l) (x l)) ⊗ₖ
          (1 : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ)) * permMat (eBlocks n m L) =
      diagonal fun F : Full n m L => ∏ l, a (κ l) (F.1.1 l, F.2.1 l) := by
  ext F F'
  rw [mul_permMat_apply, permMat_mul_apply, Equiv.symm_symm, kroneckerMap_apply, Matrix.of_apply,
    eBlocks_apply, eBlocks_apply, Matrix.diagonal_apply]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : F = F'
  · subst h; simp
  · rw [if_neg h]
    rcases F with ⟨⟨q, x⟩, ⟨r, y⟩⟩
    rcases F' with ⟨⟨q', x'⟩, ⟨r', y'⟩⟩
    by_cases hd : (x, y) = (x', y')
    · rw [if_pos hd, mul_one]
      simp only [Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      have : ∃ l, (q l, r l) ≠ (q' l, r' l) := by
        by_contra hc; push_neg at hc
        apply h
        have hq : q = q' := funext fun l => (Prod.mk.inj (hc l)).1
        have hr : r = r' := funext fun l => (Prod.mk.inj (hc l)).2
        rw [hq, hr]
      obtain ⟨l, hl⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
    · rw [if_neg hd, mul_zero]

end W94



namespace W94

theorem diag_comm {α : Type} [Fintype α] [DecidableEq α] (d d' : α → ℂ) :
    Commute (diagonal d) (diagonal d') := by
  unfold Commute SemiconjBy
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

theorem had_comm {n m L : ℕ} (d : QI n L → ℂ) :
    Commute (diagonal fun F : Full n m L => d F.1.1) (hadQR (n := n) (m := m) (L := L)) := by
  unfold Commute SemiconjBy
  ext F F'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold hadQR
  simp only [Matrix.of_apply]
  split_ifs with h
  · rw [h.1]; ring
  · simp

theorem agg_comm {n m L : ℕ} (w : ℝ) (d : QI n L → ℂ) :
    Commute (diagonal fun F : Full n m L => d F.1.1) (aggU (n := n) (m := m) (L := L) w) := by
  unfold aggU aggDiag
  exact ((had_comm d).mul_right (diag_comm _ _)).mul_right (had_comm d)

end W94

namespace W94

variable {α : Type} [Fintype α]

/-- The squared norm `‖x‖²`. -/
noncomputable def nsq (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma nsq_nonneg (x : α → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma vnorm_sq (x : α → ℂ) : vnorm x ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)

lemma nsq_zero : nsq (0 : α → ℂ) = 0 := by simp [nsq]

lemma ip_self (x : α → ℂ) : ip x x = ((nsq x : ℝ) : ℂ) := by
  unfold ip nsq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']

lemma ip_conj (x y : α → ℂ) : ip y x = star (ip x y) := by
  unfold ip
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]

variable {S : Type} [Fintype S] [DecidableEq S]
/-- The trace norm of a Hermitian matrix is the sum of the absolute eigenvalues. -/
lemma traceNorm_herm (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    traceNorm Y = ∑ i, |hY.eigenvalues i| := by
  set hB := (posSemidef_conjTranspose_mul_self Y).isHermitian with hBdef
  have hYY : Yᴴ * Y = cfc (fun x : ℝ => x ^ 2) Y := by
    rw [hY.eq]
    rw [cfc_pow (fun x : ℝ => x) 2 Y (ha := hY.isSelfAdjoint), cfc_id' ℝ Y (ha := hY.isSelfAdjoint),
      pow_two]
  have h1 : (Yᴴ * Y).charpoly.roots =
      Multiset.map (fun i => (((hY.eigenvalues i) ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hYY, hY.charpoly_cfc_eq, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  have h2 := hB.roots_charpoly_eq_eigenvalues
  rw [h1] at h2
  have h3 : Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map (fun i => (hY.eigenvalues i) ^ 2) Finset.univ.val := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]
    exact h2.symm
  have h5 : traceNorm Y = ∑ i, Real.sqrt (hB.eigenvalues i) := rfl
  rw [h5]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h4 : Multiset.map (fun i => Real.sqrt (hB.eigenvalues i)) Finset.univ.val =
      Multiset.map Real.sqrt (Multiset.map hB.eigenvalues Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [h4, h3, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  simp [Real.sqrt_sq_eq_abs]

/-- A matrix of numerical radius at most one (real part). -/
def Contr (M : Matrix S S ℂ) : Prop := ∀ v : S → ℂ, |(ip v (M *ᵥ v)).re| ≤ nsq v

lemma ip_adj' (A : Matrix S S ℂ) (v w : S → ℂ) : ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma spec (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    Y = (hY.eigenvectorUnitary : Matrix S S ℂ) * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) *
      star (hY.eigenvectorUnitary : Matrix S S ℂ) := by
  conv_lhs => rw [hY.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma unit_star_mul (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    star (hY.eigenvectorUnitary : Matrix S S ℂ) * (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hY.eigenvectorUnitary.2

lemma unit_mul_star (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    (hY.eigenvectorUnitary : Matrix S S ℂ) * star (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2

/-- Hölder-type bound: `|Re tr(M Y)| ≤ ‖Y‖₁` for a contraction `M`. -/
lemma re_trace_le (Y : Matrix S S ℂ) (hY : Y.IsHermitian) (M : Matrix S S ℂ) (hM : Contr M) :
    |(M * Y).trace.re| ≤ traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  rw [← hU] at hUU
  have hYs := spec Y hY
  rw [← hU] at hYs
  have htr : (M * Y).trace = ∑ i, ip (fun a => U a i) (M *ᵥ fun a => U a i) *
      ((hY.eigenvalues i : ℝ) : ℂ) := by
    nth_rewrite 1 [hYs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc]
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag, Matrix.mul_diagonal]
    congr 1
  have hcol : ∀ i, nsq (fun a => U a i) = 1 := by
    intro i
    have h := congrFun (congrFun hUU i) i
    simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    have h2 : ip (fun a => U a i) (fun a => U a i) = 1 := by
      unfold ip; rw [← h]
    rw [ip_self] at h2
    exact_mod_cast h2
  rw [htr, traceNorm_herm Y hY, Complex.re_sum]
  calc |∑ i, (ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re|
      ≤ ∑ i, |(ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |hY.eigenvalues i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
        have := hM (fun a => U a i)
        rw [hcol i] at this
        nlinarith [abs_nonneg (hY.eigenvalues i)]

/-- The sign of a Hermitian matrix attains the trace norm. -/
lemma exists_sign (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    ∃ M : Matrix S S ℂ, Contr M ∧ (M * Y).trace.re = traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  have hUU' := unit_mul_star Y hY
  rw [← hU] at hUU hUU'
  have hYs := spec Y hY
  rw [← hU] at hYs
  let sg : S → ℂ := fun i => if 0 ≤ hY.eigenvalues i then 1 else -1
  refine ⟨U * diagonal sg * star U, ?_, ?_⟩
  · intro v
    have h1 : ip v ((U * diagonal sg * star U) *ᵥ v) =
        ip (star U *ᵥ v) (diagonal sg *ᵥ (star U *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have key := ip_adj' (Uᴴ) v (diagonal sg *ᵥ (star U *ᵥ v))
      rw [Matrix.conjTranspose_conjTranspose] at key
      rw [← key]
      rfl
    rw [h1]
    set w := star U *ᵥ v with hw
    have h2 : nsq w = nsq v := by
      have := ip_adj' (star U) v w
      have h3 : ip w w = ip v v := by
        rw [hw, ip_adj', Matrix.mulVec_mulVec]
        rw [show (star U)ᴴ = U by rw [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]]
        rw [hUU', Matrix.one_mulVec]
      rw [ip_self, ip_self] at h3
      exact_mod_cast h3
    rw [← h2]
    unfold ip nsq
    rw [Complex.re_sum]
    calc |∑ i, (star (w i) * (diagonal sg *ᵥ w) i).re|
        ≤ ∑ i, |(star (w i) * (diagonal sg *ᵥ w) i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖w i‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Matrix.mulVec_diagonal]
          have hn : (star (w i) * (sg i * w i)) = sg i * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
            push_cast; ring
          rw [hn]
          simp only [sg]
          have hx : (0 : ℝ) ≤ ‖w i‖ ^ 2 := by positivity
          split_ifs
          · rw [one_mul, Complex.ofReal_re, abs_of_nonneg hx]
          · rw [neg_one_mul, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg hx]
  · have htr : (U * diagonal sg * star U * Y).trace =
        ∑ i, sg i * ((hY.eigenvalues i : ℝ) : ℂ) := by
      conv_lhs => rw [hYs]
      have : U * diagonal sg * star U * (U * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) * star U) =
          U * (diagonal sg * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [htr, traceNorm_herm Y hY, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sg]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push_neg at h; simp [abs_of_neg h]

lemma tn_nonneg {β : Type} [Fintype β] [DecidableEq β] (Y : Matrix β β ℂ) : 0 ≤ traceNorm Y :=
  Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

lemma tn_sub (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y - Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y - Z) (hY.sub hZ)
  rw [← hMe, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := neg_abs_le ((M * Z).trace.re)
  linarith

lemma tn_add (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y + Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y + Z) (hY.add hZ)
  rw [← hMe, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := le_abs_self ((M * Z).trace.re)
  linarith

lemma tn_sum_smul {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (D : ι → Matrix α α ℂ) (hD : ∀ i, (D i).IsHermitian) :
    traceNorm (∑ i, ((p i : ℝ) : ℂ) • D i) ≤ ∑ i, p i * traceNorm (D i) := by
  have hH : (∑ i, ((p i : ℝ) : ℂ) • D i).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.conjTranspose_smul, (hD i).eq, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨M, hM, hMe⟩ := exists_sign _ hH
  rw [← hMe, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_le_sum; intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (re_trace_le _ (hD i) M hM)) (hp i)

end W94

namespace W94
section dn
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
lemma dnorm_le (Φ : Superop a b) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (k : ℕ) (ρ : Matrix (a × Fin k) (a × Fin k) ℂ), IsDensity ρ →
      traceNorm (tensorMap Φ (idS (Fin k)) ρ) ≤ c) : dnorm Φ ≤ c := by
  unfold dnorm
  apply Real.sSup_le _ hc
  rintro t ⟨k, ρ, hρ, rfl⟩
  exact h k ρ hρ
end dn

variable {n m L : ℕ}
lemma norm_sgn {k : ℕ} (a z : Bits k) : ‖sgn a z‖ = 1 := by
  simp [sgn]

lemma norm_plus_sq (k : ℕ) (w : Bits k) : ‖plusState k w‖ ^ 2 = (1 / 2 : ℝ) ^ k := by
  simp only [plusState, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, ← pow_mul]
  rw [mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma sum_plus (k : ℕ) : ∑ _w : Bits k, (1 / 2 : ℝ) ^ k = 1 := by
  rw [Finset.sum_const, Finset.card_univ]
  simp [Fintype.card_fun, Fintype.card_bool]

lemma xorB_xorB (y x : Bits n) : xorB (xorB y x) x = y := by
  funext i
  unfold xorB
  cases y i <;> cases x i <;> rfl

/-- Translation by `x` on bitstrings. -/
def xorEquiv (x : Bits n) : Bits n ≃ Bits n where
  toFun z := xorB z x
  invFun z := xorB z x
  left_inv z := xorB_xorB z x
  right_inv z := xorB_xorB z x

lemma xorB_self (x : Bits n) : xorB x x = zeroB n := by
  funext i
  unfold xorB zeroB
  cases x i <;> rfl

lemma sgn_prod {k : ℕ} (a z : Bits k) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn dotB
  rw [← Finset.prod_const, Finset.prod_filter]
lemma sgn_xorL {k : ℕ} (a b w : Bits k) : sgn (xorB a b) w = sgn a w * sgn b w := by
  rw [sgn_prod, sgn_prod, sgn_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases w i <;> simp

lemma sgn_comm {k : ℕ} (a w : Bits k) : sgn a w = sgn w a := by
  rw [sgn_prod, sgn_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma sgn_sq {k : ℕ} (a x : Bits k) : sgn a x * sgn a x = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma xorB_eq_zero {k : ℕ} (u c : Bits k) : xorB u c = zeroB k ↔ u = c := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    unfold xorB zeroB at this
    cases hu : u i <;> cases hc : c i <;> simp_all
  · rintro rfl
    exact xorB_self u

lemma sum_sgn {k : ℕ} (a : Bits k) :
    ∑ w : Bits k, sgn a w = if a = zeroB k then (2 : ℂ) ^ k else 0 := by
  simp_rw [sgn_prod]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    if (a i && b) = true then (-1 : ℂ) else 1)]
  have hf : ∀ i, (∑ b : Bool, if (a i && b) = true then (-1 : ℂ) else 1) =
      if a i = true then 0 else 2 := by
    intro i
    cases a i <;> simp [Fintype.sum_bool] <;> norm_num
  simp_rw [hf]
  by_cases ha : a = zeroB k
  · subst ha
    simp [zeroB]
  · rw [if_neg ha]
    obtain ⟨i, hi⟩ : ∃ i, a i = true := by
      by_contra hc
      push_neg at hc
      apply ha
      funext i
      simpa [zeroB] using hc i
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma had_plus {k : ℕ} (u c : Bits k) :
    ∑ w, hadamardN k u w * (sgn c w * plusState k w) = if u = c then 1 else 0 := by
  simp only [hadamardN, plusState]
  have h1 : ∀ w : Bits k, sgn u w / ((Real.sqrt 2 : ℂ)) ^ k *
      (sgn c w * (1 / ((Real.sqrt 2 : ℂ)) ^ k)) = sgn (xorB u c) w / 2 ^ k := by
    intro w
    rw [sgn_xorL, ← sqrt2_sq, ← pow_mul, mul_comm 2 k, pow_mul]
    have : ((Real.sqrt 2 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by
      rw [Complex.ofReal_ne_zero]; positivity)
    field_simp
  simp_rw [h1]
  rw [← Finset.sum_div, sum_sgn]
  by_cases huc : u = c
  · rw [if_pos ((xorB_eq_zero u c).mpr huc), if_pos huc]
    field_simp
  · rw [if_neg (fun h => huc ((xorB_eq_zero u c).mp h)), if_neg huc, zero_div]

lemma had_sq {k : ℕ} (u u' : Bits k) :
    ∑ w, hadamardN k u w * hadamardN k w u' = if u = u' then 1 else 0 := by
  rw [← had_plus u u']
  apply Finset.sum_congr rfl
  intro w _
  simp only [hadamardN, plusState]
  rw [sgn_comm w u']
  ring

lemma hadQR_sq : (hadQR : Matrix (Full n m L) (Full n m L) ℂ) * hadQR = 1 := by
  ext F F''
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single F.1]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single F.2.2]
    · simp only [hadQR, Matrix.of_apply, true_and]
      by_cases hc : F.1 = F''.1 ∧ F.2.2 = F''.2.2
      · simp only [hc, and_self, if_true]
        have hprod : ∑ qr : QR m L, (∏ l, hadamardN m (F.2.1 l) (qr l)) *
            ∏ l, hadamardN m (qr l) (F''.2.1 l) = ∏ l, (if F.2.1 l = F''.2.1 l then 1 else 0) := by
          simp_rw [← Finset.prod_mul_distrib]
          rw [← Fintype.prod_sum (fun (l : Fin L) (w : Bits m) =>
            hadamardN m (F.2.1 l) w * hadamardN m w (F''.2.1 l))]
          simp_rw [had_sq]
        rw [hprod, Finset.prod_boole, Matrix.one_apply]
        by_cases hq : F.2.1 = F''.2.1
        · have hF : F = F'' := Prod.ext hc.1 (Prod.ext hq hc.2)
          simp [hF]
        · have hF : F ≠ F'' := fun h => hq (by rw [h])
          have : ¬ ∀ l, F.2.1 l = F''.2.1 l := fun h => hq (funext h)
          simp [hF, this]
      · have hF : F ≠ F'' := fun h => hc ⟨by rw [h], by rw [h]⟩
        rw [Matrix.one_apply, if_neg hF]
        apply Finset.sum_eq_zero
        intro qr _
        by_cases h1 : F.1 = F''.1
        · have h2 : F.2.2 ≠ F''.2.2 := fun h2 => hc ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro qr _
      simp [hadQR, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro p _
    simp [hadQR, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- The block factors after the Hadamard transform of the response registers. -/
noncomputable def gblk (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m)
    (b : Bool) : Bits n × Bits m → ℂ :=
  if b then (fun zu => if zu.1 = x ∧ zu.2 = xorB (f x) τl then Θs (zeroB n) else 0)
  else (fun zu => if zu.1 ≠ x ∧ zu.2 = xorB τl (f zu.1) then Θs (xorB zu.1 x) else 0)

end W94

namespace W94

/-! diagonal unitaries -/

lemma diag_unitary {α : Type} [Fintype α] [DecidableEq α] (g : α → ℂ)
    (hg : ∀ i, star (g i) * g i = 1) : (diagonal g)ᴴ * diagonal g = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; funext i; exact hg i

lemma star_negOnePow (k : ℕ) : star ((-1 : ℂ) ^ k) * (-1 : ℂ) ^ k = 1 := by
  rw [star_pow, star_neg, star_one, ← mul_pow]; simp

lemma star_sgn_mul {k : ℕ} (a z : Bits k) : star (sgn a z) * sgn a z = 1 :=
  star_negOnePow _

variable {n m L : ℕ}

/-- The diagonal of the layer of Boolean oracles. -/
noncomputable def Lf (f : Bits n → Bits m) : Matrix (Full n m L) (Full n m L) ℂ :=
  diagonal fun F => ∏ l, sgn (f (F.1.1 l)) (F.2.1 l)

lemma layer_bool (f : Bits n → Bits m) :
    layer (L := L) (boolOracle f) = conjChan (Lf (L := L) f) := by
  unfold boolOracle
  rw [conjChan_eq_krausMap, layer_kraus, krausMap_unique]
  congr 1
  exact layer_diag (fun _ : Unit => fun xy : Bits n × Bits m => sgn (f xy.1) xy.2) default

lemma Lf_unitary (f : Bits n → Bits m) : (Lf (L := L) f)ᴴ * Lf f = 1 := by
  apply diag_unitary
  intro F
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => star_sgn_mul _ _

lemma Lf_sq (f : Bits n → Bits m) : (Lf (L := L) f) * Lf f = 1 := by
  unfold Lf
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext F
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => sgn_sq _ _

lemma zPat_eq (τ : Fin L → Bits m) : zPat (n := n) τ =
    diagonal fun F : Full n m L => (-1 : ℂ) ^ (∑ l, dotB (τ l) (F.2.1 l)) := rfl

lemma zPat_unitary (τ : Fin L → Bits m) : (zPat (n := n) τ)ᴴ * zPat τ = 1 :=
  diag_unitary _ fun F => star_negOnePow _

lemma boolU_unitary (f : Bits n → Bits m) : (boolOracleU f)ᴴ * boolOracleU f = 1 :=
  diag_unitary _ fun xy => star_sgn_mul _ _

lemma isChannel_bool (f : Bits n → Bits m) : IsChannel (boolOracle f) :=
  isChannel_conj _ (boolU_unitary f)

end W94

namespace W94

section rect
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma ip_adj2 (A : Matrix b a ℂ) (v : a → ℂ) (w : b → ℂ) : ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma nsq_isom (A : Matrix b a ℂ) (hA : Aᴴ * A = 1) (v : a → ℂ) : nsq (A *ᵥ v) = nsq v := by
  have h : ip (A *ᵥ v) (A *ᵥ v) = ip v v := by
    rw [ip_adj2, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  rw [ip_self, ip_self] at h
  exact_mod_cast h

lemma isom_mul {c : Type} [Fintype c] (A : Matrix c b ℂ) (B : Matrix b a ℂ) (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

lemma isom_kron_one {R : Type} [Fintype R] [DecidableEq R] (W : Matrix b a ℂ) (hW : Wᴴ * W = 1) :
    (W ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (W ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hW,
    Matrix.one_mul, Matrix.one_kronecker_one]

lemma conj_proj (A : Matrix b a ℂ) (v : a → ℂ) : A * proj v * Aᴴ = proj (A *ᵥ v) := by
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma proj_herm (v : a → ℂ) : (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, mul_comm]

lemma rho_decomp (ρ : Matrix a a ℂ) (hH : ρ.IsHermitian) :
    ρ = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) •
      proj (fun x => (hH.eigenvectorUnitary : Matrix a a ℂ) x i) := by
  conv_lhs => rw [spec ρ hH]
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, proj,
    smul_eq_mul, star_eq_conjTranspose, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl; intro i _
  ring

lemma col_unit (ρ : Matrix a a ℂ) (hH : ρ.IsHermitian) (i : a) :
    ∑ x, ‖(hH.eigenvectorUnitary : Matrix a a ℂ) x i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (unit_star_mul ρ hH) i) i
  simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h
  have h2 : ((∑ x, ‖(hH.eigenvectorUnitary : Matrix a a ℂ) x i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    apply Finset.sum_congr rfl; intro x _
    rw [Complex.star_def, Complex.conj_mul']
  exact_mod_cast h2

end rect

lemma kron_one_mulVec {α β R : Type} [Fintype β] [Fintype R] [DecidableEq R] (W : Matrix α β ℂ)
    (u : β × R → ℂ) (F : α) (κ : R) :
    ((W ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ u) (F, κ) = ∑ xy, W F xy * u (xy, κ) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  apply Finset.sum_congr rfl; intro xy _
  rw [Finset.sum_eq_single κ]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Disjoint supports: the generic Euclidean bound. -/
lemma bound_disjoint {α β K : Type} [Fintype α] [Fintype β] [Fintype K] [DecidableEq β]
    (D : Matrix α β ℂ) (dat : α → β) (M : ℝ) (hM : 0 ≤ M)
    (hsupp : ∀ F xy, xy ≠ dat F → D F xy = 0)
    (hcol : ∀ xy, ∑ F, ‖D F xy‖ ^ 2 ≤ M ^ 2)
    (u : β × K → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    ∑ p : α × K, ‖∑ xy, D p.1 xy * u (xy, p.2)‖ ^ 2 ≤ M ^ 2 := by
  have h1 : ∀ p : α × K, ‖∑ xy, D p.1 xy * u (xy, p.2)‖ ^ 2 =
      ∑ xy, ‖D p.1 xy‖ ^ 2 * ‖u (xy, p.2)‖ ^ 2 := by
    intro p
    rw [Finset.sum_eq_single (dat p.1), Finset.sum_eq_single (dat p.1)]
    · rw [norm_mul, mul_pow]
    · intro b _ hb; rw [hsupp p.1 b hb]; simp
    · simp
    · intro b _ hb; rw [hsupp p.1 b hb, zero_mul]
    · simp
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  calc ∑ F, ∑ κ, ∑ xy, ‖D F xy‖ ^ 2 * ‖u (xy, κ)‖ ^ 2
      = ∑ F, ∑ xy, ∑ κ, ‖D F xy‖ ^ 2 * ‖u (xy, κ)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro F _; exact Finset.sum_comm
    _ = ∑ xy, ∑ F, ∑ κ, ‖D F xy‖ ^ 2 * ‖u (xy, κ)‖ ^ 2 := Finset.sum_comm
    _ = ∑ xy, (∑ F, ‖D F xy‖ ^ 2) * (∑ κ, ‖u (xy, κ)‖ ^ 2) := by
        apply Finset.sum_congr rfl; intro xy _; rw [Finset.sum_mul_sum]
    _ ≤ ∑ xy, M ^ 2 * (∑ κ, ‖u (xy, κ)‖ ^ 2) := by
        apply Finset.sum_le_sum; intro xy _
        exact mul_le_mul_of_nonneg_right (hcol xy) (Finset.sum_nonneg fun _ _ => by positivity)
    _ = M ^ 2 := by
        rw [← Finset.mul_sum, ← Fintype.sum_prod_type', hu, mul_one]

end W94

namespace W94

variable {n m L : ℕ}

/-! ### The aggregator is unitary -/

lemma star_sgn {k : ℕ} (a z : Bits k) : star (sgn a z) = sgn a z := by
  unfold sgn; rw [star_pow, star_neg, star_one]

lemma star_sqrt2_pow (k : ℕ) : star (((Real.sqrt 2 : ℝ) : ℂ) ^ k) = ((Real.sqrt 2 : ℝ) : ℂ) ^ k := by
  rw [star_pow, Complex.star_def, Complex.conj_ofReal]

lemma hadQR_herm : (hadQR : Matrix (Full n m L) (Full n m L) ℂ)ᴴ = hadQR := by
  ext F F'
  rw [Matrix.conjTranspose_apply]
  unfold hadQR
  simp only [Matrix.of_apply]
  by_cases h : F.1 = F'.1 ∧ F.2.2 = F'.2.2
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h, star_prod]
    apply Finset.prod_congr rfl; intro l _
    unfold hadamardN
    rw [star_div₀, star_sgn, star_sqrt2_pow, sgn_comm]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

lemma aggDiag_herm (w : ℝ) : (aggDiag (n := n) (m := m) (L := L) w)ᴴ = aggDiag w := by
  unfold aggDiag
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext F
  simp only [Pi.star_apply, star_pow, star_neg, star_one]

lemma aggDiag_sq (w : ℝ) : (aggDiag (n := n) (m := m) (L := L) w) * aggDiag w = 1 := by
  unfold aggDiag
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext F
  rw [← pow_add, ← two_mul, pow_mul]; simp

lemma aggU_herm (w : ℝ) : (aggU (n := n) (m := m) (L := L) w)ᴴ = aggU w := by
  unfold aggU
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hadQR_herm, aggDiag_herm, Matrix.mul_assoc]

lemma aggU_unitary (w : ℝ) : (aggU (n := n) (m := m) (L := L) w)ᴴ * aggU w = 1 := by
  rw [aggU_herm]
  unfold aggU
  calc hadQR * aggDiag w * hadQR * (hadQR * aggDiag w * hadQR)
      = hadQR * aggDiag w * (hadQR * hadQR) * aggDiag w * hadQR := by
        simp only [Matrix.mul_assoc]
    _ = hadQR * (aggDiag w * aggDiag w) * hadQR := by
        rw [hadQR_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [aggDiag_sq, Matrix.mul_one, hadQR_sq]

/-! ### The encoding is an isometry -/

lemma isom_of_form {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (E : Matrix (α × β) β ℂ) (P : β → α → ℂ)
    (hE : ∀ q x'' x, E (q, x'') x = if x'' = x then P x q else 0)
    (hP : ∀ x, ∑ q, ‖P x q‖ ^ 2 = 1) : Eᴴ * E = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, hE]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · by_cases hx : x = x'
    · subst hx
      simp only [if_true, Matrix.one_apply_eq]
      have h2 : ((∑ q, ‖P x q‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hP x]; simp
      rw [← h2]; push_cast
      apply Finset.sum_congr rfl; intro q _
      rw [Complex.star_def, Complex.conj_mul']
    · rw [Matrix.one_apply_ne hx]
      apply Finset.sum_eq_zero; intro q _
      simp [hx]
  · intro b _ hb
    apply Finset.sum_eq_zero; intro q _
    simp [hb]
  · simp

lemma sum_pow_prod {α : Type} [Fintype α] (g : α → ℝ) :
    ∑ q : Fin L → α, ∏ l, g (q l) = (∑ a, g a) ^ L := by
  rw [← Fintype.prod_sum (fun (_ : Fin L) (a : α) => g a), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma encIV_isom (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) : (encIV Θs L)ᴴ * encIV Θs L = 1 := by
  apply isom_of_form (encIV Θs L) (fun x q => ∏ l, queryState Θs x (q l))
  · intro q x'' x; rfl
  · intro x
    simp only [norm_prod, ← Finset.prod_pow]
    rw [sum_pow_prod (fun z => ‖queryState Θs x z‖ ^ 2)]
    have : ∑ z, ‖queryState Θs x z‖ ^ 2 = 1 := by
      unfold queryState
      rw [← hΘ]
      exact Fintype.sum_equiv (xorEquiv x) _ _ (fun z => rfl)
    rw [this, one_pow]

lemma encRV_isom : (encRV m L)ᴴ * encRV m L = 1 := by
  apply isom_of_form (encRV m L) (fun _ q => ∏ l, plusState m (q l))
  · intro q x'' x; rfl
  · intro x
    simp only [norm_prod, ← Finset.prod_pow, norm_plus_sq]
    rw [sum_pow_prod (fun _ => (1 / 2 : ℝ) ^ m), sum_plus, one_pow]

lemma encV_kron (Θs : Bits n → ℂ) : encV (m := m) Θs L = encIV Θs L ⊗ₖ encRV m L := by
  ext F xy; rfl

lemma encV_isom (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) : (encV (m := m) Θs L)ᴴ * encV (m := m) Θs L = 1 := by
  rw [encV_kron, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, encIV_isom Θs hΘ,
    encRV_isom, Matrix.one_kronecker_one]

/-! ### Entries of the actual and reference isometries -/



end W94
namespace W94

variable {n : ℕ}

/-! ### The sequential recovery is a channel -/

lemma proj_idem {α : Type} [Fintype α] (v : α → ℂ) (hv : nsq v = 1) : proj v * proj v = proj v := by
  ext i j
  simp only [proj, Matrix.mul_apply]
  have : ∑ k, v i * star (v k) * (v k * star (v j)) = v i * star (v j) * ((nsq v : ℝ) : ℂ) := by
    rw [← ip_self]; unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [this, hv]; simp

lemma zStr_unitary {k : ℕ} (e : Bits k) : (zStr e)ᴴ * zStr e = 1 :=
  diag_unitary _ fun z => star_sgn_mul _ _

lemma testProj_herm (Θs : Bits n → ℂ) (e : Bits n) : (testProj Θs e)ᴴ = testProj Θs e :=
  (proj_herm _).eq

lemma testProj_idem (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (e : Bits n) :
    testProj Θs e * testProj Θs e = testProj Θs e := by
  unfold testProj
  apply proj_idem
  rw [nsq_isom _ (zStr_unitary e)]
  exact hΘ

lemma rejProd_succ' (Θ : Bits n → ℂ) (ord : List (Bits n)) (k : ℕ) (hk : k < ord.length) :
    rejProd Θ (ord.take (k + 1)) = (1 - testProj Θ ord[k]) * rejProd Θ (ord.take k) := by
  unfold rejProd
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]

lemma measOp_complete (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (ord : List (Bits n)) :
    ∑ o : Option (Fin ord.length), (measOp Θs ord o)ᴴ * measOp Θs ord o = 1 := by
  have hstep : ∀ k (hk : k < ord.length),
      (rejProd Θs (ord.take k))ᴴ * testProj Θs ord[k] * rejProd Θs (ord.take k) =
        (rejProd Θs (ord.take k))ᴴ * rejProd Θs (ord.take k) -
          (rejProd Θs (ord.take (k + 1)))ᴴ * rejProd Θs (ord.take (k + 1)) := by
    intro k hk
    rw [rejProd_succ' Θs ord k hk]
    set R := rejProd Θs (ord.take k)
    set P := testProj Θs ord[k]
    have hPh : Pᴴ = P := testProj_herm Θs _
    have hP : P * P = P := testProj_idem Θs hΘ _
    have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, sub_mul, mul_sub, mul_sub,
        one_mul, mul_one, one_mul, hP]
      abel
    rw [Matrix.conjTranspose_mul]
    calc Rᴴ * P * R = Rᴴ * R - Rᴴ * (1 - P) * R := by noncomm_ring
      _ = Rᴴ * R - Rᴴ * ((1 - P)ᴴ * (1 - P)) * R := by rw [h1]
      _ = Rᴴ * R - Rᴴ * (1 - P)ᴴ * ((1 - P) * R) := by simp only [Matrix.mul_assoc]
  rw [Fintype.sum_option]
  have h1 : ∀ k : Fin ord.length, (measOp Θs ord (some k))ᴴ * measOp Θs ord (some k) =
      (rejProd Θs (ord.take k.val))ᴴ * rejProd Θs (ord.take k.val) -
        (rejProd Θs (ord.take (k.val + 1)))ᴴ * rejProd Θs (ord.take (k.val + 1)) := by
    intro k
    rw [← hstep k.val k.isLt]
    simp only [measOp, List.get_eq_getElem, Matrix.conjTranspose_mul, testProj_herm]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (testProj Θs ord[k.val]),
      testProj_idem Θs hΘ, ← Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  rw [Fin.sum_univ_eq_sum_range (fun k => (rejProd Θs (ord.take k))ᴴ * rejProd Θs (ord.take k) -
    (rejProd Θs (ord.take (k + 1)))ᴴ * rejProd Θs (ord.take (k + 1))) ord.length]
  rw [Finset.sum_range_sub']
  simp only [measOp, List.take_length, List.take_zero]
  simp [rejProd]

/-- The encoding CNOT network as a permutation. -/
def encEquiv (n L : ℕ) : (QI n L × Bits n) ≃ (QI n L × Bits n) where
  toFun qx := (fun l => xorB (qx.1 l) qx.2, qx.2)
  invFun qx := (fun l => xorB (qx.1 l) qx.2, qx.2)
  left_inv qx := by
    rcases qx with ⟨q, x⟩
    simp only [Prod.mk.injEq, and_true]
    funext l; exact xorB_xorB (q l) x
  right_inv qx := by
    rcases qx with ⟨q, x⟩
    simp only [Prod.mk.injEq, and_true]
    funext l; exact xorB_xorB (q l) x

lemma uEncAll_eq (L : ℕ) : uEncAll n L = permMat (encEquiv n L) := by
  ext qx' qx
  simp only [uEncAll, permMat, Matrix.of_apply, encEquiv, Equiv.coe_fn_mk]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    rcases qx' with ⟨q', x'⟩
    simp only [Prod.mk.injEq]
    exact ⟨funext h2, h1⟩
  · intro h
    rw [h]
    exact ⟨rfl, fun l => rfl⟩

lemma uEncAll_unitary (L : ℕ) : (uEncAll n L)ᴴᴴ * (uEncAll n L)ᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose, uEncAll_eq]
  exact mul_eq_one_comm.mp (permMat_isom _)

lemma kc_kron_one {α β R : Type} [Fintype α] [Fintype β] [Fintype R] [DecidableEq α]
    [DecidableEq R] {ι : Type} [Fintype ι] (A : ι → Matrix β α ℂ) (hA : KComplete A) :
    KComplete (fun i => A i ⊗ₖ (1 : Matrix R R ℂ)) := by
  unfold KComplete at *
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  ext ⟨x, c⟩ ⟨y, d⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, hA]
  by_cases hxy : x = y <;> by_cases hcd : c = d <;> simp [Matrix.one_apply, hxy, hcd]

lemma kc_conj {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (V : ι → Matrix γ γ ℂ) (A : ι → Matrix γ β ℂ) (W : Matrix β α ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) (hA : KComplete A) (hW : Wᴴ * W = 1) :
    KComplete (fun i => V i * A i * W) := by
  unfold KComplete at *
  have h1 : ∀ i, (V i * A i * W)ᴴ * (V i * A i * W) = Wᴴ * ((A i)ᴴ * A i) * W := by
    intro i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V i)ᴴ (V i), hV i, Matrix.one_mul]
  simp_rw [h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA, Matrix.mul_one, hW]

lemma isChannel_seqRec (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (ord : List (Bits n)) (L : ℕ) :
    IsChannel (seqRec Θs ord L) := by
  unfold seqRec
  refine isChannel_comp' isChannel_ptraceLeft (isChannel_of _ ?_)
  have hpi : KComplete (fun o : Fin L → Option (Fin ord.length) =>
      piMat (fun l => measOp Θs ord (o l))) :=
    kc_pi (fun _ : Fin L => measOp Θs ord) (fun _ => measOp_complete Θs hΘ ord)
  have hA := kc_kron_one (R := Bits n) _ hpi
  have hU := uEncAll_unitary (n := n) L
  have hV : ∀ o : Fin L → Option (Fin ord.length),
      ((1 : Matrix (QI n L) (QI n L) ℂ) ⊗ₖ zStr (xorAll fun l => accepted ord (o l)))ᴴ *
        ((1 : Matrix (QI n L) (QI n L) ℂ) ⊗ₖ zStr (xorAll fun l => accepted ord (o l))) = 1 := by
    intro o
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, zStr_unitary, Matrix.one_kronecker_one]
  exact kc_conj _ _ _ hV hA hU

end W94
namespace W94

theorem repRecKraus_apply' (s : Fin 4) (b : Bool) (blk : Blk) :
    repRecKraus s b blk = if blkFlip s blk = ((b, b), b) then 1 else 0 := by
  rcases blk with ⟨⟨x, y⟩, z⟩
  fin_cases s <;> cases b <;> cases x <;> cases y <;> cases z <;>
    simp [repRecKraus, repV, blkX, blkFlip, Matrix.mul_apply, Fintype.sum_prod_type]

theorem kc_rep : KComplete repRecKraus := by
  unfold KComplete
  ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, repRecKraus_apply', Fin.sum_univ_four,
    Fintype.sum_bool]
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;>
    simp [blkFlip, Matrix.one_apply]

/-- `Rec_rep^{⊗k}` Kraus operators -/
noncomputable def Dk (k : ℕ) (s : Fin k → Fin 4) : Matrix (Bits k) (Fin k → Blk) ℂ :=
  Matrix.of fun y x => ∏ i, repRecKraus (s i) (y i) (x i)

/-- `V^{⊗k}` -/
noncomputable def Vk (k : ℕ) : Matrix (Fin k → Blk) (Bits k) ℂ :=
  Matrix.of fun y x => ∏ i, repV (y i) (x i)

def cw {k : ℕ} (x : Bits k) : Fin k → Blk := fun l => ((x l, x l), x l)

theorem Vk_apply (k : ℕ) (y : Fin k → Blk) (x : Bits k) : Vk k y x = if y = cw x then 1 else 0 := by
  simp only [Vk, Matrix.of_apply, repV]
  rw [Finset.prod_boole]
  simp [funext_iff, cw]

theorem recPow_eq (k : ℕ) : recPow k = krausMap (Dk k) := by
  unfold recPow
  exact piMap_krausMap (fun _ : Fin k => repRecKraus)

theorem encPow_eq (k : ℕ) : encPow k = conjChan (Vk k) := by
  unfold encPow
  rw [show (fun _ : Fin k => conjChan repV) = fun _ => krausMap (fun _ : Unit => repV) from
    funext fun _ => conjChan_eq_krausMap _]
  rw [piMap_krausMap (fun (_ : Fin k) (_ : Unit) => repV), krausMap_unique]
  rfl

theorem mul_Vk_apply {c : Type} (k : ℕ) (Q : Matrix c (Fin k → Blk) ℂ) (z : c) (x : Bits k) :
    (Q * Vk k) z x = Q z (cw x) := by
  simp only [Matrix.mul_apply, Vk_apply, mul_ite, mul_one, mul_zero]
  simp

theorem Vk_isom (k : ℕ) : (Vk k)ᴴ * Vk k = 1 := by
  ext x x'
  rw [mul_Vk_apply]
  simp only [Matrix.conjTranspose_apply, Vk_apply, Matrix.one_apply]
  by_cases h : x = x'
  · subst h; simp
  · have : ¬ cw x' = cw x := by
      intro h'; apply h; funext l; have := congrFun h' l; simp [cw] at this; exact this.symm
    rw [if_neg this, if_neg h, star_zero]


end W94

namespace W94

variable {n m : ℕ}

/-! ### Stage 1 is a contraction in diamond norm -/

lemma isChannel_recPow (k : ℕ) : IsChannel (recPow k) := by
  rw [recPow_eq]; exact isChannel_of _ (kc_pi (fun _ : Fin k => repRecKraus) (fun _ => kc_rep))

lemma isChannel_encPow (k : ℕ) : IsChannel (encPow k) := by
  rw [encPow_eq]; exact isChannel_conj _ (Vk_isom k)



/-! ## Part G: the two-stage protocol is realizable -/

section partG
variable {n m : ℕ}

lemma realizes_stage1 :
    Realizes 1 (fun Λ : Superop (Bits n × Bits m) (Bits n × Bits m) => stage1All n m Λ) := by
  have h := realizes_pre_post
    (realizes_id_tensor ((Fin n → Bool × Bool) × (Fin m → Bool × Bool))
      (realizes_query (O := Bits n × Bits m)))
    (isChannel_comp' (isChannel_reindex (eAll n m))
      (isChannel_tensor (isChannel_encPow n) (isChannel_encPow m)))
    (isChannel_comp' (isChannel_tensor (isChannel_recPow n) (isChannel_recPow m))
      (isChannel_reindex (eAll n m).symm))
  refine realizes_congr ?_ h
  intro Λ _
  simp only [stage1All, LinearMap.comp_assoc]

lemma realizes_layer (L : ℕ) :
    Realizes L (fun Λ : Superop (Bits n × Bits m) (Bits n × Bits m) =>
      layer (L := L) (stage1All n m Λ)) := by
  have h1 := realizes_piMap (realizes_stage1 (n := n) (m := m)) L
  have h2 := realizes_tensor_id (Bits n × Bits m) h1
  have h3 := realizes_pre_post h2 (isChannel_reindex (eBlocks n m L))
    (isChannel_reindex (eBlocks n m L).symm)
  refine realizes_cast (by ring) (realizes_congr ?_ h3)
  intro Λ _
  rfl

lemma zPat_zero' {L : ℕ} : zPat (n := n) (m := m) (L := L) 0 = 1 := by
  rw [zPat_eq, ← Matrix.diagonal_one]
  congr 1; funext F
  simp [dotB]

lemma twoStage_eq (Θs : Bits n → ℂ) (L : ℕ) (w : ℝ) (Rec : Superop (QI n L × Bits n) (Bits n))
    (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    twoStageIid Θs L w Rec Λ = recOD Rec ∘ₗ layer (stage1All n m Λ) ∘ₗ conjChan (aggU w) ∘ₗ
      layer (stage1All n m Λ) ∘ₗ encOD Θs L := by
  unfold twoStageIid stage2
  rw [zPat_zero']
  have h1 : conjChan (1 : Matrix (Full n m L) (Full n m L) ℂ) = idS _ := by
    apply LinearMap.ext; intro X; simp [conjChan_apply]
  rw [h1]
  simp only [LinearMap.id_comp, LinearMap.comp_id]

lemma realizes_twoStage (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ) (w : ℝ)
    (ord : List (Bits n)) :
    Realizes (L + L) (fun Λ : Superop (Bits n × Bits m) (Bits n × Bits m) =>
      twoStageIid Θs L w (seqRec Θs ord L) Λ) := by
  have hl := realizes_layer (n := n) (m := m) L
  have h1 := realizes_pre_post hl (isChannel_conj _ (encV_isom (m := m) (L := L) Θs hΘ))
    (isChannel_conj _ (aggU_unitary (n := n) (m := m) (L := L) w))
  have h2 := realizes_pre_post hl isChannel_idS
    (isChannel_tensor (isChannel_seqRec Θs hΘ ord L)
      (isChannel_ptraceLeft (a := Bits m) (c := QR m L)))
  have h3 := realizes_comp h1 h2
  refine realizes_congr ?_ h3
  intro Λ _
  rw [twoStage_eq]
  simp only [LinearMap.comp_id, LinearMap.comp_assoc]
  rfl

end partG

section partH
variable {O : Type} [Fintype O] [DecidableEq O]

lemma realizes_dummy {S : Type} [Fintype S] [DecidableEq S] [Nonempty O] [Nonempty S] :
    Realizes 1 (fun _ : Superop O O => idS S) := by
  let o0 : O := Classical.arbitrary O
  refine ⟨S, inferInstance, inferInstance, inferInstance,
    reindexChan (Equiv.prodComm S O) ∘ₗ appendRight (proj (ket o0)), ptraceLeft, fun _ => idS _,
    isChannel_comp' (isChannel_reindex _) (isChannel_appendRight o0), isChannel_ptraceLeft,
    fun _ => isChannel_idS, ?_⟩
  intro Λ hΛ
  apply LinearMap.ext; intro X
  show X = ptraceLeft (idS _ (tensorMap Λ (idS S) (idS _
    (reindexChan (Equiv.prodComm S O) (appendRight (proj (ket o0)) X)))))
  rw [LinearMap.id_apply, LinearMap.id_apply, ptraceLeft_tensor_prep, channel_trace hΛ,
    trace_proj_ket, one_smul]

lemma realizes_pad {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    [Nonempty O] [Nonempty S'] {T : ℕ} {F : Superop O O → Superop S S'} (h : Realizes T F) :
    ∀ d : ℕ, Realizes (T + d) F
  | 0 => h
  | d + 1 => by
      have := realizes_comp (T1 := T + d) (T2 := 1) (realizes_pad h d) (realizes_dummy (S := S'))
      exact realizes_congr (fun Λ _ => LinearMap.id_comp _) this

end partH


/-! ## Part I: probabilities and the hybrid bound -/

section partI
variable {O : Type} [Fintype O] [DecidableEq O]

lemma trace_psd_mul_nonneg {a : Type} [Fintype a] [DecidableEq a] (M ρ : Matrix a a ℂ)
    (hM : M.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (M * ρ).trace.re := by
  rw [rho_decomp ρ hρ.1, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg; intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  apply mul_nonneg (hρ.eigenvalues_nonneg i)
  set v := fun x => (hρ.1.eigenvectorUnitary : Matrix a a ℂ) x i
  have h := hM.dotProduct_mulVec_nonneg v
  have heq : (M * proj v).trace = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, proj, dotProduct,
      Matrix.mulVec, Pi.star_apply]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [heq]
  exact (Complex.nonneg_iff.mp h).1

lemma stateAt_density {Y : Type} [Fintype Y] {T : ℕ} (B : QueryAlg O Y T) {Φ : Superop O O}
    (hΦ : IsChannel Φ) (t : ℕ) : IsDensity (B.stateAt Φ t) := by
  induction t with
  | zero => exact density_channel (isChannel_uAt B.U 0) B.init_density
  | succ t ih =>
    exact density_channel (isChannel_uAt B.U (t + 1))
      (density_channel (isChannel_tensor hΦ isChannel_idS) ih)

lemma outProb_nonneg {Y : Type} [Fintype Y] {T : ℕ} (B : QueryAlg O Y T) {Φ : Superop O O}
    (hΦ : IsChannel Φ) (y : Y) : 0 ≤ B.outProb Φ y :=
  trace_psd_mul_nonneg _ _ (B.meas_psd y) (stateAt_density B hΦ T).1

lemma outProb_sum {Y : Type} [Fintype Y] {T : ℕ} (B : QueryAlg O Y T) {Φ : Superop O O}
    (hΦ : IsChannel Φ) : ∑ y, B.outProb Φ y = 1 := by
  unfold QueryAlg.outProb
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, B.meas_sum, Matrix.one_mul,
    (stateAt_density B hΦ T).2]
  simp

lemma realizes_isChannel {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    {T : ℕ} {F : Superop O O → Superop S S'} (h : Realizes T F) {Λ : Superop O O}
    (hΛ : IsChannel Λ) : IsChannel (F Λ) := by
  obtain ⟨E, iE, dE, hE, In, Out, Vs, hIn, hOut, hV, hF⟩ := h
  rw [hF Λ hΛ]
  refine isChannel_comp' hOut (isChannel_comp' ?_ hIn)
  have : ∀ t, IsChannel (runChain Vs (tensorMap Λ (idS E)) t) := by
    intro t
    induction t with
    | zero => exact hV 0
    | succ t ih =>
      exact isChannel_comp' (hV _) (isChannel_comp' (isChannel_tensor hΛ isChannel_idS) ih)
  exact this T

lemma subset_sum_diff {Y : Type} [Fintype Y] (p q : Y → ℝ) (hp : ∑ y, p y = 1)
    (hq : ∑ y, q y = 1) (S : Y → Prop) :
    (∑ y, if S y then q y else 0) - (∑ y, if S y then p y else 0) ≤
      (1 / 2) * ∑ y, |p y - q y| := by
  have h1 : ∀ y, (if S y then q y - p y else p y - q y) ≤ |p y - q y| := by
    intro y; split_ifs
    · rw [abs_sub_comm]; exact le_abs_self _
    · exact le_abs_self _
  have h2 : (∑ y, if S y then q y - p y else p y - q y) =
      ∑ y, (2 * ((if S y then q y else 0) - (if S y then p y else 0)) - (q y - p y)) := by
    apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hp, hq] at h2
  have h3 := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => h1 y)
  linarith

lemma nonempty_W {Y : Type} [Fintype Y] {T : ℕ} (B : QueryAlg O Y T) : Nonempty B.W := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h1 := B.init_density.2
  have : B.init.trace = 0 := by simp [Matrix.trace]
  rw [this] at h1; exact zero_ne_one h1

lemma stateAt_chain {Y : Type} [Fintype Y] {T : ℕ} (B : QueryAlg O Y T) (Θ : Superop O O) :
    B.stateAt Θ T = chainChan (fun t : Fin (T + 1) => conjChan (uAt B.U t))
      (fun _ : Fin T => tensorMap Θ (idS B.W)) B.init := by
  rw [stateAt_eq_runChain]
  have : ∀ t, t ≤ T → chainAux (fun t : Fin (T + 1) => conjChan (uAt B.U t))
      (fun _ : Fin T => tensorMap Θ (idS B.W)) t =
        runChain (fun t => conjChan (uAt B.U t)) (tensorMap Θ (idS B.W)) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      show (if h : t + 1 < T + 1 then conjChan (uAt B.U (⟨t + 1, h⟩ : Fin (T + 1))) else idS _) ∘ₗ
        (if h : t < T then tensorMap Θ (idS B.W) else idS _) ∘ₗ chainAux _ _ t = _
      rw [dif_pos (by omega), dif_pos (by omega), ih (by omega)]
      rfl
  unfold chainChan
  rw [this T le_rfl]

lemma hybrid_bound {Y : Type} [Fintype Y] {T : ℕ} (B : QueryAlg O Y T) (Φ Ψ : Superop O O)
    (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) (ε : ℝ) (hε : dnorm (Φ - Ψ) ≤ ε) (S : Y → Prop) :
    (∑ y, if S y then B.outProb Ψ y else 0) - (∑ y, if S y then B.outProb Φ y else 0) ≤
      T * ε := by
  have := nonempty_W B
  obtain ⟨-, -, -, -, -, -, l7⟩ := lemma_1
  have hd : dnorm (tensorMap Φ (idS B.W) - tensorMap Ψ (idS B.W)) ≤ ε := by
    rw [l7 Φ Ψ B.W hΦ hΨ]; exact hε
  obtain ⟨-, h3⟩ := lemma_3 (fun t : Fin (T + 1) => conjChan (uAt B.U t))
    (fun _ : Fin T => tensorMap Φ (idS B.W)) (fun _ : Fin T => tensorMap Ψ (idS B.W))
    (fun _ => ε) B.init (fun t => isChannel_uAt B.U t)
    (fun _ => isChannel_tensor hΦ isChannel_idS) (fun _ => isChannel_tensor hΨ isChannel_idS)
    B.init_density (fun _ => hd)
  have h4 := h3 Y B.meas B.meas_psd B.meas_sum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 := subset_sum_diff (fun y => B.outProb Φ y) (fun y => B.outProb Ψ y)
    (outProb_sum B hΦ) (outProb_sum B hΨ) S
  simp only [QueryAlg.outProb, stateAt_chain] at h5 ⊢
  linarith

end partI

end W94

namespace W94C2
noncomputable def odSg (b : Bool) : ℝ := if b then -1 else 1

noncomputable def odPsi {n : ℕ} (T : Finset (Fin n)) (z : Bits n) : ℝ :=
  ∏ i, if i ∈ T then odSg (z i) else 1

noncomputable def odSupp {n : ℕ} (a : Bits n) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true

lemma odPsi_mul {n : ℕ} (T U : Finset (Fin n)) (z : Bits n) :
    odPsi T z * odPsi U z = odPsi (symmDiff T U) z := by
  unfold odPsi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;> simp [Finset.mem_symmDiff, hT, hU, odSg]
  split_ifs <;> norm_num

lemma odSum_psi {n : ℕ} (T : Finset (Fin n)) :
    ∑ z : Bits n, odPsi T z = if T = ∅ then (2 : ℝ) ^ n else 0 := by
  unfold odPsi
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i b => if i ∈ T then odSg b else (1 : ℝ))).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, odSg]

lemma odChi_eq {n : ℕ} (a z : Bits n) : (-1 : ℝ) ^ dotB a z = odPsi (odSupp a) z := by
  unfold dotB odPsi odSupp
  have : ∀ i : Fin n, (if i ∈ Finset.univ.filter (fun i => a i = true) then odSg (z i) else 1)
      = if (a i && z i) = true then (-1 : ℝ) else 1 := by
    intro i
    cases h1 : a i <;> cases h2 : z i <;> simp [odSg, h1, h2]
  simp_rw [this]
  rw [Finset.prod_ite]
  simp

lemma odSupp_inj {n : ℕ} (a b : Bits n) : odSupp a = odSupp b ↔ a = b := by
  constructor
  · intro h
    funext i
    have := Finset.ext_iff.mp h i
    simp only [odSupp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h; rw [h]

lemma odSupp_card {n : ℕ} (a : Bits n) : (odSupp a).card = weight a := rfl

lemma odSupp_empty {n : ℕ} (a : Bits n) (h : 0 < weight a) : odSupp a ≠ ∅ := by
  intro h'
  rw [← odSupp_card, h'] at h
  simp at h

lemma odChi_symm {n : ℕ} (a z : Bits n) : (-1 : ℝ) ^ dotB a z = (-1 : ℝ) ^ dotB z a := by
  unfold dotB
  congr 2
  ext i
  simp [Bool.and_comm]

lemma odCard_weight {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have hc := Finset.card_powersetCard j (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [← hc]
  apply Finset.card_nbij' (fun a => odSupp a) (fun s i => decide (i ∈ s))
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    simp [Finset.mem_powersetCard, odSupp_card, ha]
  · intro s hs
    have hs' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)
    have hf : (Finset.univ.filter fun i => decide (i ∈ s) = true) = s := by ext i; simp
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    unfold weight
    rw [hf]; exact hs'.2
  · intro a ha
    funext i
    simp [odSupp]
  · intro s hs
    ext i
    simp [odSupp]

lemma odCard_le {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a ≤ k).card = Mr n k := by
  unfold Mr
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Bits n => weight a)
    (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [← odCard_weight (n := n) j]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    omega
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
end W94C2

namespace W94C2

lemma Mr_pos (n k : ℕ) : 0 < (Mr n k : ℝ) := by
  norm_cast; unfold Mr
  apply Finset.sum_pos'
  · intro i _; exact Nat.zero_le _
  · exact ⟨0, by simp, by simp⟩

noncomputable def NN (n r : ℕ) (z : Bits n) : ℝ :=
  ∑ a : Bits n, if 2 * r < weight a then (-1 : ℝ) ^ dotB a z else 0

noncomputable def dd (n r : ℕ) (z : Bits n) : ℝ := (1 + ((Mr n (2 * r) : ℝ))⁻¹ * NN n r z) / 2 ^ n

lemma c2Seed_eq (n r : ℕ) (z : Bits n) : c2Seed n r z = ((Real.sqrt (dd n r z) : ℝ) : ℂ) := rfl

lemma NN_low (n r : ℕ) (z : Bits n) : -(Mr n (2 * r) : ℝ) ≤ NN n r z := by
  have h1 : NN n r z = (∑ a : Bits n, (-1 : ℝ) ^ dotB a z) -
      ∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0 := by
    unfold NN
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 2 * r < weight a
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have h2 : 0 ≤ ∑ a : Bits n, (-1 : ℝ) ^ dotB a z := by
    simp_rw [odChi_symm _ z, odChi_eq, odSum_psi]
    split_ifs <;> positivity
  have h3 : (∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0) ≤ Mr n (2 * r) := by
    calc (∑ a : Bits n, if weight a ≤ 2 * r then (-1 : ℝ) ^ dotB a z else 0)
        ≤ ∑ a : Bits n, if weight a ≤ 2 * r then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro a _
          split_ifs
          · rcases neg_one_pow_eq_or ℝ (dotB a z) with h | h <;> rw [h] <;> norm_num
          · exact le_refl _
      _ = Mr n (2 * r) := by
          rw [Finset.sum_boole, odCard_le]
  linarith

lemma dd_nonneg (n r : ℕ) (z : Bits n) : 0 ≤ dd n r z := by
  unfold dd
  apply div_nonneg _ (by positivity)
  have := NN_low n r z
  have hM := Mr_pos n (2 * r)
  have h4 : ((Mr n (2 * r) : ℝ))⁻¹ * NN n r z ≥ ((Mr n (2 * r) : ℝ))⁻¹ * (-(Mr n (2 * r) : ℝ)) :=
    mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hM.le)
  rw [mul_neg, inv_mul_cancel₀ hM.ne'] at h4
  linarith

lemma odSupp_eq_empty (n : ℕ) (c : Bits n) : odSupp c = ∅ ↔ c = zeroB n := by
  constructor
  · intro h
    funext i
    have : i ∉ odSupp c := by rw [h]; exact Finset.notMem_empty i
    simp [odSupp] at this
    simp [zeroB, this]
  · rintro rfl
    ext i; simp [odSupp, zeroB]

lemma sum_chi (n : ℕ) (c : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB c z = if c = zeroB n then (2 : ℝ) ^ n else 0 := by
  simp_rw [odChi_eq, odSum_psi]
  by_cases h : c = zeroB n
  · rw [if_pos ((odSupp_eq_empty n c).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((odSupp_eq_empty n c).mp h')), if_neg h]

lemma sum_chi_NN (n r : ℕ) (c : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * NN n r z = if 2 * r < weight c then (2 : ℝ) ^ n else 0 := by
  unfold NN
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : Bits n, (∑ z : Bits n, (-1 : ℝ) ^ dotB c z *
      (if 2 * r < weight a then (-1 : ℝ) ^ dotB a z else 0)) =
        if a = c ∧ 2 * r < weight c then 2 ^ n else 0 := by
    intro a
    by_cases h : 2 * r < weight a
    · simp only [h, if_true]
      simp_rw [odChi_eq, odPsi_mul, odSum_psi]
      by_cases hae : a = c
      · subst hae; simp [h]
      · rw [if_neg (show ¬ (a = c ∧ 2 * r < weight c) from fun h' => hae h'.1), if_neg]
        intro h'
        rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h'
        exact hae ((odSupp_inj _ _).mp h').symm
    · have : ¬ (a = c ∧ 2 * r < weight c) := by rintro ⟨rfl, h'⟩; exact h h'
      simp [h, this]
  simp_rw [this]
  by_cases hc : 2 * r < weight c
  · simp [hc]
  · simp [hc]

lemma sum_chi_dd (n r : ℕ) (c : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * dd n r z =
      (if c = zeroB n then 1 else 0) + (if 2 * r < weight c then ((Mr n (2 * r) : ℝ))⁻¹ else 0) := by
  have e : ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * dd n r z =
      (∑ z : Bits n, (-1 : ℝ) ^ dotB c z + ((Mr n (2 * r) : ℝ))⁻¹ *
        ∑ z : Bits n, (-1 : ℝ) ^ dotB c z * NN n r z) / 2 ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp only [dd]; ring
  rw [e, sum_chi, sum_chi_NN]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [add_div, mul_div_assoc]
  congr 1
  · split_ifs <;> simp [h2]
  · split_ifs <;> simp [h2]

lemma ip_c2 (n r : ℕ) (c : Bits n) :
    ip (c2Seed n r) (zStr c *ᵥ c2Seed n r) =
      (((if c = zeroB n then 1 else 0) +
        (if 2 * r < weight c then ((Mr n (2 * r) : ℝ))⁻¹ else 0) : ℝ) : ℂ) := by
  have hterm : ∀ z, star (c2Seed n r z) * (zStr c *ᵥ c2Seed n r) z
      = (((-1 : ℝ) ^ dotB c z * dd n r z : ℝ) : ℂ) := by
    intro z
    rw [zStr, Matrix.mulVec_diagonal, c2Seed_eq]
    simp only [sgn, Complex.star_def, Complex.conj_ofReal]
    push_cast
    have : ((Real.sqrt (dd n r z) : ℝ) : ℂ) * ((Real.sqrt (dd n r z) : ℝ) : ℂ) =
        ((dd n r z : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dd_nonneg n r z)]
    linear_combination ((-1 : ℂ) ^ dotB c z) * this
  unfold ip
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, sum_chi_dd]

end W94C2

namespace W94C2

lemma norm_c2_sq (n r : ℕ) (z : Bits n) : ‖c2Seed n r z‖ ^ 2 = dd n r z := by
  rw [c2Seed_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (dd_nonneg n r z)]

lemma c2_unit (n r : ℕ) : IsUnitVec (c2Seed n r) := by
  unfold IsUnitVec
  simp_rw [norm_c2_sq]
  have h := sum_chi_dd n r (zeroB n)
  have hw : ¬ 2 * r < weight (zeroB n) := by simp [weight, zeroB]
  simp only [if_true, hw, if_false, add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl; intro z _
  simp [dotB, zeroB]

end W94C2

namespace W94B

lemma H2_cont : Continuous H2 := by
  unfold H2; exact Real.binEntropy_continuous.div_const _

lemma H2_zero : H2 0 = 0 := by unfold H2; simp

lemma H2_nonneg (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ H2 α := by
  unfold H2
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_pos (by norm_num)).le

lemma H2_pos (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : 0 < H2 x :=
  div_pos (Real.binEntropy_pos h0 h1) (Real.log_pos (by norm_num))

lemma H2_half : H2 (1 / 2) = 1 := by
  unfold H2
  rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- Generic: the supremum of `{α ∈ (0, a] : g α ≤ γ}` for a continuous `g` with `g 0 = 0 < γ`
is a positive element of the set. -/
lemma sup_props (g : ℝ → ℝ) (hg : Continuous g) (hg0 : g 0 = 0) (γ : ℝ) (hγ : 0 < γ) (a : ℝ)
    (ha : 0 < a) (S : Set ℝ) (hS : S = {α : ℝ | α ∈ Set.Ioc 0 a ∧ g α ≤ γ}) :
    0 < sSup S ∧ sSup S ≤ a ∧ g (sSup S) ≤ γ := by
  -- nonempty: small α
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), g y < γ := hg.continuousAt.eventually (gt_mem_nhds (by rw [hg0]; exact hγ))
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp hev
  set y := min (ε / 2) a with hy
  have hy0 : 0 < y := lt_min (by linarith) ha
  have hyS : y ∈ S := by
    rw [hS]
    refine ⟨⟨hy0, min_le_right _ _⟩, (hε ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hne : S.Nonempty := ⟨y, hyS⟩
  have hbdd : BddAbove S := ⟨a, fun x hx => by rw [hS] at hx; exact hx.1.2⟩
  have hpos : 0 < sSup S := lt_of_lt_of_le hy0 (le_csSup hbdd hyS)
  have hle : sSup S ≤ a := csSup_le hne (fun x hx => by rw [hS] at hx; exact hx.1.2)
  have hcl : IsClosed {x : ℝ | g x ≤ γ} := isClosed_le hg continuous_const
  have hsub : S ⊆ {x : ℝ | g x ≤ γ} := fun x hx => by rw [hS] at hx; exact hx.2
  have hmem := closure_minimal hsub hcl (csSup_mem_closure hne hbdd)
  exact ⟨hpos, hle, hmem⟩

lemma alpha3_props (γ : ℝ) (hγ0 : 0 < γ) :
    0 < alpha3 γ ∧ alpha3 γ ≤ 4 / 25 ∧ H2 (alpha3 γ) + 2 * alpha3 γ ≤ γ := by
  have := sup_props (fun α => H2 α + 2 * α) (H2_cont.add (continuous_const.mul continuous_id))
    (by simp [H2_zero]) γ hγ0 (4 / 25) (by norm_num) _ rfl
  exact this

lemma alpha2_props (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < alpha2 γ ∧ alpha2 γ < 1 / 4 ∧ H2 (2 * alpha2 γ) ≤ γ := by
  -- compare with the set over (0, 1/4]
  set S := {α : ℝ | α ∈ Set.Ioo 0 (1 / 4) ∧ H2 (2 * α) ≤ γ} with hSdef
  set S' := {α : ℝ | α ∈ Set.Ioc 0 (1 / 4) ∧ H2 (2 * α) ≤ γ} with hS'def
  have hSS' : S = S' := by
    ext α
    simp only [hSdef, hS'def, Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
      intro h; rw [h] at h3
      rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, H2_half] at h3
      linarith
  have hp := sup_props (fun α => H2 (2 * α)) (H2_cont.comp (continuous_const.mul continuous_id))
    (by simp [H2_zero]) γ hγ0 (1 / 4) (by norm_num) S' rfl
  have hα2 : alpha2 γ = sSup S' := by
    show sSup S = sSup S'
    rw [hSS']
  rw [hα2]
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, lt_of_le_of_ne h2 ?_, h3⟩
  intro h
  rw [h, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, H2_half] at h3
  linarith

lemma decayRate_nonneg (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ)
    (hν : decayRate ϵ = (ν : EReal)) : 0 ≤ ν := by
  have h : (0 : EReal) ≤ decayRate ϵ := by
    unfold decayRate
    refine Filter.le_limsup_of_frequently_le ?_
    apply Filter.Frequently.of_forall
    intro n
    apply EReal.coe_nonneg.mpr
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.logb_nonneg (by norm_num)
    rw [one_div, one_le_inv₀ (hϵ n).1]
    exact (hϵ n).2.le
  rw [hν] at h
  exact EReal.coe_nonneg.mp h

lemma coef_eq (p : ℝ) (hp : p < 3 / 4) :
    16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 = 48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 := by
  have h1 : (3 - 4 * p) ≠ 0 := by intro h; linarith
  have h2 : (1 - 2 * (2 * p / 3)) ≠ 0 := by intro h; linarith
  field_simp
  ring

lemma xi_one : AdmissibleXi (fun _ => (1 : ℝ)) := by
  refine ⟨fun n => le_refl _, ?_⟩
  simp

end W94B


namespace W94F
open W94 W94C2 W94B

lemma isChannel_depol (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsChannel (depol p) := by
  let a : ℂ := ((Real.sqrt (1 - p) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt (p / 3) : ℝ) : ℂ)
  let K : Fin 4 → Matrix Bool Bool ℂ := ![a • 1, b • pX, b • pY, b • pZ]
  have ha : (a * star a : ℂ) = ((1 - p : ℝ) : ℂ) := by
    simp only [a, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hb : (b * star b : ℂ) = ((p / 3 : ℝ) : ℂ) := by
    simp only [b, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hK : depol p = krausMap K := by
    apply LinearMap.ext; intro X
    ext i j
    simp only [depol, LinearMap.add_apply, LinearMap.smul_apply, idS, LinearMap.id_apply,
      conjChan_apply, krausMap_apply, Fin.sum_univ_four, K, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.conjTranspose_one, smul_smul]
    rw [mul_comm (star a) a, mul_comm (star b) b, ha, hb]
    ring
  rw [hK]
  apply isChannel_of
  unfold KComplete
  rw [Fin.sum_univ_four]
  simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [ha, hb]
  ext i j
  cases i <;> cases j <;>
    simp [pX, pY, pZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> ring

lemma isChannel_iidDepol {n m : ℕ} (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bits n → Bits m) :
    IsChannel (iidDepolOracle p f) := by
  unfold iidDepolOracle iidOn
  have hd := isChannel_depol p h0 h1
  obtain ⟨k, K, hK, hdK⟩ := hd
  refine isChannel_comp' (isChannel_tensor ?_ ?_) (isChannel_bool f)
  · rw [hdK, piMap_krausMap (fun _ : Fin n => K)]; exact isChannel_of _ (kc_pi _ (fun _ => hK))
  · rw [hdK, piMap_krausMap (fun _ : Fin m => K)]; exact isChannel_of _ (kc_pi _ (fun _ => hK))

lemma pth_le (γ ν : ℝ) : pth γ ν ≤ 3 / 4 := by
  unfold pth p3th p2th thr
  apply max_le
  · apply Real.sSup_le
    · intro x hx; exact hx.1.2.le
    · norm_num
  · apply Real.sSup_le
    · intro x hx; exact hx.1.2.le
    · norm_num


lemma queryExp_nonneg (TQ : ℕ → ℕ) (hTQ : ∀ n, 1 ≤ TQ n) : 0 ≤ queryExp TQ := by
  unfold queryExp
  refine Filter.le_limsup_of_frequently_le ?_
  apply Filter.Frequently.of_forall
  intro n
  have hpos : ¬ ((TQ n : ℝ) ≤ 0) := by
    have := hTQ n; push_neg; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  unfold elog2
  rw [if_neg hpos, ← EReal.coe_mul]
  apply EReal.coe_nonneg.mpr
  apply mul_nonneg (by positivity)
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast hTQ n

lemma decay_eq (TQ : ℕ → ℕ) (hTQ : ∀ n, 1 ≤ TQ n) (hq : queryExp TQ < ⊤) (δ : ℝ) (hδ : 0 < δ) :
    decayRate (fun n => δ / TQ n) = (((queryExp TQ).toReal : ℝ) : EReal) := by
  have hq0 := queryExp_nonneg TQ hTQ
  have hfin : (((queryExp TQ).toReal : ℝ) : EReal) = queryExp TQ :=
    EReal.coe_toReal hq.ne (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hq0))
  rw [hfin]
  unfold decayRate queryExp
  have hu : ∀ n : ℕ, ((1 / (n : ℝ) : ℝ) : EReal) * elog2 (TQ n) =
      ((Real.logb 2 (TQ n) / n : ℝ) : EReal) := by
    intro n
    have hpos : ¬ ((TQ n : ℝ) ≤ 0) := by
      have := hTQ n; push_neg; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
    unfold elog2; rw [if_neg hpos, ← EReal.coe_mul]; congr 1; ring
  have hv : ∀ n : ℕ, ((Real.logb 2 (1 / (δ / TQ n)) / n : ℝ) : EReal) =
      ((Real.logb 2 (TQ n) / n : ℝ) : EReal) + ((-Real.logb 2 δ / n : ℝ) : EReal) := by
    intro n
    have hT : (TQ n : ℝ) ≠ 0 := by
      have := hTQ n; exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    rw [← EReal.coe_add]; congr 1
    rw [one_div_div, Real.logb_div hT hδ.ne']; ring
  simp only [hu, hv]
  set u : ℕ → EReal := fun n => ((Real.logb 2 (TQ n) / n : ℝ) : EReal)
  set v : ℕ → EReal := fun n => ((-Real.logb 2 δ / n : ℝ) : EReal)
  have hvt : Tendsto v atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (-Real.logb 2 δ / n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 := EReal.tendsto_coe.mpr h1
    simpa using h2
  have hls : limsup v atTop = 0 := hvt.limsup_eq
  have hli : liminf v atTop = 0 := hvt.liminf_eq
  show limsup (u + v) atTop = limsup u atTop
  apply le_antisymm
  · calc limsup (u + v) atTop ≤ limsup u atTop + limsup v atTop :=
          EReal.limsup_add_le (Or.inr (by rw [hls]; simp)) (Or.inr (by rw [hls]; simp))
      _ = limsup u atTop := by rw [hls, add_zero]
  · calc limsup u atTop = limsup u atTop + liminf v atTop := by rw [hli, add_zero]
      _ ≤ limsup (u + v) atTop := EReal.le_limsup_add

lemma exists_admissible (n r : ℕ) : ∃ ord : List (Bits n), AdmissibleOrder n r ord := by
  let l := (Finset.univ.filter fun e : Bits n => weight e ≤ r).toList
  let le : Bits n → Bits n → Bool := fun a b => decide (weight a ≤ weight b)
  refine ⟨l.mergeSort le, ?_, ?_, ?_⟩
  · exact (List.mergeSort_perm l le).symm.nodup_iff.mp (Finset.nodup_toList _)
  · intro e
    rw [List.mem_mergeSort]
    simp [l]
  · have h := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; omega)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) l
    exact h.imp (fun hab => by simpa [le] using hab)

end W94F

namespace W94F
open W94 W94C2 W94B

theorem step {n mm : ℕ} {Y : Type} [Fintype Y] {TQ : ℕ}
    (alg : QueryAlg (Bits n × Bits mm) Y TQ) (X : Set (Bits n → Bits mm))
    (R : (Bits n → Bits mm) → Y → Prop) (psQ : ℝ)
    (halg : alg.Solves (fun f => boolOracle f) X R psQ) (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs)
    (ord : List (Bits n)) (p ε δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hTε : TQ * ε ≤ δ)
    (hdist : ∀ f : Bits n → Bits mm,
      dnorm (iidDistilled Θs ord p ε (iidDepolOracle p f) - boolOracle f) ≤ ε)
    (c : ℕ) (hc : 2 * Liid p (matchedPower Θs) mm ε ≤ 2 * c) :
    ∃ B : QueryAlg (Bits n × Bits mm) Y (2 * TQ * c),
      B.Solves (fun f => iidDepolOracle p f) X R (psQ - δ) := by
  set Lq := Liid p (matchedPower Θs) mm ε with hLq
  have hR : Realizes (Lq + Lq) (fun Λ : Superop (Bits n × Bits mm) (Bits n × Bits mm) =>
      iidDistilled Θs ord p ε Λ) :=
    realizes_congr (fun Λ _ => rfl) (realizes_twoStage Θs hΘ Lq (matchedPower Θs * Lq / 2) ord)
  have hR' : Realizes (2 * c) (fun Λ : Superop (Bits n × Bits mm) (Bits n × Bits mm) =>
      iidDistilled Θs ord p ε Λ) :=
    realizes_cast (by omega) (realizes_pad hR (2 * c - (Lq + Lq)))
  obtain ⟨B, hB⟩ := simulate alg hR'
  have hT : TQ * (2 * c) = 2 * TQ * c := by ring
  rw [← hT]
  refine ⟨B, ?_⟩
  intro f hf
  have hΛ : IsChannel (iidDepolOracle p f) := isChannel_iidDepol p hp0 hp1 f
  have hD : IsChannel (iidDistilled Θs ord p ε (iidDepolOracle p f)) :=
    realizes_isChannel hR hΛ
  have h1 := halg f hf
  have h2 := hybrid_bound alg (iidDistilled Θs ord p ε (iidDepolOracle p f)) (boolOracle f) hD
    (isChannel_bool f) ε (hdist f) (R f)
  show psQ - δ ≤ ∑ y, if R f y then B.outProb (iidDepolOracle p f) y else 0
  simp only [hB _ hΛ]
  simp only at h1
  linarith

end W94F




namespace W94L
open W94 W94F W94C2 W94B

/-- The rank-one operator `|u⟩⟨v|`. -/
noncomputable def outer {S : Type} (u v : S → ℂ) : Matrix S S ℂ := Matrix.of fun r c => u r * star (v c)

lemma kraus_outer_proj {S ι : Type} [Fintype S] [Fintype ι] [DecidableEq ι] (u b : ι → S → ℂ)
    (hb : ∀ i j, ip (b i) (b j) = if i = j then 1 else 0) (j : ι) :
    krausMap (fun i => outer (u i) (b i)) (proj (b j)) = proj (u j) := by
  ext r c
  simp only [krausMap_apply, Matrix.sum_apply, Matrix.mul_apply, outer, proj, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  have h1 : ∀ i, (∑ k, (∑ l, u i r * star (b i l) * (b j l * star (b j k))) *
      star (u i c * star (b i k))) = u i r * star (u i c) * (ip (b i) (b j) * star (ip (b i) (b j))) := by
    intro i
    simp only [ip, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    ring
  simp only [h1, hb]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

lemma kraus_outer_complete {S : Type} [Fintype S] [DecidableEq S] (u b : S → S → ℂ)
    (hb : ∀ i j, ip (b i) (b j) = if i = j then 1 else 0) (hu : ∀ i, ip (u i) (u i) = 1) :
    ∑ i, (outer (u i) (b i))ᴴ * outer (u i) (b i) = 1 := by
  let B : Matrix S S ℂ := Matrix.of fun r i => b i r
  have hB : Bᴴ * B = 1 := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have := hb i j
    simp only [ip] at this
    rw [this]
  have hB' : B * Bᴴ = 1 := mul_eq_one_comm.mp hB
  ext r c
  have := congrFun (congrFun hB' r) c
  simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at this
  rw [← this, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  simp only [outer, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    star_star]
  have h2 := hu i
  simp only [ip] at h2
  have h3 : ∀ k, star (u i k) * b i r * (u i k * star (b i c)) =
      b i r * star (b i c) * (star (u i k) * u i k) := by intro k; ring
  simp only [h3, ← Finset.mul_sum, h2, mul_one]

variable {n m : ℕ}

/-- Column `y` of `H^{⊗m}`. -/
noncomputable def hv (y : Bits m) : Bits m → ℂ := fun w => hadamardN m w y

noncomputable def phiO (a : Bits n) (y : Bits m) : Bits n × Bits m → ℂ :=
  fun xw => ket a xw.1 * hv y xw.2

noncomputable def phi (a : Bits n) (y : Bits m) (h : Bits n → Bits m) :
    (Bits n × Bits m) × (Bits n → Bits m) → ℂ :=
  fun p => phiO a y p.1 * ket h p.2

lemma star_had (w y : Bits m) : star (hadamardN m w y) = hadamardN m y w := by
  simp only [hadamardN, star_div₀, star_sgn, star_sqrt2_pow]
  rw [sgn_comm]

lemma ip_hv (y y' : Bits m) : ip (hv y) (hv y') = if y = y' then 1 else 0 := by
  unfold ip hv
  simp only [star_had]
  exact had_sq y y'

lemma ip_phi (a a' : Bits n) (y y' : Bits m) (h h' : Bits n → Bits m) :
    ip (phi a y h) (phi a' y' h') = if (a, y) = (a', y') ∧ h = h' then 1 else 0 := by
  unfold ip phi phiO
  simp only [Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_comm]
    rw [Finset.sum_eq_single h]
    · have : ∀ w, star (ket a a) * star (hv y w) * star (ket h h) * (ket a' a * hv y' w * ket h' h)
          = (ket a' a * ket h' h) * (star (hv y w) * hv y' w) := by
        intro w
        rw [show ket a a = (1 : ℂ) by simp [ket], show ket h h = (1 : ℂ) by simp [ket]]
        simp only [star_one]; ring
      simp only [this, ← Finset.mul_sum]
      have h3 := ip_hv y y'
      unfold ip at h3
      rw [h3]
      by_cases ha : a = a' <;> by_cases hy : y = y' <;> by_cases hh : h = h' <;>
        simp [ket, ha, hy, hh, eq_comm]
    · intro g _ hg; apply Finset.sum_eq_zero; intro w _; simp [ket, hg]
    · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro w _; apply Finset.sum_eq_zero; intro g _
    simp [ket, hx]
  · simp

lemma ip_phi' (i j : (Bits n × Bits m) × (Bits n → Bits m)) :
    ip (phi i.1.1 i.1.2 i.2) (phi j.1.1 j.1.2 j.2) = if i = j then 1 else 0 := by
  rw [ip_phi]
  rcases i with ⟨⟨a, y⟩, h⟩
  rcases j with ⟨⟨a', y'⟩, h'⟩
  simp only [Prod.mk.injEq]

lemma proj_phi (a : Bits n) (y : Bits m) (h : Bits n → Bits m) :
    proj (phi a y h) = appendRight (proj (ket h)) (proj (phiO a y)) := by
  ext p q
  simp only [proj, phi, appendRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, star_mul']
  ring

lemma kron_proj {α β : Type} (v : α → ℂ) (w : β → ℂ) :
    proj v ⊗ₖ proj w = proj (fun p : α × β => v p.1 * w p.2) := by
  ext p q
  simp only [Matrix.kroneckerMap_apply, proj, star_mul']
  ring

lemma had_herm : (hadamardN m)ᴴ = hadamardN m := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_had]

lemma deph_proj (a : Bits n) (y : Bits m) : dephIdxX n m (proj (phiO a y)) = proj (phiO a y) := by
  unfold dephIdxX
  have hK : ∀ xs : Bits n × Bits m, proj (ket xs.1) ⊗ₖ (hadamardN m * proj (ket xs.2) * hadamardN m)
      = outer (phiO xs.1 xs.2) (phiO xs.1 xs.2) := by
    intro xs
    have : hadamardN m * proj (ket xs.2) * hadamardN m = proj (hv xs.2) := by
      have h1 := conj_proj (hadamardN m) (ket xs.2)
      rw [had_herm] at h1
      rw [h1]; congr 1; funext w; simp [Matrix.mulVec, dotProduct, ket, hv]
    rw [this, kron_proj]
    ext p q; simp only [outer, proj, Matrix.of_apply, phiO]
  have hfun : (fun xs : Bits n × Bits m =>
      proj (ket xs.1) ⊗ₖ (hadamardN m * proj (ket xs.2) * hadamardN m)) =
      fun xs => outer (phiO xs.1 xs.2) (phiO xs.1 xs.2) := funext hK
  rw [hfun]
  have hb : ∀ i j : Bits n × Bits m, ip (phiO i.1 i.2) (phiO j.1 j.2) = if i = j then 1 else 0 := by
    intro i j
    unfold ip phiO
    simp only [Fintype.sum_prod_type, star_mul']
    rw [Finset.sum_eq_single i.1]
    · have : ∀ w, star (ket i.1 i.1) * star (hv i.2 w) * (ket j.1 i.1 * hv j.2 w) =
          ket j.1 i.1 * (star (hv i.2 w) * hv j.2 w) := by
        intro w
        rw [show ket i.1 i.1 = (1 : ℂ) by simp [ket]]
        simp only [star_one]; ring
      simp only [this, ← Finset.mul_sum]
      have h3 := ip_hv i.2 j.2
      unfold ip at h3
      rw [h3]
      rcases i with ⟨a, y⟩
      rcases j with ⟨a', y'⟩
      by_cases ha : a = a' <;> by_cases hy : y = y' <;> simp [ket, ha, hy, eq_comm]
    · intro x _ hx; apply Finset.sum_eq_zero; intro w _; simp [ket, hx]
    · simp
  have hfin := kraus_outer_proj (fun i : Bits n × Bits m => phiO i.1 i.2)
    (fun i => phiO i.1 i.2) hb (a, y)
  exact hfin


lemma xorB_zero_left {k : ℕ} (c : Bits k) : xorB (zeroB k) c = c := by
  funext i; simp [xorB, zeroB]

lemma bool_phiO (f : Bits n → Bits m) (a : Bits n) (y : Bits m) :
    boolOracle f (proj (phiO a y)) = proj (phiO a (xorB y (f a))) := by
  unfold boolOracle
  rw [conjChan_apply, conj_proj]
  congr 1
  funext xw
  rcases xw with ⟨x, w⟩
  simp only [boolOracleU, Matrix.mulVec_diagonal, phiO, hv, hadamardN, ket]
  by_cases hx : x = a
  · subst hx
    simp only [if_true, one_mul]
    rw [sgn_comm w (xorB y (f x)), sgn_xorL, sgn_comm y w, sgn_comm (f x) w]
    ring
  · simp [hx]

lemma isChannel_deph : IsChannel (dephIdxX n m) := by
  unfold dephIdxX
  have hK : ∀ xs : Bits n × Bits m, proj (ket xs.1) ⊗ₖ (hadamardN m * proj (ket xs.2) * hadamardN m)
      = outer (phiO xs.1 xs.2) (phiO xs.1 xs.2) := by
    intro xs
    have : hadamardN m * proj (ket xs.2) * hadamardN m = proj (hv xs.2) := by
      have h1 := conj_proj (hadamardN m) (ket xs.2)
      rw [had_herm] at h1
      rw [h1]; congr 1; funext w; simp [Matrix.mulVec, dotProduct, ket, hv]
    rw [this, kron_proj]
    ext p q; simp only [outer, proj, Matrix.of_apply, phiO]
  have hfun : (fun xs : Bits n × Bits m =>
      proj (ket xs.1) ⊗ₖ (hadamardN m * proj (ket xs.2) * hadamardN m)) =
      fun xs => outer (phiO xs.1 xs.2) (phiO xs.1 xs.2) := funext hK
  rw [hfun]
  apply isChannel_of
  unfold KComplete
  have hb : ∀ i j : Bits n × Bits m, ip (phiO i.1 i.2) (phiO j.1 j.2) = if i = j then 1 else 0 := by
    intro i j
    unfold ip phiO
    simp only [Fintype.sum_prod_type, star_mul']
    rw [Finset.sum_eq_single i.1]
    · have : ∀ w, star (ket i.1 i.1) * star (hv i.2 w) * (ket j.1 i.1 * hv j.2 w) =
          ket j.1 i.1 * (star (hv i.2 w) * hv j.2 w) := by
        intro w
        rw [show ket i.1 i.1 = (1 : ℂ) by simp [ket]]
        simp only [star_one]; ring
      simp only [this, ← Finset.mul_sum]
      have h3 := ip_hv i.2 j.2
      unfold ip at h3
      rw [h3]
      rcases i with ⟨a, y⟩
      rcases j with ⟨a', y'⟩
      by_cases ha : a = a' <;> by_cases hy : y = y' <;> simp [ket, ha, hy, eq_comm]
    · intro x _ hx; apply Finset.sum_eq_zero; intro w _; simp [ket, hx]
    · simp
  exact kraus_outer_complete (fun i => phiO i.1 i.2) (fun i => phiO i.1 i.2) hb
    (fun i => by rw [hb i i, if_pos rfl])

lemma isChannel_classical (f : Bits n → Bits m) : IsChannel (classicalAccess f) := by
  unfold classicalAccess
  exact isChannel_comp' isChannel_deph (isChannel_comp' (isChannel_bool f) isChannel_deph)

lemma classical_phiO (f : Bits n → Bits m) (a : Bits n) (y : Bits m) :
    classicalAccess f (proj (phiO a y)) = proj (phiO a (xorB y (f a))) := by
  unfold classicalAccess
  simp only [LinearMap.comp_apply]
  rw [deph_proj, bool_phiO, deph_proj]

lemma query_phi (f : Bits n → Bits m) (a : Bits n) (y : Bits m) (h : Bits n → Bits m) :
    tensorMap (classicalAccess f) (idS (Bits n → Bits m)) (proj (phi a y h)) =
      proj (phi a (xorB y (f a)) h) := by
  rw [proj_phi, tensor_id_append, classical_phiO, proj_phi]

lemma runChain_succ_apply {S : Type} (Vs : ℕ → Superop S S) (Q : Superop S S) (t : ℕ)
    (X : Matrix S S ℂ) : runChain Vs Q (t + 1) X = Vs (t + 1) (Q (runChain Vs Q t X)) := rfl

lemma runChain_zero_apply {S : Type} (Vs : ℕ → Superop S S) (Q : Superop S S)
    (X : Matrix S S ℂ) : runChain Vs Q 0 X = Vs 0 X := rfl

/-! The algorithm that queries every input once and records the answers. -/

noncomputable def enumB (n : ℕ) : Fin (2 ^ n) ≃ Bits n :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Bits n) = 2 ^ n)).symm

noncomputable def xsB (n : ℕ) (t : ℕ) : Bits n :=
  if h : t < 2 ^ n then enumB n ⟨t, h⟩ else zeroB n

noncomputable def tabB (f : Bits n → Bits m) (t : ℕ) : Bits n → Bits m :=
  fun a => if (((enumB n).symm a : Fin (2 ^ n)) : ℕ) < t then f a else zeroB m

lemma tabB_zero (f : Bits n → Bits m) : tabB f 0 = fun _ => zeroB m := by
  funext a; simp [tabB]

lemma tabB_succ (f : Bits n → Bits m) (t : ℕ) (ht : t < 2 ^ n) :
    tabB f (t + 1) = Function.update (tabB f t) (xsB n t) (f (xsB n t)) := by
  funext a
  simp only [tabB, xsB, dif_pos ht, Function.update_apply]
  by_cases ha : a = enumB n ⟨t, ht⟩
  · subst ha; simp
  · rw [if_neg ha]
    have : (((enumB n).symm a : Fin (2 ^ n)) : ℕ) ≠ t := by
      intro h; apply ha
      rw [← (enumB n).apply_symm_apply a]; congr 1; exact Fin.ext h
    by_cases h2 : (((enumB n).symm a : Fin (2 ^ n)) : ℕ) < t
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

lemma tabB_full (f : Bits n → Bits m) : tabB f (2 ^ n) = f := by
  funext a; simp [tabB]

noncomputable def learnV (n m : ℕ) (t : ℕ) :
    Superop ((Bits n × Bits m) × (Bits n → Bits m)) ((Bits n × Bits m) × (Bits n → Bits m)) :=
  if t = 0 then idS _ else
    krausMap (fun i : (Bits n × Bits m) × (Bits n → Bits m) =>
      outer (phi (xsB n t) (zeroB m) (Function.update i.2 i.1.1 i.1.2)) (phi i.1.1 i.1.2 i.2))

lemma learnV_channel (t : ℕ) : IsChannel (learnV n m t) := by
  unfold learnV
  split_ifs
  · exact isChannel_idS
  · apply isChannel_of
    unfold KComplete
    exact kraus_outer_complete _ (fun i => phi i.1.1 i.1.2 i.2) ip_phi'
      (fun i => by rw [ip_phi, if_pos ⟨rfl, rfl⟩])

lemma learn_evolve (f : Bits n → Bits m) :
    ∀ t, t ≤ 2 ^ n → runChain (learnV n m) (tensorMap (classicalAccess f) (idS (Bits n → Bits m))) t
      (proj (phi (xsB n 0) (zeroB m) (fun _ => zeroB m))) = proj (phi (xsB n t) (zeroB m) (tabB f t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [runChain_zero_apply]
    simp only [learnV, if_true, LinearMap.id_apply, tabB_zero]
  | succ t ih =>
    intro ht
    rw [runChain_succ_apply, ih (by omega), query_phi, xorB_zero_left]
    simp only [learnV, Nat.succ_ne_zero, if_false]
    have := kraus_outer_proj
      (fun i : (Bits n × Bits m) × (Bits n → Bits m) =>
        phi (xsB n (t + 1)) (zeroB m) (Function.update i.2 i.1.1 i.1.2))
      (fun i => phi i.1.1 i.1.2 i.2) ip_phi' ((xsB n t, f (xsB n t)), tabB f t)
    simp only at this
    rw [this, tabB_succ f t (by omega)]


lemma learn_alg {Y : Type} [Fintype Y] (g : (Bits n → Bits m) → Y) :
    ∃ B : QueryAlg (Bits n × Bits m) Y (2 ^ n), ∀ (f : Bits n → Bits m) (y : Y),
      B.outProb (classicalAccess f) y = if g f = y then 1 else 0 := by
  set ρ0 := proj (phi (xsB n 0) (zeroB m) (fun _ : Bits n => zeroB m)) with hρ0
  have hρ : IsDensity ρ0 := by
    refine ⟨proj_psd _, ?_⟩
    have h1 := ip_phi (xsB n 0) (xsB n 0) (zeroB m) (zeroB m) (fun _ : Bits n => zeroB m)
      (fun _ => zeroB m)
    rw [if_pos ⟨rfl, rfl⟩] at h1
    rw [← h1, hρ0]
    simp only [Matrix.trace, Matrix.diag_apply, proj, ip]
    apply Finset.sum_congr rfl; intro x _; ring
  let M : Y → Matrix ((Bits n × Bits m) × (Bits n → Bits m)) ((Bits n × Bits m) × (Bits n → Bits m)) ℂ :=
    fun y => Matrix.diagonal (fun p => if g p.2 = y then 1 else 0)
  have hM : ∀ y, (M y).PosSemidef := by
    intro y
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro p; split_ifs <;> norm_num
  have hMs : ∑ y, M y = 1 := by
    ext p q
    simp only [M, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · simp only [if_pos hpq]
      rw [Finset.sum_ite_eq]; simp
    · simp only [if_neg hpq, Finset.sum_const_zero]
  obtain ⟨B, hB⟩ := extract (2 ^ n) ρ0 hρ (learnV n m) learnV_channel M hM hMs
  refine ⟨B, fun f y => ?_⟩
  rw [hB, learn_evolve f (2 ^ n) le_rfl, tabB_full]
  set v := phi (xsB n (2 ^ n)) (zeroB m) f with hv
  have hunit := ip_phi (xsB n (2 ^ n)) (xsB n (2 ^ n)) (zeroB m) (zeroB m) f f
  rw [if_pos ⟨rfl, rfl⟩] at hunit
  have hz : ∀ p : (Bits n × Bits m) × (Bits n → Bits m), p.2 ≠ f → v p = 0 := by
    intro p hp; simp [hv, phi, ket, hp]
  have key : (M y * proj v).trace = (if g f = y then 1 else 0) * ip v v := by
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, proj, ip, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    by_cases hp : p.2 = f
    · rw [hp]; ring
    · rw [hz p hp]; simp
  rw [key, hunit, mul_one]
  split_ifs <;> simp

lemma nonempty_Y_of_alg {O Y : Type} [Fintype O] [DecidableEq O] [Fintype Y] {T : ℕ}
    (B : QueryAlg O Y T) : Nonempty Y := by
  by_contra hY
  rw [not_nonempty_iff] at hY
  have h1 := B.meas_sum
  have h2 : (∑ y, B.meas y) = 0 := by simp
  rw [h2] at h1
  have hne : Nonempty (O × B.W) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h3 := B.init_density.2
    have : B.init.trace = 0 := by simp [Matrix.trace]
    rw [this] at h3; exact zero_ne_one h3
  obtain ⟨p⟩ := hne
  have := congrFun (congrFun h1 p) p
  simp at this

lemma TC_le {Y : Type} [Fintype Y] (X : Set (Bits n → Bits m)) (R : (Bits n → Bits m) → Y → Prop)
    (psC : ℝ) (T : ℕ) (h : IsClassicalQC X R psC T) : T ≤ 2 ^ n := by
  obtain ⟨⟨B1, hB1⟩, hmin⟩ := h
  have hY := nonempty_Y_of_alg B1
  let g : (Bits n → Bits m) → Y := fun h =>
    if hh : ∃ y, R h y then Classical.choose hh else Classical.arbitrary Y
  obtain ⟨B, hB⟩ := learn_alg (n := n) (m := m) g
  by_contra hlt
  push_neg at hlt
  apply hmin (2 ^ n) hlt B
  intro f hf
  have hs := hB1 f hf
  simp only [hB]
  by_cases hex : ∃ y, R f y
  · have hgf : R f (g f) := by
      simp only [g, dif_pos hex]; exact Classical.choose_spec hex
    have h1 : (∑ y, if R f y then (if g f = y then (1 : ℝ) else 0) else 0) = 1 := by
      rw [Finset.sum_eq_single (g f)]
      · simp [hgf]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [h1]
    have h2 : (∑ y, if R f y then B1.outProb (classicalAccess f) y else 0) ≤ 1 := by
      calc (∑ y, if R f y then B1.outProb (classicalAccess f) y else 0)
          ≤ ∑ y, B1.outProb (classicalAccess f) y := by
            apply Finset.sum_le_sum; intro y _
            split_ifs
            · exact le_rfl
            · exact outProb_nonneg B1 (isChannel_classical f) y
        _ = 1 := outProb_sum B1 (isChannel_classical f)
    linarith
  · push_neg at hex
    have h0 : (∑ y, if R f y then B1.outProb (classicalAccess f) y else 0) = 0 :=
      Finset.sum_eq_zero (fun y _ => by simp [hex y])
    have h0' : (∑ y, if R f y then (if g f = y then (1 : ℝ) else 0) else 0) = 0 :=
      Finset.sum_eq_zero (fun y _ => by simp [hex y])
    rw [h0']
    linarith


lemma budget_ev (TC TQ : ℕ → ℕ) (hTQ : ∀ n, 1 ≤ TQ n) (c₁ : ℝ)
    (h : ((c₁ : ℝ) : EReal) < budgetExp TC TQ) :
    ∀ᶠ n in atTop, (TQ n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * c₁) < TC n := by
  have h1 := Filter.eventually_lt_of_lt_liminf h
  filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hTpos : (0 : ℝ) < TQ n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hTQ n)
  have hinv : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  unfold elog2 at hn
  split_ifs at hn with hr
  · rw [EReal.coe_mul_bot_of_pos hinv] at hn
    exact absurd hn (not_lt.mpr bot_le)
  · push_neg at hr
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hn
    have h2 : (n : ℝ) * c₁ < Real.logb 2 ((TC n : ℝ) / TQ n) := by
      have := mul_lt_mul_of_pos_left hn hnpos
      rwa [← mul_assoc, mul_one_div_cancel hnpos.ne', one_mul] at this
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hr] at h2
    rw [lt_div_iff₀ hTpos] at h2
    linarith

lemma q_le_one (TC TQ : ℕ → ℕ) (hTQ : ∀ n, 1 ≤ TQ n) (hTCle : ∀ n, TC n ≤ 2 ^ n)
    (hc0 : 0 < budgetExp TC TQ) : queryExp TQ ≤ 1 := by
  have hev := budget_ev TC TQ hTQ 0 (by simpa using hc0)
  unfold queryExp
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hTpos : (0 : ℝ) < TQ n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hTQ n)
  have hpos : ¬ ((TQ n : ℝ) ≤ 0) := not_le.mpr hTpos
  unfold elog2
  rw [if_neg hpos, ← EReal.coe_mul]
  have h1 : ((1 : ℝ) : EReal) = 1 := rfl
  rw [← h1, EReal.coe_le_coe_iff]
  simp only [mul_zero, Real.rpow_zero, mul_one] at hn
  have hle : (TQ n : ℝ) ≤ 2 ^ n := by
    have := hTCle n
    have h3 : (TC n : ℝ) ≤ 2 ^ n := by exact_mod_cast this
    linarith
  have hlog : Real.logb 2 (TQ n) ≤ n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hTpos, Real.rpow_natCast]
    exact hle
  rw [one_div_mul_eq_div, div_le_one hnpos]
  exact hlog

lemma pth_pos (γ ν : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hν : 0 ≤ ν) : 0 < pth γ ν := by
  obtain ⟨h2a, h2b, h2c⟩ := alpha2_props γ hγ0 hγ1
  have hH2 : 0 < H2 (2 * alpha2 γ) := H2_pos _ (by linarith) (by linarith)
  have hcond2 : (0 < alpha2 γ ∧ alpha2 γ < 1 ∧ (1 : ℝ) ≤ 1 / 2) ∨
      (0 < alpha2 γ ∧ alpha2 γ ≤ 1 / 2 ∧ (1 : ℝ) = 1 ∧
        2 * H2 (2 * alpha2 γ) - 1 < H2 (2 * alpha2 γ) + ν) := by
    right; refine ⟨h2a, by linarith, rfl, by linarith⟩
  obtain ⟨-, hthr2, -, -⟩ := lemma_20 (alpha2 γ) 1 (H2 (2 * alpha2 γ)) (2 * H2 (2 * alpha2 γ)) ν
    hH2 (by linarith) hν hcond2
  exact lt_of_lt_of_le hthr2.1 (le_max_right _ _)

lemma asymp (m TQ TC : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m) (hTQ : ∀ n, 1 ≤ TQ n)
    (K γ c₁ δ : ℝ) (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hγc : γ < c₁) (hδ : 0 < δ)
    (hTQ2 : ∀ᶠ n in atTop, (TQ n : ℝ) ≤ 2 ^ n)
    (hTC : ∀ᶠ n in atTop, (TQ n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * c₁) < TC n) :
    ∀ᶠ n in atTop, 2 * TQ n * Nat.ceil (K * (2 : ℝ) ^ ((n : ℝ) * γ) *
      Real.log (12 * (m n) * (TQ n) / δ)) < TC n := by
  set ε := c₁ - γ with hε
  have hεpos : 0 < ε := by linarith
  set r : ℝ := (2 : ℝ) ^ ε with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hεpos
  set C : ℝ := Real.log 12 + 2 * Real.log 2 + |Real.log δ| with hC
  have hl12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC0 : 0 ≤ C := by positivity
  set D : ℝ := 2 * K * C + 3 with hD
  have hD0 : 0 < D := by positivity
  have hm2 : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ 2 ^ n := by
    have h1 := hm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hmpos : (0 : ℝ) < m n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hm1 n)
    rw [div_lt_one hnpos] at hn
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hmpos).mp hn.le
  have hgeo : ∀ᶠ n : ℕ in atTop, D * (n : ℝ) < r ^ n := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
    have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / D by positivity))
    filter_upwards [h2] with n hn
    simp only [pow_one] at hn
    have hrn : 0 < r ^ n := pow_pos (by linarith) n
    rw [div_lt_div_iff₀ hrn hD0, one_mul] at hn
    linarith
  filter_upwards [hTQ2, hTC, hm2, hgeo, Filter.eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h5
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h5
  have hTpos : (0 : ℝ) < TQ n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hTQ n)
  have hmpos : (0 : ℝ) < m n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hm1 n)
  set L := Real.log (12 * (m n) * (TQ n) / δ) with hL
  have hLle : L ≤ C * n := by
    rw [hL, Real.log_div (by positivity) hδ.ne', Real.log_mul (by positivity) hTpos.ne',
      Real.log_mul (by norm_num) hmpos.ne']
    have hlm : Real.log (m n) ≤ n * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_le_log hmpos h3
    have hlt : Real.log (TQ n) ≤ n * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_le_log hTpos h1
    have habs : -Real.log δ ≤ |Real.log δ| := neg_le_abs _
    have h12 : Real.log 12 ≤ Real.log 12 * n := by nlinarith
    have hab2 : |Real.log δ| ≤ |Real.log δ| * n := by nlinarith [abs_nonneg (Real.log δ)]
    rw [hC]; nlinarith
  set P := (2 : ℝ) ^ ((n : ℝ) * γ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num) (by positivity)
  set x := K * P * L with hx
  have hceil : ((Nat.ceil x : ℕ) : ℝ) ≤ K * P * (C * n) + 1 := by
    have hKP : 0 ≤ K * P := by positivity
    have hxle : x ≤ K * P * (C * n) := mul_le_mul_of_nonneg_left hLle hKP
    by_cases hx0 : 0 ≤ x
    · have := Nat.ceil_lt_add_one hx0; linarith
    · push_neg at hx0
      rw [Nat.ceil_eq_zero.mpr hx0.le]
      simp only [Nat.cast_zero]
      have : 0 ≤ K * P * (C * n) := by positivity
      linarith
  have hsplit : (2 : ℝ) ^ ((n : ℝ) * c₁) = P * r ^ n := by
    rw [hP, hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; rw [hε]; ring
  rw [hsplit] at h2
  have key : (2 * TQ n * Nat.ceil x : ℝ) < TC n := by
    have hA : (2 * TQ n * Nat.ceil x : ℝ) ≤ 2 * TQ n * (K * P * (C * n) + 1) := by
      have := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ 2 * TQ n)
      linarith
    have hB : 2 * (TQ n : ℝ) * (K * P * (C * n) + 1) ≤ TQ n * P * (D * n) := by
      have : K * P * (C * n) + 1 ≤ P * (K * C * n + 1) := by nlinarith
      have hD' : 2 * (K * C * n + 1) ≤ D * n := by rw [hD]; nlinarith
      calc 2 * (TQ n : ℝ) * (K * P * (C * n) + 1) ≤ 2 * TQ n * (P * (K * C * n + 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = TQ n * P * (2 * (K * C * n + 1)) := by ring
        _ ≤ TQ n * P * (D * n) := mul_le_mul_of_nonneg_left hD' (by positivity)
    have hC' : (TQ n : ℝ) * P * (D * n) < TQ n * (P * r ^ n) := by
      have hTP : 0 < (TQ n : ℝ) * P := mul_pos hTpos (by linarith [hP1])
      calc (TQ n : ℝ) * P * (D * n) < (TQ n : ℝ) * P * r ^ n := mul_lt_mul_of_pos_left h4 hTP
        _ = TQ n * (P * r ^ n) := by ring
    linarith
  exact_mod_cast key

end W94L

open W94 W94F W94C2 W94B

theorem lemma42_main (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m) (Y : ℕ → Type)
    [∀ n, Fintype (Y n)] (X : (n : ℕ) → Set (Bits n → Bits (m n)))
    (R : (n : ℕ) → (Bits n → Bits (m n)) → Y n → Prop) (psQ : ℝ) (TQ : ℕ → ℕ)
    (hTQ : ∀ n, 1 ≤ TQ n) (alg : (n : ℕ) → QueryAlg (Bits n × Bits (m n)) (Y n) (TQ n))
    (halg : ∀ n, (alg n).Solves (fun f => boolOracle f) (X n) (R n) psQ)
    (hq : queryExp TQ < ⊤) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : p < pth γ (queryExp TQ).toReal) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < psQ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ B : QueryAlg (Bits n × Bits (m n)) (Y n)
        (2 * TQ n * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 *
          (2 : ℝ) ^ ((n : ℝ) * γ) * Real.log (12 * (m n) * (TQ n) / δ))),
      B.Solves (fun f => iidDepolOracle p f) (X n) (R n) (psQ - δ) := by
  by_cases hps : psQ ≤ 1
  swap
  · refine ⟨0, fun n _ => ?_⟩
    have hX : ∀ f ∈ X n, False := by
      intro f hf
      have h1 := halg n f hf
      have h2 : (∑ y, if R n f y then (alg n).outProb (boolOracle f) y else 0) ≤ 1 := by
        calc (∑ y, if R n f y then (alg n).outProb (boolOracle f) y else 0)
            ≤ ∑ y, (alg n).outProb (boolOracle f) y := by
              apply Finset.sum_le_sum; intro y _
              split_ifs
              · exact le_rfl
              · exact outProb_nonneg _ (isChannel_bool f) y
          _ = 1 := outProb_sum _ (isChannel_bool f)
      simp only at h1
      linarith
    refine ⟨⟨(alg n).W, (alg n).init, (alg n).init_density, fun _ => 1, (alg n).meas,
      (alg n).meas_psd, (alg n).meas_sum⟩, ?_⟩
    intro f hf
    exact (hX f hf).elim
  · set ε : ℕ → ℝ := fun n => δ / TQ n with hεdef
    have hTpos : ∀ n, (0 : ℝ) < TQ n := fun n => by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hTQ n)
    have hε : ∀ n, 0 < ε n ∧ ε n < 1 := by
      intro n
      refine ⟨div_pos hδ0 (hTpos n), ?_⟩
      show δ / TQ n < 1
      rw [div_lt_one (hTpos n)]
      have : (1 : ℝ) ≤ TQ n := by exact_mod_cast hTQ n
      linarith
    have hν := decay_eq TQ hTQ hq δ hδ0
    obtain ⟨-, hcase⟩ := theorem_1b γ hγ0 hγ1 ε hε (queryExp TQ).toReal hν m hm1 hm p hp0 hp
    have hp34 : p < 3 / 4 := lt_of_lt_of_le hp (pth_le _ _)
    have hp1 : p ≤ 1 := by linarith
    have hcoef := coef_eq p hp34
    have hlog : ∀ n, Real.log (12 * (m n) / ε n) = Real.log (12 * (m n) * (TQ n) / δ) := by
      intro n
      congr 1
      show 12 * (m n : ℝ) / (δ / TQ n) = 12 * (m n) * (TQ n) / δ
      field_simp
    have hTε : ∀ n, (TQ n : ℝ) * ε n ≤ δ := by
      intro n
      show (TQ n : ℝ) * (δ / TQ n) ≤ δ
      rw [mul_div_cancel₀ _ (hTpos n).ne']
    rcases hcase with ⟨n₀, hn₀⟩ | ⟨n₀, hn₀⟩
    · obtain ⟨h3a, h3b, h3c⟩ := alpha3_props γ hγ0
      obtain ⟨n₁, hn₁⟩ := theorem_6 (alpha3 γ) h3a h3b (fun _ => 1) xi_one
      refine ⟨max n₀ n₁, fun n hn => ?_⟩
      obtain ⟨hd, hcount⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
      have hunit := (hn₁ n (le_trans (le_max_right _ _) hn)).1
      obtain ⟨ord, hord⟩ := exists_admissible n (Nat.floor ((1 / 2 - alpha3 γ) * n))
      refine step (alg n) (X n) (R n) psQ (halg n) _ hunit ord p (ε n) δ hp0 hp1 (hTε n)
        (hd ord hord) _ ?_
      rw [hcoef, ← hlog n]
      exact hcount
    · refine ⟨n₀, fun n hn => ?_⟩
      obtain ⟨hd, hcount⟩ := hn₀ n hn
      obtain ⟨ord, hord⟩ := exists_admissible n n
      refine step (alg n) (X n) (R n) psQ (halg n) _ (c2_unit n _) ord p (ε n) δ hp0 hp1 (hTε n)
        (hd ord hord) _ ?_
      rw [hcoef, ← hlog n]
      exact hcount



namespace W94P
open W94 W94F W94C2 W94B W94L

lemma chain_dilate {O E ι : Type} [Fintype O] [DecidableEq O] [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (Vs : ℕ → Superop (O × E) (O × E)) (j : ℕ)
    (K : ι → Matrix (O × E) (O × E) ℂ) (hKK : krausMap K = Vs j) (i0 : ι)
    (U : Matrix ((O × E) × ι) ((O × E) × ι) ℂ) (hU : ∀ s' i s, U (s', i) (s, i0) = K i s' s)
    (Q : Superop (O × E) (O × E)) (T : ℕ) (Y : Matrix (O × E) (O × E) ℂ) :
    ptraceRight (runChain (fun t => if t = j then conjChan U else tensorMap (Vs t) (idS ι))
      (tensorMap Q (idS ι)) T (appendRight (proj (ket i0)) Y)) = runChain Vs Q T Y := by
  set W : ℕ → Superop ((O × E) × ι) ((O × E) × ι) :=
    fun t => if t = j then conjChan U else tensorMap (Vs t) (idS ι) with hW
  have hWj : W j = conjChan U := by simp [hW]
  have hWt : ∀ t, t ≠ j → W t = tensorMap (Vs t) (idS ι) := by intro t ht; simp [hW, ht]
  set Qh := tensorMap Q (idS ι) with hQh
  set P : Matrix ι ι ℂ := proj (ket i0) with hP
  have trP : P.trace = 1 := trace_proj_ket _
  have below : ∀ t, t < j → runChain W Qh t (appendRight P Y) =
      appendRight P (runChain Vs Q t Y) := by
    intro t
    induction t with
    | zero =>
      intro h0
      show W 0 (appendRight P Y) = appendRight P (Vs 0 Y)
      rw [hWt 0 (by omega), tensor_id_append]
    | succ t ih =>
      intro ht
      show W (t + 1) (Qh (runChain W Qh t (appendRight P Y))) =
        appendRight P (Vs (t + 1) (Q (runChain Vs Q t Y)))
      rw [ih (by omega), hWt (t + 1) (by omega), hQh, tensor_id_append, tensor_id_append]
  have atj : ptraceRight (runChain W Qh j (appendRight P Y)) = runChain Vs Q j Y := by
    cases j with
    | zero =>
      show ptraceRight (W 0 (appendRight P Y)) = Vs 0 Y
      rw [hWj, stine_trace K i0 U hU, hKK]
    | succ j' =>
      show ptraceRight (W (j' + 1) (Qh (runChain W Qh j' (appendRight P Y)))) =
        Vs (j' + 1) (Q (runChain Vs Q j' Y))
      rw [below j' (by omega), hQh, tensor_id_append, hWj, stine_trace K i0 U hU, hKK]
  have above : ∀ t, j ≤ t → ptraceRight (runChain W Qh t (appendRight P Y)) =
      runChain Vs Q t Y := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact atj
    | succ t ht ih =>
      show ptraceRight (W (t + 1) (Qh (runChain W Qh t (appendRight P Y)))) =
        Vs (t + 1) (Q (runChain Vs Q t Y))
      rw [hWt (t + 1) (by omega), ptrace_tensor_id, hQh, ptrace_tensor_id, ih]
  by_cases hTj : T < j
  · rw [below T hTj, ptrace_append, trP, one_smul]
  · exact above T (by omega)

lemma append_kron {O E ι : Type} (σ : Matrix E E ℂ) (P : Matrix ι ι ℂ) :
    appendRight (a := O) (σ ⊗ₖ P) = reindexChan (Equiv.prodAssoc O E ι) ∘ₗ appendRight P ∘ₗ
      appendRight σ := by
  apply LinearMap.ext; intro X; ext x y
  simp [appendRight, reindexChan, Matrix.kroneckerMap_apply, mul_assoc]

lemma ptrace_assoc {O E ι : Type} [Fintype E] [Fintype ι] :
    (ptraceRight : Superop (O × (E × ι)) O) ∘ₗ reindexChan (Equiv.prodAssoc O E ι) =
      ptraceRight ∘ₗ (ptraceRight : Superop ((O × E) × ι) (O × E)) := by
  apply LinearMap.ext; intro X; ext x y
  simp [ptraceRight, reindexChan, Fintype.sum_prod_type]

section mapconv
variable {O : Type} [Fintype O] [DecidableEq O]

theorem convert_map_one {E : Type} [Fintype E] [DecidableEq E] (T j : ℕ) (σ0 : Matrix E E ℂ)
    (hσ : IsDensity σ0) (Vs : ℕ → Superop (O × E) (O × E)) (hV : ∀ t, IsChannel (Vs t)) :
    ∃ (E' : Type) (_ : Fintype E') (_ : DecidableEq E') (σ0' : Matrix E' E' ℂ)
      (Vs' : ℕ → Superop (O × E') (O × E')),
      IsDensity σ0' ∧ (∀ t, IsChannel (Vs' t)) ∧ IsUChan (Vs' j) ∧
      (∀ t, IsUChan (Vs t) → IsUChan (Vs' t)) ∧
      ∀ Λ : Superop O O, ptraceRight ∘ₗ runChain Vs' (tensorMap Λ (idS E')) T ∘ₗ appendRight σ0' =
        ptraceRight ∘ₗ runChain Vs (tensorMap Λ (idS E)) T ∘ₗ appendRight σ0 := by
  obtain ⟨k, K, hK, hVj⟩ := hV j
  let K' : Option (Fin k) → Matrix (O × E) (O × E) ℂ := fun o => match o with
    | none => 0
    | some i => K i
  have hK' : ∑ o, (K' o)ᴴ * K' o = 1 := by rw [Fintype.sum_option]; simp [K', hK]
  have hKK : krausMap K' = Vs j := by
    rw [hVj]; apply LinearMap.ext; intro X; simp [krausMap_apply, Fintype.sum_option, K']
  obtain ⟨U, hU1, hU⟩ := stinespring K' hK' none
  let P : Matrix (Option (Fin k)) (Option (Fin k)) ℂ := proj (ket none)
  let W : ℕ → Superop ((O × E) × Option (Fin k)) ((O × E) × Option (Fin k)) := fun t =>
    if t = j then conjChan U else tensorMap (Vs t) (idS (Option (Fin k)))
  have hWj : W j = conjChan U := by simp [W]
  have hWt : ∀ t, t ≠ j → W t = tensorMap (Vs t) (idS (Option (Fin k))) := by
    intro t ht; simp [W, ht]
  refine ⟨E × Option (Fin k), inferInstance, inferInstance, σ0 ⊗ₖ P,
    fun t => reindexChan (Equiv.prodAssoc O E (Option (Fin k))) ∘ₗ W t ∘ₗ reindexChan (Equiv.prodAssoc O E (Option (Fin k))).symm, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hσ.1.kronecker (proj_psd _), ?_⟩
    rw [Matrix.trace_kronecker, hσ.2, trace_proj_ket, mul_one]
  · intro t
    refine isChannel_comp' (isChannel_reindex (Equiv.prodAssoc O E (Option (Fin k)))) (isChannel_comp' ?_ (isChannel_reindex (Equiv.prodAssoc O E (Option (Fin k))).symm))
    by_cases ht : t = j
    · rw [ht, hWj]; exact isChannel_conj U hU1
    · rw [hWt t ht]; exact isChannel_tensor (hV t) isChannel_idS
  · show IsUChan (reindexChan (Equiv.prodAssoc O E (Option (Fin k))) ∘ₗ W j ∘ₗ reindexChan (Equiv.prodAssoc O E (Option (Fin k))).symm)
    rw [hWj]
    exact isUChan_comp (isUChan_reindex (Equiv.prodAssoc O E (Option (Fin k)))) (isUChan_comp ⟨U, hU1, rfl⟩ (isUChan_reindex (Equiv.prodAssoc O E (Option (Fin k))).symm))
  · intro t ht
    show IsUChan (reindexChan (Equiv.prodAssoc O E (Option (Fin k))) ∘ₗ W t ∘ₗ reindexChan (Equiv.prodAssoc O E (Option (Fin k))).symm)
    refine isUChan_comp (isUChan_reindex (Equiv.prodAssoc O E (Option (Fin k)))) (isUChan_comp ?_ (isUChan_reindex (Equiv.prodAssoc O E (Option (Fin k))).symm))
    by_cases htj : t = j
    · rw [htj, hWj]; exact ⟨U, hU1, rfl⟩
    · rw [hWt t htj]; exact isUChan_tensor_id ht
  · intro Λ
    have hQ : tensorMap Λ (idS (E × Option (Fin k))) =
        reindexChan (Equiv.prodAssoc O E (Option (Fin k))) ∘ₗ tensorMap (tensorMap Λ (idS E)) (idS (Option (Fin k))) ∘ₗ
          reindexChan (Equiv.prodAssoc O E (Option (Fin k))).symm := tensor_assoc Λ
    rw [runChain_conj (reindexChan (Equiv.prodAssoc O E (Option (Fin k)))) (reindexChan (Equiv.prodAssoc O E (Option (Fin k))).symm) (reindex_comp_symm (Equiv.prodAssoc O E (Option (Fin k)))) W _ _ _
      (fun t => rfl) hQ T, append_kron]
    apply LinearMap.ext; intro X
    have hcancel : ∀ Y, reindexChan (Equiv.prodAssoc O E (Option (Fin k))).symm (reindexChan (Equiv.prodAssoc O E (Option (Fin k))) Y) = Y := by
      intro Y; ext; simp [reindexChan]
    simp only [LinearMap.comp_apply, hcancel]
    have h2 := congrArg (fun F => F (runChain W (tensorMap (tensorMap Λ (idS E))
      (idS (Option (Fin k)))) T (appendRight P (appendRight σ0 X)))) (ptrace_assoc (O := O)
      (E := E) (ι := Option (Fin k)))
    simp only [LinearMap.comp_apply] at h2
    rw [h2]
    congr 1
    exact chain_dilate Vs j K' hKK none U hU (tensorMap Λ (idS E)) T (appendRight σ0 X)

theorem convert_map_upto {E : Type} [Fintype E] [DecidableEq E] (T : ℕ) (σ0 : Matrix E E ℂ)
    (hσ : IsDensity σ0) (Vs : ℕ → Superop (O × E) (O × E)) (hV : ∀ t, IsChannel (Vs t)) :
    ∀ k : ℕ, ∃ (E' : Type) (_ : Fintype E') (_ : DecidableEq E') (σ0' : Matrix E' E' ℂ)
      (Vs' : ℕ → Superop (O × E') (O × E')),
      IsDensity σ0' ∧ (∀ t, IsChannel (Vs' t)) ∧ (∀ t, t < k → IsUChan (Vs' t)) ∧
      ∀ Λ : Superop O O, ptraceRight ∘ₗ runChain Vs' (tensorMap Λ (idS E')) T ∘ₗ appendRight σ0' =
        ptraceRight ∘ₗ runChain Vs (tensorMap Λ (idS E)) T ∘ₗ appendRight σ0 := by
  intro k
  induction k with
  | zero =>
    exact ⟨E, inferInstance, inferInstance, σ0, Vs, hσ, hV, fun t ht => absurd ht (by omega),
      fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨E1, i1, d1, σ1, V1, hσ1, hV1, hU1, hP1⟩ := ih
    obtain ⟨E2, i2, d2, σ2, V2, hσ2, hV2, hUk, hpres, hP2⟩ := convert_map_one T k σ1 hσ1 V1 hV1
    refine ⟨E2, i2, d2, σ2, V2, hσ2, hV2, ?_, ?_⟩
    · intro t ht
      by_cases htk : t = k
      · rw [htk]; exact hUk
      · exact hpres t (hU1 t (by omega))
    · intro Λ; rw [hP2, hP1]

theorem extract_OD [Nonempty O] {T : ℕ} {F : Superop O O → Superop O O} (h : Realizes T F) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (P : ODProtocol O A T),
      ∀ Λ, IsChannel Λ → P.run Λ = F Λ := by
  obtain ⟨E, iE, dE, hE, In, Out, Vs, hIn, hOut, hV, heq⟩ := h
  let e0 : E := Classical.arbitrary E
  let σ : Matrix E E ℂ := proj (ket e0)
  have hσ : IsDensity σ := ⟨proj_psd _, trace_proj_ket _⟩
  let W : ℕ → Superop (O × E) (O × E) := fun t =>
    (if t = T then appendRight σ ∘ₗ Out else idS _) ∘ₗ Vs t ∘ₗ
      (if t = 0 then In ∘ₗ ptraceRight else idS _)
  have hW : ∀ t, IsChannel (W t) := by
    intro t
    refine isChannel_comp' ?_ (isChannel_comp' (hV t) ?_)
    · split_ifs
      · exact isChannel_comp' (isChannel_appendRight e0) hOut
      · exact isChannel_idS
    · split_ifs
      · exact isChannel_comp' hIn isChannel_ptraceRight
      · exact isChannel_idS
  have hpa : ∀ X : Matrix O O ℂ, ptraceRight (appendRight σ X) = X := by
    intro X; rw [ptrace_append, trace_proj_ket, one_smul]
  have hrep : ∀ Λ : Superop O O, IsChannel Λ →
      F Λ = ptraceRight ∘ₗ runChain W (tensorMap Λ (idS E)) T ∘ₗ appendRight σ := by
    intro Λ hΛ
    rw [heq Λ hΛ]
    set Q := tensorMap Λ (idS E)
    have hA : ∀ t, t < T → ∀ X, runChain W Q t (appendRight σ X) = runChain Vs Q t (In X) := by
      intro t
      induction t with
      | zero =>
        intro h0 X
        show W 0 (appendRight σ X) = Vs 0 (In X)
        simp only [W, LinearMap.comp_apply, if_true, if_neg (show (0 : ℕ) ≠ T by omega),
          LinearMap.id_apply, hpa]
      | succ t ih =>
        intro ht X
        rw [runChain_succ_apply, runChain_succ_apply, ih (by omega)]
        simp only [W, LinearMap.comp_apply, if_neg (show t + 1 ≠ T by omega),
          if_neg (show t + 1 ≠ 0 by omega), LinearMap.id_apply]
    have hB : ∀ X, runChain W Q T (appendRight σ X) = appendRight σ (Out (runChain Vs Q T (In X))) := by
      intro X
      cases T with
      | zero =>
        rw [runChain_zero_apply, runChain_zero_apply]
        simp only [W, LinearMap.comp_apply, if_true, hpa]
      | succ T' =>
        rw [runChain_succ_apply, runChain_succ_apply, hA T' (by omega)]
        simp only [W, LinearMap.comp_apply, if_true, if_neg (show T' + 1 ≠ 0 by omega),
          LinearMap.id_apply]
    apply LinearMap.ext; intro X
    simp only [LinearMap.comp_apply]
    rw [hB, hpa]
  obtain ⟨E', iE', dE', σ', W', hσ', hW', hU', hP'⟩ := convert_map_upto T σ hσ W hW (T + 1)
  have hch : ∀ t : Fin (T + 1), ∃ V : Matrix (O × E') (O × E') ℂ, Vᴴ * V = 1 ∧ W' t = conjChan V :=
    fun t => hU' t t.2
  choose Uc hUc1 hUc2 using hch
  have hmem : ∀ t, Uc t ∈ Matrix.unitaryGroup (O × E') ℂ := by
    intro t; rw [Matrix.mem_unitaryGroup_iff']; exact hUc1 t
  let P : ODProtocol O E' T := ⟨σ', hσ', fun t => ⟨Uc t, hmem t⟩⟩
  refine ⟨E', iE', dE', P, fun Λ hΛ => ?_⟩
  rw [hrep Λ hΛ, ← hP' Λ]
  show ptraceRight ∘ₗ odRunAux σ' (fun t => ⟨Uc t, hmem t⟩) Λ T = _
  have hrun : ∀ t, t ≤ T → odRunAux σ' (fun t => ⟨Uc t, hmem t⟩) Λ t =
      runChain W' (tensorMap Λ (idS E')) t ∘ₗ appendRight σ' := by
    intro t
    induction t with
    | zero =>
      intro _
      show conjChan (uAt (fun t => ⟨Uc t, hmem t⟩) 0) ∘ₗ appendRight σ' = W' 0 ∘ₗ appendRight σ'
      have : uAt (fun t : Fin (T + 1) => (⟨Uc t, hmem t⟩ : Matrix.unitaryGroup (O × E') ℂ)) 0 =
          Uc ⟨0, by omega⟩ := by simp [uAt]
      rw [this, ← hUc2]
    | succ t ih =>
      intro ht
      show conjChan (uAt (fun t => ⟨Uc t, hmem t⟩) (t + 1)) ∘ₗ tensorMap Λ (idS E') ∘ₗ
        odRunAux σ' (fun t => ⟨Uc t, hmem t⟩) Λ t = _
      rw [ih (by omega)]
      have : uAt (fun t : Fin (T + 1) => (⟨Uc t, hmem t⟩ : Matrix.unitaryGroup (O × E') ℂ)) (t + 1) =
          Uc ⟨t + 1, by omega⟩ := by simp only [uAt]; rw [dif_pos (by omega)]
      rw [this]
      have h2 := hUc2 ⟨t + 1, by omega⟩
      simp only at h2
      rw [← h2]
      rfl
  rw [hrun T le_rfl]

end mapconv

end W94P


namespace W94
section pi
variable {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

lemma piMap_sum {κ : Type} [Fintype κ] (c : ι → κ → ℂ) (Φ : ι → κ → Superop α β) :
    piMap (fun i => ∑ k, c i k • Φ i k) =
      ∑ s : ι → κ, (∏ i, c i (s i)) • piMap (fun i => Φ i (s i)) := by
  apply superop_ext; intro u v; ext y₁ y₂
  rw [piMap_single_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, piMap_single_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.prod_mul_distrib]

lemma piMap_prod_apply (A : ι → Superop α β) (M : ι → Matrix α α ℂ) :
    piMap A (Matrix.of fun x₁ x₂ => ∏ i, M i (x₁ i) (x₂ i)) =
      Matrix.of fun y₁ y₂ => ∏ i, A i (M i) (y₁ i) (y₂ i) := by
  ext y₁ y₂
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  simp_rw [expand_apply3 (A _) (M _)]
  rw [Fintype.prod_sum (fun i a => ∑ b, M i a b * A i (single a b 1) (y₁ i) (y₂ i))]
  apply Finset.sum_congr rfl; intro x₁ _
  rw [Fintype.prod_sum (fun i b => M i (x₁ i) b * A i (single (x₁ i) b 1) (y₁ i) (y₂ i))]
  apply Finset.sum_congr rfl; intro x₂ _
  rw [Finset.prod_mul_distrib]

lemma piMap_comp [Fintype β] [DecidableEq β] (A : ι → Superop β γ) (B : ι → Superop α β) :
    piMap (fun i => A i ∘ₗ B i) = piMap A ∘ₗ piMap B := by
  apply superop_ext; intro u v
  rw [LinearMap.comp_apply]
  have h1 : piMap B (single u v 1) =
      Matrix.of fun y₁ y₂ => ∏ i, B i (single (u i) (v i) 1) (y₁ i) (y₂ i) := by
    ext y₁ y₂; rw [piMap_single_apply]; rfl
  rw [h1, piMap_prod_apply]
  ext y₁ y₂
  rw [piMap_single_apply]
  rfl

end pi

lemma tensorMap_zero_left {a b R : Type} [Fintype a] [DecidableEq a] [Fintype R] [DecidableEq R]
    (X : Matrix (a × R) (a × R) ℂ) : tensorMap (0 : Superop a b) (idS R) X = 0 := by
  ext i j
  simp [tensorMap]

lemma traceNorm_zero' {S : Type} [Fintype S] [DecidableEq S] : traceNorm (0 : Matrix S S ℂ) = 0 := by
  rw [traceNorm_herm 0 Matrix.isHermitian_zero]
  have h := (Matrix.isHermitian_zero : (0 : Matrix S S ℂ).IsHermitian).eigenvalues_eq_zero_iff.mpr rfl
  simp [h]

lemma dnorm_self {a : Type} [Fintype a] [DecidableEq a] (Φ : Superop a a) : dnorm (Φ - Φ) ≤ 0 := by
  apply dnorm_le _ _ le_rfl
  intro k ρ hρ
  rw [sub_self, tensorMap_zero_left, traceNorm_zero']

end W94


namespace W94Q
open W94 W94F W94C2 W94B W94L W94P

section tel
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma dnorm_comp_le {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Θ : Superop b c) (Λ₁ Λ₂ : Superop a b) (Ψ : Superop d a) (hΘ : IsChannel Θ)
    (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) (hΨ : IsChannel Ψ) :
    dnorm (Θ ∘ₗ Λ₁ ∘ₗ Ψ - Θ ∘ₗ Λ₂ ∘ₗ Ψ) ≤ dnorm (Λ₁ - Λ₂) := by
  obtain ⟨-, -, -, -, -, l6, -⟩ := lemma_1
  exact l6 Θ Λ₁ Λ₂ Ψ hΘ h1 h2 hΨ

lemma dnorm_tri {Λ₁ Λ₂ Λ₃ : Superop a b} (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂)
    (h3 : IsChannel Λ₃) : dnorm (Λ₁ - Λ₃) ≤ dnorm (Λ₁ - Λ₂) + dnorm (Λ₂ - Λ₃) := by
  obtain ⟨-, -, -, -, l5, -, -⟩ := lemma_1
  exact l5 Λ₁ Λ₂ Λ₃ h1 h2 h3

lemma dnorm_tensor_id_eq (Λ₁ Λ₂ : Superop a b) (B : Type) [Fintype B] [DecidableEq B] [Nonempty B]
    (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    dnorm (tensorMap Λ₁ (idS B) - tensorMap Λ₂ (idS B)) = dnorm (Λ₁ - Λ₂) := by
  obtain ⟨-, -, -, -, -, -, l7⟩ := lemma_1
  exact l7 Λ₁ Λ₂ B h1 h2

end tel

lemma isChannel_piMap' {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {Φ : Superop α α} (h : IsChannel Φ) : IsChannel (piMap fun _ : ι => Φ) := by
  obtain ⟨k, K, hK, rfl⟩ := h
  rw [piMap_krausMap (fun _ : ι => K)]
  exact isChannel_of _ (kc_pi _ (fun _ => hK))

lemma dnorm_tensor_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β] (Λ₁ Λ₂ : Superop α α) (P₁ P₂ : Superop β β)
    (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) (hP1 : IsChannel P₁) (hP2 : IsChannel P₂) :
    dnorm (tensorMap Λ₁ P₁ - tensorMap Λ₂ P₂) ≤ dnorm (Λ₁ - Λ₂) + dnorm (P₁ - P₂) := by
  have e1 : ∀ (Λ : Superop α α) (P : Superop β β),
      tensorMap Λ P = tensorMap (idS α) P ∘ₗ tensorMap Λ (idS β) ∘ₗ idS _ := by
    intro Λ P; rw [LinearMap.comp_id, tensorMap_comp]; rfl
  have e2 : ∀ (Λ : Superop α α) (P : Superop β β),
      tensorMap Λ P = tensorMap Λ (idS β) ∘ₗ (reindexChan (Equiv.prodComm β α) ∘ₗ
        tensorMap P (idS α) ∘ₗ reindexChan (Equiv.prodComm α β)) := by
    intro Λ P; rw [← tensor_id_left_eq, tensorMap_comp]; rfl
  have hc1 : IsChannel (tensorMap Λ₂ P₁) := isChannel_tensor h2 hP1
  have hA : dnorm (tensorMap Λ₁ P₁ - tensorMap Λ₂ P₁) ≤ dnorm (Λ₁ - Λ₂) := by
    rw [e1 Λ₁ P₁, e1 Λ₂ P₁]
    calc _ ≤ dnorm (tensorMap Λ₁ (idS β) - tensorMap Λ₂ (idS β)) :=
          dnorm_comp_le _ _ _ _ (isChannel_tensor isChannel_idS hP1)
            (isChannel_tensor h1 isChannel_idS) (isChannel_tensor h2 isChannel_idS) isChannel_idS
      _ = _ := dnorm_tensor_id_eq Λ₁ Λ₂ β h1 h2
  have hB : dnorm (tensorMap Λ₂ P₁ - tensorMap Λ₂ P₂) ≤ dnorm (P₁ - P₂) := by
    rw [e2 Λ₂ P₁, e2 Λ₂ P₂]
    have : tensorMap Λ₂ (idS β) ∘ₗ (reindexChan (Equiv.prodComm β α) ∘ₗ
        tensorMap P₁ (idS α) ∘ₗ reindexChan (Equiv.prodComm α β)) =
        (tensorMap Λ₂ (idS β) ∘ₗ reindexChan (Equiv.prodComm β α)) ∘ₗ tensorMap P₁ (idS α) ∘ₗ
          reindexChan (Equiv.prodComm α β) := by simp only [LinearMap.comp_assoc]
    have this2 : tensorMap Λ₂ (idS β) ∘ₗ (reindexChan (Equiv.prodComm β α) ∘ₗ
        tensorMap P₂ (idS α) ∘ₗ reindexChan (Equiv.prodComm α β)) =
        (tensorMap Λ₂ (idS β) ∘ₗ reindexChan (Equiv.prodComm β α)) ∘ₗ tensorMap P₂ (idS α) ∘ₗ
          reindexChan (Equiv.prodComm α β) := by simp only [LinearMap.comp_assoc]
    rw [this, this2]
    calc _ ≤ dnorm (tensorMap P₁ (idS α) - tensorMap P₂ (idS α)) :=
          dnorm_comp_le _ _ _ _ (isChannel_comp' (isChannel_tensor h2 isChannel_idS)
            (isChannel_reindex _)) (isChannel_tensor hP1 isChannel_idS)
            (isChannel_tensor hP2 isChannel_idS) (isChannel_reindex _)
      _ = _ := dnorm_tensor_id_eq P₁ P₂ α hP1 hP2
  calc _ ≤ dnorm (tensorMap Λ₁ P₁ - tensorMap Λ₂ P₁) + dnorm (tensorMap Λ₂ P₁ - tensorMap Λ₂ P₂) :=
        dnorm_tri (isChannel_tensor h1 hP1) hc1 (isChannel_tensor h2 hP2)
    _ ≤ _ := add_le_add hA hB

lemma dnorm_piMap_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (Λ₁ Λ₂ : Superop α α)
    (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    ∀ L : ℕ, dnorm (piMap (fun _ : Fin L => Λ₁) - piMap (fun _ : Fin L => Λ₂)) ≤
      L * dnorm (Λ₁ - Λ₂)
  | 0 => by
      rw [piMap_zero, piMap_zero]
      simp only [CharP.cast_eq_zero, zero_mul]
      exact dnorm_self _
  | L + 1 => by
      rw [piMap_succ, piMap_succ]
      calc _ ≤ dnorm (tensorMap Λ₁ (piMap (fun _ : Fin L => Λ₁)) -
            tensorMap Λ₂ (piMap (fun _ : Fin L => Λ₂))) :=
            dnorm_comp_le _ _ _ _ (isChannel_reindex _)
              (isChannel_tensor h1 (isChannel_piMap' h1))
              (isChannel_tensor h2 (isChannel_piMap' h2)) (isChannel_reindex _)
        _ ≤ dnorm (Λ₁ - Λ₂) + dnorm (piMap (fun _ : Fin L => Λ₁) - piMap (fun _ : Fin L => Λ₂)) :=
            dnorm_tensor_le _ _ _ _ h1 h2 (isChannel_piMap' h1) (isChannel_piMap' h2)
        _ ≤ dnorm (Λ₁ - Λ₂) + L * dnorm (Λ₁ - Λ₂) := add_le_add le_rfl (dnorm_piMap_le Λ₁ Λ₂ h1 h2 L)
        _ = ((L + 1 : ℕ) : ℝ) * dnorm (Λ₁ - Λ₂) := by push_cast; ring

variable {n m : ℕ}

lemma isChannel_layer {L : ℕ} {Λ : Superop (Bits n × Bits m) (Bits n × Bits m)} (h : IsChannel Λ) :
    IsChannel (layer (L := L) Λ) := by
  unfold layer
  exact isChannel_comp' (isChannel_reindex _) (isChannel_comp'
    (isChannel_tensor (isChannel_piMap' h) isChannel_idS) (isChannel_reindex _))

lemma dnorm_layer_le (L : ℕ) (Λ₁ Λ₂ : Superop (Bits n × Bits m) (Bits n × Bits m))
    (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    dnorm (layer (L := L) Λ₁ - layer (L := L) Λ₂) ≤ L * dnorm (Λ₁ - Λ₂) := by
  unfold layer
  calc _ ≤ dnorm (tensorMap (piMap fun _ : Fin L => Λ₁) (idS (Bits n × Bits m)) -
        tensorMap (piMap fun _ : Fin L => Λ₂) (idS (Bits n × Bits m))) :=
        dnorm_comp_le _ _ _ _ (isChannel_reindex _)
          (isChannel_tensor (isChannel_piMap' h1) isChannel_idS)
          (isChannel_tensor (isChannel_piMap' h2) isChannel_idS) (isChannel_reindex _)
    _ = dnorm (piMap (fun _ : Fin L => Λ₁) - piMap (fun _ : Fin L => Λ₂)) :=
        dnorm_tensor_id_eq _ _ _ (isChannel_piMap' h1) (isChannel_piMap' h2)
    _ ≤ _ := dnorm_piMap_le Λ₁ Λ₂ h1 h2 L

lemma stage2_eq (Θs : Bits n → ℂ) (L : ℕ) (w : ℝ) (Rec : Superop (QI n L × Bits n) (Bits n))
    (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    stage2 Θs L w Rec Λ 0 0 = recOD Rec ∘ₗ layer Λ ∘ₗ conjChan (aggU w) ∘ₗ
      layer Λ ∘ₗ encOD Θs L := by
  unfold stage2
  rw [zPat_zero']
  have h1 : conjChan (1 : Matrix (Full n m L) (Full n m L) ℂ) = idS _ := by
    apply LinearMap.ext; intro X; simp [conjChan_apply]
  rw [h1]
  simp only [LinearMap.id_comp, LinearMap.comp_id]

lemma dnorm_stage2_le (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ) (w : ℝ) (ord : List (Bits n))
    (Λ₁ Λ₂ : Superop (Bits n × Bits m) (Bits n × Bits m)) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    dnorm (stage2 Θs L w (seqRec Θs ord L) Λ₁ 0 0 - stage2 Θs L w (seqRec Θs ord L) Λ₂ 0 0) ≤
      2 * L * dnorm (Λ₁ - Λ₂) := by
  rw [stage2_eq, stage2_eq]
  have hA : IsChannel (recOD (m := m) (seqRec Θs ord L)) :=
    isChannel_tensor (isChannel_seqRec Θs hΘ ord L) (isChannel_ptraceLeft (a := Bits m) (c := QR m L))
  have hB : IsChannel (conjChan (aggU (n := n) (m := m) (L := L) w)) :=
    isChannel_conj _ (aggU_unitary w)
  have hC : IsChannel (encOD (m := m) Θs L) := isChannel_conj _ (encV_isom Θs hΘ)
  have l1 := isChannel_layer (L := L) h1
  have l2 := isChannel_layer (L := L) h2
  set A := recOD (m := m) (seqRec Θs ord L)
  set B := conjChan (aggU (n := n) (m := m) (L := L) w)
  set C := encOD (m := m) Θs L
  have hmid : IsChannel (A ∘ₗ layer Λ₁ ∘ₗ B ∘ₗ layer Λ₂ ∘ₗ C) :=
    isChannel_comp' hA (isChannel_comp' l1 (isChannel_comp' hB (isChannel_comp' l2 hC)))
  have d1 : dnorm (A ∘ₗ layer Λ₁ ∘ₗ B ∘ₗ layer Λ₁ ∘ₗ C - A ∘ₗ layer Λ₁ ∘ₗ B ∘ₗ layer Λ₂ ∘ₗ C) ≤
      dnorm (layer (L := L) Λ₁ - layer Λ₂) := by
    have := dnorm_comp_le (A ∘ₗ layer Λ₁ ∘ₗ B) (layer (L := L) Λ₁) (layer Λ₂) C
      (isChannel_comp' hA (isChannel_comp' l1 hB)) l1 l2 hC
    simpa only [LinearMap.comp_assoc] using this
  have d2 : dnorm (A ∘ₗ layer Λ₁ ∘ₗ B ∘ₗ layer Λ₂ ∘ₗ C - A ∘ₗ layer Λ₂ ∘ₗ B ∘ₗ layer Λ₂ ∘ₗ C) ≤
      dnorm (layer (L := L) Λ₁ - layer Λ₂) := by
    have := dnorm_comp_le A (layer (L := L) Λ₁) (layer Λ₂) (B ∘ₗ layer Λ₂ ∘ₗ C) hA l1 l2
      (isChannel_comp' hB (isChannel_comp' l2 hC))
    simpa only [LinearMap.comp_assoc] using this
  have dl := dnorm_layer_le L Λ₁ Λ₂ h1 h2
  calc _ ≤ dnorm (A ∘ₗ layer Λ₁ ∘ₗ B ∘ₗ layer Λ₁ ∘ₗ C - A ∘ₗ layer Λ₁ ∘ₗ B ∘ₗ layer Λ₂ ∘ₗ C) +
        dnorm (A ∘ₗ layer Λ₁ ∘ₗ B ∘ₗ layer Λ₂ ∘ₗ C - A ∘ₗ layer Λ₂ ∘ₗ B ∘ₗ layer Λ₂ ∘ₗ C) :=
        dnorm_tri (isChannel_comp' hA (isChannel_comp' l1 (isChannel_comp' hB
          (isChannel_comp' l1 hC)))) hmid
          (isChannel_comp' hA (isChannel_comp' l2 (isChannel_comp' hB (isChannel_comp' l2 hC))))
    _ ≤ L * dnorm (Λ₁ - Λ₂) + L * dnorm (Λ₁ - Λ₂) := add_le_add (d1.trans dl) (d2.trans dl)
    _ = 2 * L * dnorm (Λ₁ - Λ₂) := by ring

lemma realizes_layer_gen {T L : ℕ}
    {F : Superop (Bits n × Bits m) (Bits n × Bits m) → Superop (Bits n × Bits m) (Bits n × Bits m)}
    (h : Realizes T F) : Realizes (L * T) (fun Λ => layer (L := L) (F Λ)) := by
  have h1 := realizes_piMap h L
  have h2 := realizes_tensor_id (Bits n × Bits m) h1
  have h3 := realizes_pre_post h2 (isChannel_reindex (eBlocks n m L))
    (isChannel_reindex (eBlocks n m L).symm)
  refine realizes_congr ?_ h3
  intro Λ _
  rfl

lemma realizes_stage2_gen (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ) (w : ℝ)
    (ord : List (Bits n)) {T : ℕ}
    {F : Superop (Bits n × Bits m) (Bits n × Bits m) → Superop (Bits n × Bits m) (Bits n × Bits m)}
    (h : Realizes T F) :
    Realizes (L * T + L * T) (fun Λ => stage2 Θs L w (seqRec Θs ord L) (F Λ) 0 0) := by
  have hl := realizes_layer_gen (L := L) h
  have h1 := realizes_pre_post hl (isChannel_conj _ (encV_isom (m := m) (L := L) Θs hΘ))
    (isChannel_conj _ (aggU_unitary (n := n) (m := m) (L := L) w))
  have h2 := realizes_pre_post hl isChannel_idS
    (isChannel_tensor (isChannel_seqRec Θs hΘ ord L)
      (isChannel_ptraceLeft (a := Bits m) (c := QR m L)))
  have h3 := realizes_comp h1 h2
  refine realizes_congr ?_ h3
  intro Λ _
  rw [stage2_eq]
  simp only [LinearMap.comp_id, LinearMap.comp_assoc]
  rfl

lemma realizes_pow {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {O : Type} [Fintype O]
    [DecidableEq O] [Nonempty O] {F : Superop O O → Superop S S} (h : Realizes 1 F) :
    ∀ J : ℕ, Realizes J (fun Λ => F Λ ^ J)
  | 0 => realizes_congr (fun Λ _ => (pow_zero (F Λ)).symm) (realizes_const (idS S) isChannel_idS)
  | J + 1 => by
      have := realizes_comp (realizes_pow h J) h
      refine realizes_congr ?_ this
      intro Λ _
      rw [pow_succ']
      rfl

end W94Q


namespace W94R
open W94 W94F W94C2 W94B W94L W94P W94Q

lemma isChannel_dephase (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : IsChannel (dephase s) := by
  let a : ℂ := ((Real.sqrt (1 - s) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt s : ℝ) : ℂ)
  let K : Fin 2 → Matrix Bool Bool ℂ := ![a • 1, b • pZ]
  have ha : (a * star a : ℂ) = ((1 - s : ℝ) : ℂ) := by
    simp only [a, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hb : (b * star b : ℂ) = ((s : ℝ) : ℂ) := by
    simp only [b, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have hK : dephase s = krausMap K := by
    apply LinearMap.ext; intro X
    ext i j
    simp only [dephase, LinearMap.add_apply, LinearMap.smul_apply, idS, LinearMap.id_apply,
      conjChan_apply, krausMap_apply, Fin.sum_univ_two, K, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.conjTranspose_one, smul_smul]
    rw [mul_comm (star a) a, mul_comm (star b) b, ha, hb]
  rw [hK]
  apply isChannel_of
  unfold KComplete
  rw [Fin.sum_univ_two]
  simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_one, Matrix.one_mul]
  rw [ha, hb]
  ext i j
  cases i <;> cases j <;>
    simp [pZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> ring

lemma dephase_comp (s q : ℝ) : dephase s ∘ₗ dephase q = dephase (s + q - 2 * s * q) := by
  apply LinearMap.ext; intro X
  ext i j
  simp only [dephase, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, idS,
    LinearMap.id_apply, conjChan_apply, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  cases i <;> cases j <;>
    simp [pZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply] <;> push_cast <;> ring

lemma iidOn_comp {n m : ℕ} (Φ Ψ : Superop Bool Bool) :
    iidOn Φ n m ∘ₗ iidOn Ψ n m = iidOn (Φ ∘ₗ Ψ) n m := by
  unfold iidOn
  rw [tensorMap_comp, ← piMap_comp, ← piMap_comp]

lemma isChannel_iidOn {n m : ℕ} {Φ : Superop Bool Bool} (h : IsChannel Φ) :
    IsChannel (iidOn Φ n m) := by
  unfold iidOn
  exact isChannel_tensor (isChannel_piMap' h) (isChannel_piMap' h)

lemma fracU_unitary' {n m : ℕ} (f : Bits n → Bits m) (θ : ℝ) :
    (fracOracleU f θ)ᴴ * fracOracleU f θ = 1 := by
  apply diag_unitary
  intro xy
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have : (starRingEnd ℂ) (-(θ : ℂ) * Complex.I * (dotB (f xy.1) xy.2 : ℂ)) +
      -(θ : ℂ) * Complex.I * (dotB (f xy.1) xy.2 : ℂ) = 0 := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [this, Complex.exp_zero]

lemma isChannel_twoSidedFrac {n m : ℕ} (f : Bits n → Bits m) (θ pθ : ℝ) (h0 : 0 ≤ pθ)
    (h1 : pθ ≤ 1) : IsChannel (twoSidedFrac f θ pθ) := by
  unfold twoSidedFrac fracOracle
  have hd := isChannel_iidOn (n := n) (m := m) (isChannel_depol pθ h0 h1)
  exact isChannel_comp' hd (isChannel_comp' (isChannel_conj _ (fracU_unitary' f θ)) hd)

lemma limsup_add_vanish (u v : ℕ → EReal) (hv : Tendsto v atTop (𝓝 0)) :
    limsup (u + v) atTop = limsup u atTop := by
  have hls : limsup v atTop = 0 := hv.limsup_eq
  have hli : liminf v atTop = 0 := hv.liminf_eq
  apply le_antisymm
  · calc limsup (u + v) atTop ≤ limsup u atTop + limsup v atTop :=
          EReal.limsup_add_le (Or.inr (by rw [hls]; simp)) (Or.inr (by rw [hls]; simp))
      _ = limsup u atTop := by rw [hls, add_zero]
  · calc limsup u atTop = limsup u atTop + liminf v atTop := by rw [hli, add_zero]
      _ ≤ limsup (u + v) atTop := EReal.le_limsup_add

lemma decay_half (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n) : decayRate (fun n => ϵ n / 2) = decayRate ϵ := by
  unfold decayRate
  have hv : ∀ n : ℕ, ((Real.logb 2 (1 / (ϵ n / 2)) / n : ℝ) : EReal) =
      ((Real.logb 2 (1 / ϵ n) / n : ℝ) : EReal) + ((1 / n : ℝ) : EReal) := by
    intro n
    rw [← EReal.coe_add]; congr 1
    have h1 : (1 : ℝ) / (ϵ n / 2) = 2 * (1 / ϵ n) := by field_simp
    rw [h1, Real.logb_mul (by norm_num) (by have := hϵ n; positivity), Real.logb_self_eq_one (by norm_num)]
    ring
  simp only [hv]
  have hvt : Tendsto (fun n : ℕ => ((1 / n : ℝ) : EReal)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 := EReal.tendsto_coe.mpr h1
    simpa using h2
  exact limsup_add_vanish _ _ hvt

end W94R


namespace W94S
open W94 W94F W94C2 W94B W94L W94P W94Q W94R

set_option maxHeartbeats 1000000 in
theorem step4a {n mm : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (ord : List (Bits n)) (p ε : ℝ)
    (hp0 : 0 ≤ p) (hp34 : p < 3 / 4) (hε : 0 < ε)
    (hdist : ∀ f : Bits n → Bits mm,
      dnorm (iidDistilled Θs ord p (ε / 2) (iidDepolOracle p f) - boolOracle f) ≤ ε / 2)
    (Lt : ℕ) (hc : Liid p (matchedPower Θs) mm (ε / 2) ≤ Lt) (J : ℕ) (hJ : 1 ≤ J)
    (hθ : Real.pi / J * (8 * (mm : ℝ) * ((n : ℝ) + mm) * p * (Lt : ℝ)) ≤ 3 * ε) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A),
      ∃ P : ODProtocol (Bits n × Bits mm) A (2 * J * Lt),
        P.Distills (fun f => twoSidedFrac f (Real.pi / J) (p / (2 * J))) (fun f => boolOracle f)
          Set.univ ε := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set Lq := Liid p (matchedPower Θs) mm (ε / 2) with hLq
  set w := matchedPower Θs * Lq / 2 with hw
  set θ := Real.pi / J with hθdef
  set pθ := p / (2 * J) with hpθ
  have hpθ0 : 0 ≤ pθ := by positivity
  have hpθ1 : pθ ≤ 1 := by
    rw [hpθ, div_le_one (by positivity)]; linarith
  set x := 2 * pθ / 3 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxp : x = p / (3 * J) := by rw [hx, hpθ]; field_simp
  have hx4 : x ≤ 1 / 4 := by
    rw [hxp, div_le_iff₀ (by positivity)]; nlinarith
  set q := 4 * pθ / 3 * (1 - 2 * pθ / 3) with hq
  have hqx : q = 2 * x * (1 - x) := by rw [hq, hx]; ring
  have hq0 : 0 ≤ q := by rw [hqx]; nlinarith
  have hq1 : q ≤ 1 / 2 := by rw [hqx]; nlinarith [sq_nonneg (1 - 2 * x)]
  set c := 1 - 2 * q with hcdef
  have hcx : c = (1 - 2 * x) ^ 2 := by rw [hcdef, hqx]; ring
  have hc0 : 0 < c := by rw [hcx]; have : 0 < 1 - 2 * x := by linarith
                         positivity
  have hcJ0 : 0 < c ^ J := pow_pos hc0 J
  have hcJ1 : c ^ J ≤ 1 := pow_le_one₀ hc0.le (by rw [hcdef]; linarith)
  have hbern : 1 - 4 * p / 3 ≤ c ^ J := by
    rw [hcx, ← pow_mul]
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * x) by linarith) (2 * J)
    have h2 : (2 * J : ℕ) * (2 * x) = 4 * p / 3 := by
      push_cast; rw [hx, hpθ]; field_simp; ring
    have h3 : (1 : ℝ) + ((2 * J : ℕ) : ℝ) * -(2 * x) = 1 - 4 * p / 3 := by
      rw [mul_neg, h2]; ring
    rw [h3] at h1
    have h4 : (1 + -(2 * x)) = 1 - 2 * x := by ring
    rw [h4] at h1
    exact h1
  set qJ := (1 - (1 - 2 * q) ^ J) / 2 with hqJ
  have hqJ' : 1 - 2 * qJ = c ^ J := by rw [hqJ, hcdef]; ring
  have hqJ0 : 0 ≤ qJ := by rw [hqJ]; rw [← hcdef]; linarith
  have hqJ1 : qJ ≤ 1 := by rw [hqJ]; rw [← hcdef]; linarith
  set s := (1 - (1 - 4 * p / 3) / c ^ J) / 2 with hs
  have hrat0 : 0 ≤ (1 - 4 * p / 3) / c ^ J := div_nonneg (by linarith) hcJ0.le
  have hrat1 : (1 - 4 * p / 3) / c ^ J ≤ 1 := by rw [div_le_one hcJ0]; exact hbern
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hsq : s + qJ - 2 * s * qJ = 2 * p / 3 := by
    have : s + qJ - 2 * s * qJ = (1 - (1 - 2 * s) * (1 - 2 * qJ)) / 2 := by ring
    rw [this, hqJ']
    have h1 : 1 - 2 * s = (1 - 4 * p / 3) / c ^ J := by rw [hs]; ring
    rw [h1, div_mul_cancel₀ _ hcJ0.ne']
    ring
  -- realization
  have hdeph_s : IsChannel (iidOn (dephase s) n mm) := isChannel_iidOn (isChannel_dephase s hs0 hs1)
  have hpow := realizes_pow (realizes_stage1 (n := n) (m := mm)) J
  have hG : Realizes J (fun Λ : Superop (Bits n × Bits mm) (Bits n × Bits mm) =>
      iidOn (dephase s) n mm ∘ₗ stage1All n mm Λ ^ J) :=
    realizes_congr (fun Λ _ => by rw [LinearMap.comp_id])
      (realizes_pre_post hpow isChannel_idS hdeph_s)
  have hS := realizes_stage2_gen Θs hΘ Lq w ord hG
  have hle : Lq * J + Lq * J ≤ 2 * J * Lt := by nlinarith [Nat.mul_le_mul_right J hc]
  have hR := realizes_cast (show Lq * J + Lq * J + (2 * J * Lt - (Lq * J + Lq * J)) = 2 * J * Lt
    by omega) (realizes_pad hS (2 * J * Lt - (Lq * J + Lq * J)))
  obtain ⟨A, iA, dA, P, hP⟩ := extract_OD hR
  refine ⟨A, iA, dA, P, ?_⟩
  intro f _
  have hΛ : IsChannel (twoSidedFrac f θ pθ) := isChannel_twoSidedFrac f θ pθ hpθ0 hpθ1
  show dnorm (P.run (twoSidedFrac f θ pθ) - boolOracle f) ≤ ε
  rw [hP _ hΛ]
  set Λ1 := stage1All n mm (twoSidedFrac f θ pθ) with hΛ1
  have hΛ1c : IsChannel Λ1 := realizes_isChannel (realizes_stage1 (n := n) (m := mm)) hΛ
  set δ := 4 * mm * (n + mm) * pθ * θ / 3 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have h48 : dnorm (Λ1 - iidOn (dephase q) n mm ∘ₗ fracOracle f θ) ≤ δ :=
    lemma_48 f θ pθ (by positivity) hpθ0 hpθ1
  have h47 := lemma_47 J hJ f Λ1 hΛ1c q δ hq0 hq1 hδ0 h48
  have hpowc : IsChannel (Λ1 ^ J) := realizes_isChannel (realizes_pow
    (realizes_stage1 (n := n) (m := mm)) J) hΛ
  have hDq : IsChannel (iidOn (dephase qJ) n mm ∘ₗ boolOracle f) :=
    isChannel_comp' (isChannel_iidOn (isChannel_dephase qJ hqJ0 hqJ1)) (isChannel_bool f)
  have hDdeph : iidOn (dephase s) n mm ∘ₗ (iidOn (dephase qJ) n mm ∘ₗ boolOracle f) =
      iidOn (dephase (2 * p / 3)) n mm ∘ₗ boolOracle f := by
    rw [← LinearMap.comp_assoc, iidOn_comp, dephase_comp, hsq]
  have hpad : dnorm (iidOn (dephase s) n mm ∘ₗ Λ1 ^ J -
      iidOn (dephase (2 * p / 3)) n mm ∘ₗ boolOracle f) ≤ J * δ := by
    rw [← hDdeph]
    have := dnorm_comp_le (iidOn (dephase s) n mm) (Λ1 ^ J)
      (iidOn (dephase qJ) n mm ∘ₗ boolOracle f) (idS _) hdeph_s hpowc hDq isChannel_idS
    simp only [LinearMap.comp_id] at this
    exact this.trans h47
  have hGc : IsChannel (iidOn (dephase s) n mm ∘ₗ Λ1 ^ J) := isChannel_comp' hdeph_s hpowc
  have hD2c : IsChannel (iidOn (dephase (2 * p / 3)) n mm ∘ₗ boolOracle f) :=
    isChannel_comp' (isChannel_iidOn (isChannel_dephase _ (by positivity) (by linarith)))
      (isChannel_bool f)
  have hst := dnorm_stage2_le Θs hΘ Lq w ord _ _ hGc hD2c
  -- the ideal two-stage channel
  have hcor : stage1All n mm (iidDepolOracle p f) = iidOn (dephase (2 * p / 3)) n mm ∘ₗ boolOracle f := by
    unfold iidDepolOracle boolOracle
    apply corollary_8_2 n mm (boolOracleU f) _ _ p hp0 (by linarith)
    · rw [Matrix.mem_unitaryGroup_iff']; exact boolU_unitary f
    · intro i j hij; simp [boolOracleU, Matrix.diagonal_apply_ne _ hij]
  have hid : stage2 Θs Lq w (seqRec Θs ord Lq) (iidOn (dephase (2 * p / 3)) n mm ∘ₗ boolOracle f) 0 0 =
      iidDistilled Θs ord p (ε / 2) (iidDepolOracle p f) := by
    rw [← hcor, stage2_eq]; unfold iidDistilled; rw [twoStage_eq]
  rw [hid] at hst
  have hiidc : IsChannel (iidDistilled Θs ord p (ε / 2) (iidDepolOracle p f)) :=
    realizes_isChannel (realizes_twoStage (m := mm) Θs hΘ Lq w ord) (isChannel_iidDepol p hp0 (by linarith) f)
  have hfinc : IsChannel (stage2 Θs Lq w (seqRec Θs ord Lq) (iidOn (dephase s) n mm ∘ₗ Λ1 ^ J) 0 0) :=
    realizes_isChannel hS hΛ
  have htri := dnorm_tri hfinc hiidc (isChannel_bool f)
  have hbound : 2 * (Lq : ℝ) * (J * δ) ≤ ε / 2 := by
    have hLq : (Lq : ℝ) ≤ Lt := by exact_mod_cast hc
    have hJδ : (J : ℝ) * δ = Real.pi * (mm * (n + mm) * p) * 2 / (3 * J) := by
      rw [hδ, hpθ, hθdef]; field_simp; ring
    have hθ' : Real.pi * (mm * (n + mm) * p) * Lt / J ≤ 3 * ε / 8 := by
      have : Real.pi / J * (8 * (mm : ℝ) * ((n : ℝ) + mm) * p * (Lt : ℝ)) =
          8 * (Real.pi * (mm * (n + mm) * p) * Lt / J) := by field_simp
      rw [this] at hθ; linarith only [hθ]
    have hnn : 0 ≤ Real.pi * (mm * (n + mm) * p) * 2 / (3 * J) := by positivity
    rw [hJδ]
    calc 2 * (Lq : ℝ) * (Real.pi * (mm * (n + mm) * p) * 2 / (3 * J))
        ≤ 2 * (Lt : ℝ) * (Real.pi * (mm * (n + mm) * p) * 2 / (3 * J)) := by
          apply mul_le_mul_of_nonneg_right _ hnn; linarith only [hLq]
      _ = 4 / 3 * (Real.pi * (mm * (n + mm) * p) * Lt / J) := by field_simp; ring
      _ ≤ 4 / 3 * (3 * ε / 8) := mul_le_mul_of_nonneg_left hθ' (by norm_num)
      _ = ε / 2 := by ring
  have h2L : (0 : ℝ) ≤ 2 * (Lq : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hst' := hst.trans (mul_le_mul_of_nonneg_left hpad h2L)
  linarith only [htri, hst', hbound, hdist f]

end W94S


open W94 W94F W94C2 W94B W94L W94P W94Q W94R W94S

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1)
    (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < pth γ ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : ℕ, 1 ≤ J →
      Real.pi / J * (8 * (m n) * (n + m n) * p *
        Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (24 * (m n) / ϵ n))) ≤ 3 * ϵ n →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A),
        ∃ P : ODProtocol (Bits n × Bits (m n)) A
          (2 * J * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
            Real.log (24 * (m n) / ϵ n))),
          P.Distills (fun f => twoSidedFrac f (Real.pi / J) (p / (2 * J)))
            (fun f => boolOracle f) Set.univ (ϵ n) := by
  set ε2 : ℕ → ℝ := fun n => ϵ n / 2 with hε2def
  have hε2 : ∀ n, 0 < ε2 n ∧ ε2 n < 1 := fun n => by
    have h1 := (hϵ n).1; have h2 := (hϵ n).2
    exact ⟨by simp only [ε2]; positivity, by simp only [ε2]; linarith⟩
  have hν2 : decayRate ε2 = (ν : EReal) := by
    rw [hε2def, decay_half ϵ (fun n => (hϵ n).1)]; exact hν
  obtain ⟨-, hcase⟩ := theorem_1b γ hγ0 hγ1 ε2 hε2 ν hν2 m hm1 hm p hp0 hp
  have hp34 : p < 3 / 4 := lt_of_lt_of_le hp (pth_le _ _)
  have hlog : ∀ n, Real.log (12 * (m n) / ε2 n) = Real.log (24 * (m n) / ϵ n) := by
    intro n
    congr 1
    show 12 * (m n : ℝ) / (ϵ n / 2) = 24 * (m n) / ϵ n
    have := (hϵ n).1
    field_simp
    ring
  rcases hcase with ⟨n₀, hn₀⟩ | ⟨n₀, hn₀⟩
  · obtain ⟨h3a, h3b, h3c⟩ := alpha3_props γ hγ0
    obtain ⟨n₁, hn₁⟩ := theorem_6 (alpha3 γ) h3a h3b (fun _ => 1) xi_one
    refine ⟨max n₀ n₁, fun n hn J hJ hθ => ?_⟩
    obtain ⟨hd, hcount⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
    have hunit := (hn₁ n (le_trans (le_max_right _ _) hn)).1
    obtain ⟨ord, hord⟩ := exists_admissible n (Nat.floor ((1 / 2 - alpha3 γ) * n))
    rw [hlog n] at hcount
    exact step4a _ hunit ord p (ϵ n) hp0 hp34 (hϵ n).1 (hd ord hord) _ (Nat.le_of_mul_le_mul_left hcount (by norm_num)) J hJ hθ
  · refine ⟨n₀, fun n hn J hJ hθ => ?_⟩
    obtain ⟨hd, hcount⟩ := hn₀ n hn
    obtain ⟨ord, hord⟩ := exists_admissible n n
    rw [hlog n] at hcount
    exact step4a _ (c2_unit n _) ord p (ϵ n) hp0 hp34 (hϵ n).1 (hd ord hord) _ (Nat.le_of_mul_le_mul_left hcount (by norm_num)) J hJ hθ

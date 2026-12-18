-- Prove2me | solution 1 for OracleDistill.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:45:17.305484+00:00
-- url     : https://prove2.me/submissions/9bcb698f-04bf-4e2e-83c3-1445d4e19410

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace L10Lib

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

/-- The diagonal matrices form a submodule. -/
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

end L10Lib



namespace L10Lib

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

end L10Lib

/-- **Lemma 10** (Equivalent noise channel before recovery; arXiv:2609.31596v1, Lemma 10, p. 37).
Suppose each noisy oracle factorizes as `Õ^{adv,Z}_f = E^Z_f ∘ O_f`, where `E^Z_f` is a channel on
the index register admitting a Kraus representation in which each Kraus operator is a linear
combination of `Z` strings. Then for all response error patterns `τ` and `σ`, the distilled oracle
(B24) equals `Ô^{τ,σ}_f = Rec_OD ∘ ((E^Z_f)²)^{⊗L} ∘ Z^σ ∘ O_f^{⊗L} ∘ Agg ∘ Z^τ ∘ O_f^{⊗L} ∘ Enc_OD`
(B25), where `(E^Z_f)² = E^Z_f ∘ E^Z_f` acts on the index register of each query block.

Stated for every recovery map `Rec_I`, every threshold `w*` and every seed. -/
theorem solution {n m : ℕ} (Θs : Bits n → ℂ) (L : ℕ) (w : ℝ)
    (Rec : Superop (QI n L × Bits n) (Bits n)) (EZ : Superop (Bits n) (Bits n))
    (hEZ : IsChannel EZ) (j : ℕ) (K : Fin j → Matrix (Bits n) (Bits n) ℂ)
    (hK : EZ = krausMap K) (hKZ : ∀ i, K i ∈ zSpan n n) (f : Bits n → Bits m)
    (τ σ : Fin L → Bits m) :
    stage2 Θs L w Rec (idxNoisyOracle EZ f) τ σ =
      genDistilled Θs L w (piMap fun _ : Fin L => EZ ∘ₗ EZ) Rec τ σ f := by
  open L10Lib in
  have hKd : ∀ i, K i = diagonal (fun z => K i z z) := fun i => zSpan_diag (K i) (hKZ i)
  -- the noisy oracle as a Kraus map with diagonal operators
  have hnoisy : idxNoisyOracle EZ f = krausMap (fun i => diagonal
      (fun zw : Bits n × Bits m => K i zw.1 zw.1 * sgn (f zw.1) zw.2)) := by
    unfold idxNoisyOracle boolOracle
    rw [hK, tensorMap_krausMap_id, krausMap_comp_conjChan]
    congr 1; funext i
    unfold boolOracleU
    ext ⟨z, w'⟩ ⟨z', w''⟩
    rw [Matrix.mul_diagonal, kroneckerMap_apply, Matrix.diagonal_apply]
    conv_lhs => rw [hKd i]
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : z = z' <;> by_cases h2 : w' = w'' <;> simp [h1, h2]
  have horacle : boolOracle f = krausMap (fun _ : Unit => diagonal
      (fun zw : Bits n × Bits m => sgn (f zw.1) zw.2)) := by
    unfold boolOracle boolOracleU; exact conjChan_eq_krausMap _
  have hlayN : layer (L := L) (idxNoisyOracle EZ f) = krausMap (fun κ : Fin L → Fin j =>
      diagonal fun F : Full n m L => ∏ l, (K (κ l) (F.1.1 l) (F.1.1 l) * sgn (f (F.1.1 l)) (F.2.1 l))) := by
    rw [hnoisy, layer_kraus]
    congr 1; funext κ
    exact layer_diag (fun i zw => K i zw.1 zw.1 * sgn (f zw.1) zw.2) κ
  have hlayO : layer (L := L) (boolOracle f) = conjChan (diagonal fun F : Full n m L =>
      ∏ l, sgn (f (F.1.1 l)) (F.2.1 l)) := by
    rw [horacle, layer_kraus, krausMap_unique]
    congr 1
    exact layer_diag (ι := Unit) (fun _ zw => sgn (f zw.1) zw.2) default
  have hEtot : onQI (n := n) (m := m) (piMap fun _ : Fin L => EZ ∘ₗ EZ) =
      krausMap (fun ρ : Fin L → Fin j × Fin j => diagonal fun F : Full n m L =>
        ∏ l, (K (ρ l).1 (F.1.1 l) (F.1.1 l) * K (ρ l).2 (F.1.1 l) (F.1.1 l))) := by
    unfold onQI
    rw [hK, krausMap_comp, piMap_krausMap (fun (_ : Fin L) (q : Fin j × Fin j) => K q.1 * K q.2),
      tensorMap_krausMap_id, tensorMap_krausMap_id]
    congr 1; funext ρ
    ext ⟨⟨q, x⟩, ⟨r, y⟩⟩ ⟨⟨q', x'⟩, ⟨r', y'⟩⟩
    simp only [kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply]
    have hprod : ∀ l, (K (ρ l).1 * K (ρ l).2) (q l) (q' l) =
        if q l = q' l then K (ρ l).1 (q l) (q l) * K (ρ l).2 (q l) (q l) else 0 := by
      intro l
      rw [hKd (ρ l).1, hKd (ρ l).2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      simp only [Matrix.diagonal_apply, if_true]
    simp_rw [hprod]
    by_cases hq : q = q'
    · subst hq
      simp only [if_true, Finset.prod_ite_eq, implies_true]
      by_cases hx : x = x' <;> by_cases hr : r = r' <;> by_cases hy : y = y' <;> simp [hx, hr, hy]
    · have : ∃ l, q l ≠ q' l := by
        by_contra hc; push_neg at hc; exact hq (funext hc)
      obtain ⟨l, hl⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])]
      simp [hq]
  unfold stage2 genDistilled encOD
  rw [hlayN, hlayO, hEtot]
  congr 1
  simp only [conjChan_comp_conjChan, krausMap_comp_conjChan, conjChan_comp_krausMap, krausMap_comp]
  let e : (Fin L → Fin j) × (Fin L → Fin j) ≃ (Fin L → Fin j × Fin j) :=
    (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Fin j) (fun _ => Fin j)).symm
  conv_rhs => rw [← krausMap_equiv e]
  congr 1
  funext q
  -- the matrix identity
  set D₁ : Matrix (Full n m L) (Full n m L) ℂ :=
    diagonal fun F => ∏ l, K (q.2 l) (F.1.1 l) (F.1.1 l) with hD₁
  set D₂ : Matrix (Full n m L) (Full n m L) ℂ :=
    diagonal fun F => ∏ l, K (q.1 l) (F.1.1 l) (F.1.1 l) with hD₂
  set LO : Matrix (Full n m L) (Full n m L) ℂ :=
    diagonal fun F => ∏ l, sgn (f (F.1.1 l)) (F.2.1 l) with hLO
  have hN : ∀ κ : Fin L → Fin j, (diagonal fun F : Full n m L =>
      ∏ l, (K (κ l) (F.1.1 l) (F.1.1 l) * sgn (f (F.1.1 l)) (F.2.1 l))) =
      (diagonal fun F : Full n m L => ∏ l, K (κ l) (F.1.1 l) (F.1.1 l)) * LO := by
    intro κ
    rw [hLO, Matrix.diagonal_mul_diagonal]
    congr 1; funext F; rw [Finset.prod_mul_distrib]
  have hQ : (diagonal fun F : Full n m L =>
      ∏ l, (K (e q l).1 (F.1.1 l) (F.1.1 l) * K (e q l).2 (F.1.1 l) (F.1.1 l))) = D₂ * D₁ := by
    rw [hD₁, hD₂, Matrix.diagonal_mul_diagonal]
    congr 1; funext F; rw [Finset.prod_mul_distrib]; rfl
  rw [hN, hN, hQ, ← hD₁, ← hD₂]
  have c1 : ∀ D : QI n L → ℂ, Commute (diagonal fun F : Full n m L => D F.1.1) (zPat σ) := by
    intro D; unfold zPat; exact diag_comm _ _
  have c2 : ∀ D : QI n L → ℂ, Commute (diagonal fun F : Full n m L => D F.1.1) (zPat τ) := by
    intro D; unfold zPat; exact diag_comm _ _
  have c3 : ∀ D : QI n L → ℂ, Commute (diagonal fun F : Full n m L => D F.1.1) LO := by
    intro D; rw [hLO]; exact diag_comm _ _
  have c4 : ∀ D : QI n L → ℂ, Commute (diagonal fun F : Full n m L => D F.1.1) (aggU w) :=
    fun D => agg_comm w D
  have hd1 := c1 (fun Q => ∏ l, K (q.2 l) (Q l) (Q l))
  have hd2 := c2 (fun Q => ∏ l, K (q.2 l) (Q l) (Q l))
  have hd3 := c3 (fun Q => ∏ l, K (q.2 l) (Q l) (Q l))
  have hd4 := c4 (fun Q => ∏ l, K (q.2 l) (Q l) (Q l))
  have he1 := c1 (fun Q => ∏ l, K (q.1 l) (Q l) (Q l))
  rw [← hD₁] at hd1 hd2 hd3 hd4
  rw [← hD₂] at he1
  have k1 : ∀ X : Matrix (Full n m L) (Bits n × Bits m) ℂ,
      zPat (n := n) σ * (D₂ * X) = D₂ * (zPat (n := n) σ * X) := by
    intro X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show zPat (n := n) σ * D₂ = D₂ * zPat (n := n) σ from he1.eq.symm]
  have k2 : ∀ X : Matrix (Full n m L) (Bits n × Bits m) ℂ,
      zPat (n := n) τ * (D₁ * X) = D₁ * (zPat (n := n) τ * X) := by
    intro X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show zPat (n := n) τ * D₁ = D₁ * zPat (n := n) τ from hd2.eq.symm]
  have k3 : ∀ X : Matrix (Full n m L) (Bits n × Bits m) ℂ,
      aggU (n := n) (m := m) (L := L) w * (D₁ * X) = D₁ * (aggU (n := n) (m := m) (L := L) w * X) := by
    intro X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show aggU (n := n) (m := m) (L := L) w * D₁ = D₁ * aggU (n := n) (m := m) (L := L) w
        from hd4.eq.symm]
  have k4 : ∀ X : Matrix (Full n m L) (Bits n × Bits m) ℂ,
      LO * (D₁ * X) = D₁ * (LO * X) := by
    intro X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show LO * D₁ = D₁ * LO from hd3.eq.symm]
  have k5 : ∀ X : Matrix (Full n m L) (Bits n × Bits m) ℂ,
      zPat (n := n) σ * (D₁ * X) = D₁ * (zPat (n := n) σ * X) := by
    intro X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show zPat (n := n) σ * D₁ = D₁ * zPat (n := n) σ from hd1.eq.symm]
  simp only [Matrix.mul_assoc]
  rw [k1, k2, k3, k4, k5]


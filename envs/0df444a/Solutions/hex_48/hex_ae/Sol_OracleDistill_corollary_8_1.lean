-- Prove2me | solution 1 for OracleDistill.corollary_8_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:33:11.883198+00:00
-- url     : https://prove2.me/submissions/f0a63058-255f-4911-aeec-cd9e39bc79fd

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Theorems.hex_34.hex_3e.Thm_OracleDistill_lemma_8

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace C81Lib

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

/-! ## The repetition code -/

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

/-- the composite Kraus operator -/
noncomputable def Lop (k : ℕ) (s : Fin k → Fin 4) (M : Matrix (Bits k) (Bits k) ℂ) :
    Matrix (Bits k) (Bits k) ℂ :=
  Dk k s * (permMat (eThird k).symm *
    (((1 : Matrix (Fin k → Bool × Bool) (Fin k → Bool × Bool) ℂ) ⊗ₖ M) * permMat (eThird k)) * Vk k)

theorem stage1_krausMap (k : ℕ) {j : ℕ} (K : Fin j → Matrix (Bits k) (Bits k) ℂ) :
    stage1 k (krausMap K) = krausMap (fun p : (Fin k → Fin 4) × Fin j => Lop k p.1 (K p.2)) := by
  unfold stage1 onThird
  rw [recPow_eq, encPow_eq, reindexChan_eq, reindexChan_eq, tensorMap_id_krausMap,
    krausMap_comp_conjChan, conjChan_comp_krausMap, krausMap_comp_conjChan, krausMap_comp]
  rfl

theorem eThird_cw (k : ℕ) (x : Bits k) : eThird k (cw x) = (fun l => (x l, x l), x) := by
  simp [eThird, cw, Equiv.arrowProdEquivProdArrow_apply]

theorem eThird_symm_apply (k : ℕ) (u : Fin k → Bool × Bool) (z : Bits k) :
    (eThird k).symm (u, z) = fun l => (u l, z l) := rfl

theorem Lop_apply (k : ℕ) (s : Fin k → Fin 4) (M : Matrix (Bits k) (Bits k) ℂ) (x' x : Bits k) :
    Lop k s M x' x = ∑ z, Dk k s x' (fun l => ((x l, x l), z l)) * M z x := by
  unfold Lop
  simp only [← Matrix.mul_assoc]
  rw [mul_Vk_apply, mul_permMat_apply, eThird_cw]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun l => (x l, x l))]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_permMat_apply, eThird_symm_apply, kroneckerMap_apply]
    simp
  · intro u _ hu
    apply Finset.sum_eq_zero; intro z _
    rw [kroneckerMap_apply]; simp [Matrix.one_apply, hu]
  · simp

theorem repRecKraus_apply (s : Fin 4) (b x a : Bool) :
    repRecKraus s b ((x, x), xor x a) = if s = (if a then 3 else 0) ∧ b = x then 1 else 0 := by
  fin_cases s <;> cases b <;> cases x <;> cases a <;>
    simp [repRecKraus, repV, blkX, blkFlip, Matrix.mul_apply]

theorem Lop_pauli (k : ℕ) (s : Fin k → Fin 4) (a b : Bits k) :
    Lop k s (xStr a * zStr b) = if (∀ l, s l = if a l then 3 else 0) then zStr b else 0 := by
  ext x' x
  rw [Lop_apply]
  have hM : ∀ z, (xStr a * zStr b) z x = (if z = xorB x a then 1 else 0) * sgn b x := by
    intro z
    rw [zStr, Matrix.mul_diagonal]
    rfl
  simp only [hM, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have hD : Dk k s x' (fun l => ((x l, x l), xorB x a l)) =
      if ∀ l, s l = (if a l then 3 else 0) ∧ x' l = x l then 1 else 0 := by
    simp only [Dk, Matrix.of_apply, xorB]
    simp only [repRecKraus_apply]
    rw [Finset.prod_boole]
    simp
  rw [hD]
  by_cases hC : ∀ l, s l = if a l then 3 else 0
  · rw [if_pos hC]
    by_cases hx : x' = x
    · subst hx
      simp [hC, zStr, Matrix.diagonal_apply]
    · have : ¬ ∀ l, s l = (if a l then 3 else 0) ∧ x' l = x l := by
        intro h; apply hx; funext l; exact (h l).2
      rw [if_neg this, zStr, Matrix.diagonal_apply, if_neg hx, zero_mul]
  · have : ¬ ∀ l, s l = (if a l then 3 else 0) ∧ x' l = x l := by
      intro h; exact hC fun l => (h l).1
    rw [if_neg this, if_neg hC, zero_mul, Matrix.zero_apply]

noncomputable def LopLin (k : ℕ) (s : Fin k → Fin 4) :
    Matrix (Bits k) (Bits k) ℂ →ₗ[ℂ] Matrix (Bits k) (Bits k) ℂ where
  toFun M := Lop k s M
  map_add' M N := by
    unfold Lop
    rw [Matrix.kronecker_add]
    simp only [Matrix.add_mul, Matrix.mul_add]
  map_smul' c M := by
    unfold Lop
    rw [Matrix.kronecker_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]

theorem weight_le_orB {k : ℕ} (a b : Bits k) : weight b ≤ weight (orB a b) := by
  unfold weight
  apply Finset.card_le_card
  intro i
  simp [orB]
  intro h; simp [h]

theorem Lop_mem (k wP : ℕ) (s : Fin k → Fin 4) (M : Matrix (Bits k) (Bits k) ℂ)
    (hM : M ∈ pauliSpan k wP) : Lop k s M ∈ zSpan k wP := by
  have : pauliSpan k wP ≤ (zSpan k wP).comap (LopLin k s) := by
    unfold pauliSpan
    rw [Submodule.span_le]
    rintro M ⟨a, b, hw, rfl⟩
    show Lop k s (xStr a * zStr b) ∈ zSpan k wP
    rw [Lop_pauli]
    split_ifs
    · exact Submodule.subset_span ⟨b, le_trans (weight_le_orB a b) hw, rfl⟩
    · exact Submodule.zero_mem _
  exact this hM

theorem kc_stage1 (k : ℕ) {j : ℕ} (K : Fin j → Matrix (Bits k) (Bits k) ℂ) (hK : KComplete K) :
    KComplete (fun p : (Fin k → Fin 4) × Fin j => Lop k p.1 (K p.2)) := by
  have h1 : KComplete (fun i => ((1 : Matrix (Fin k → Bool × Bool) (Fin k → Bool × Bool) ℂ) ⊗ₖ K i)
      * permMat (eThird k)) :=
    kc_comp_isom _ _ (kc_one_kron K hK) (permMat_isom _)
  have h2 := kc_isom_comp (permMat (eThird k).symm) _ h1 (permMat_isom _)
  have h3 := kc_comp_isom _ (Vk k) h2 (Vk_isom k)
  have h4 := kc_comp (Dk k) _ (kc_pi (fun _ : Fin k => repRecKraus) (fun _ => kc_rep)) h3
  exact h4

end C81Lib



namespace C81Lib

theorem conjChan_comp_conjChan {a b c : Type} [Fintype a] [Fintype b] (V : Matrix c b ℂ)
    (W : Matrix b a ℂ) : conjChan V ∘ₗ conjChan W = conjChan (V * W) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, conjChan_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem mul_Vk1_apply {c : Type} (n m : ℕ) (Q : Matrix c ((Fin n → Blk) × Bits m) ℂ) (z : c)
    (x : Bits n) (y : Bits m) :
    (Q * (Vk n ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ))) z (x, y) = Q z (cw x, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Vk_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (cw x)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem eIdx_cw (n m : ℕ) (x : Bits n) (y : Bits m) :
    eIdx n m (cw x, y) = ((fun l => (x l, x l)), (x, y)) := by
  simp [eIdx, eThird_cw]

theorem eIdx_apply (n m : ℕ) (blk : Fin n → Blk) (y : Bits m) :
    eIdx n m (blk, y) = ((eThird n blk).1, ((eThird n blk).2, y)) := by
  simp [eIdx]

theorem key_mat (n m : ℕ) (s : Fin n → Fin 4) (K : Matrix (Bits n) (Bits n) ℂ)
    (f : Bits n → Bits m) :
    (Dk n s ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ)) * (permMat (eIdx n m).symm *
      (((1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ) ⊗ₖ
        ((K ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ)) * boolOracleU f)) *
        (permMat (eIdx n m) * (Vk n ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ))))) =
      (Lop n s K ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ)) * boolOracleU f := by
  ext ⟨x', y'⟩ ⟨x, y⟩
  -- right-hand side
  have hR : ((Lop n s K ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ)) * boolOracleU f) (x', y') (x, y) =
      Lop n s K x' x * (1 : Matrix (Bits m) (Bits m) ℂ) y' y * sgn (f x) y := by
    unfold boolOracleU
    rw [Matrix.mul_diagonal, kroneckerMap_apply]
  rw [hR, Lop_apply]
  -- left-hand side
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  have h1 : ∀ blk : Fin n → Blk, (permMat (eIdx n m).symm *
      (((1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ) ⊗ₖ
        ((K ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ)) * boolOracleU f)) *
        (permMat (eIdx n m) * (Vk n ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ))))) (blk, y') (x, y) =
      (if (eThird n blk).1 = (fun l => (x l, x l)) then 1 else 0) *
        (K (eThird n blk).2 x * (if y' = y then 1 else 0) * sgn (f x) y) := by
    intro blk
    rw [permMat_mul_apply, Equiv.symm_symm, ← Matrix.mul_assoc, mul_Vk1_apply,
      mul_permMat_apply, eIdx_cw, eIdx_apply, kroneckerMap_apply]
    unfold boolOracleU
    rw [Matrix.mul_diagonal, kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hy : y' = y
  · subst hy
    simp only [if_true]
    simp_rw [h1]
    simp only [if_true, mul_one]
    rw [← (eThird n).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (fun l => (x l, x l))]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      rw [eThird_symm_apply]
      simp only [if_true, one_mul]
      ring
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro z _
      rw [if_neg hu]; ring
    · simp
  · simp only [if_neg hy, mul_zero]
    apply Finset.sum_eq_zero
    intro blk _
    rw [h1]; simp [hy]

end C81Lib

/-- **Corollary 8.1** (Stage 1 for noisy Boolean oracle; arXiv:2609.31596v1, Corollary 8.1, p. 34).
Let `Õ_f` be a weight-`w_P` noisy Boolean oracle. Encode the `n` index qubits with the repetition
code and leave the response register unencoded. Then
`Rec_rep^{⊗n} ∘ (Õ_f ⊗ I) ∘ Enc_rep^{⊗n} = Õ^Z_f` (B11), where `Õ_f ⊗ I` acts as `Õ_f` on the third
qubit of each index code block and on the response register, and identity on the rest, and `Õ^Z_f`
is a weight-`w_P` phase-noisy Boolean oracle. -/
theorem solution (n m wP : ℕ) (E : Superop (Bits n) (Bits n)) (hE : IsWeightNoise wP E)
    (f : Bits n → Bits m) :
    ∃ EZ : Superop (Bits n) (Bits n), IsWeightPhaseNoise wP EZ ∧
      stage1Idx n m (idxNoisyOracle E f) = idxNoisyOracle EZ f := by
  obtain ⟨EZ, hEZ, hst⟩ := lemma_8 n wP E hE
  refine ⟨EZ, hEZ, ?_⟩
  rw [← hst]
  obtain ⟨⟨j₀, K₀, hK₀, hE₀⟩, -⟩ := hE
  rw [hE₀, C81Lib.stage1_krausMap]
  unfold stage1Idx idxNoisyOracle boolOracle
  rw [C81Lib.tensorMap_krausMap_id, C81Lib.tensorMap_krausMap_id, C81Lib.krausMap_comp_conjChan,
    C81Lib.krausMap_comp_conjChan, C81Lib.recPow_eq, C81Lib.tensorMap_krausMap_id,
    C81Lib.encPow_eq, C81Lib.conjChan_eq_krausMap (C81Lib.Vk n), C81Lib.tensorMap_krausMap_id,
    C81Lib.reindexChan_eq, C81Lib.reindexChan_eq, C81Lib.tensorMap_id_krausMap,
    C81Lib.krausMap_unique (fun _ : Unit => (C81Lib.Vk n ⊗ₖ (1 : Matrix (Bits m) (Bits m) ℂ))),
    C81Lib.conjChan_comp_conjChan, C81Lib.krausMap_comp_conjChan,
    C81Lib.conjChan_comp_krausMap, C81Lib.krausMap_comp]
  congr 1
  funext p
  exact C81Lib.key_mat n m p.1 (K₀ p.2) f

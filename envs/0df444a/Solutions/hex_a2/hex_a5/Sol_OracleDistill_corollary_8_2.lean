-- Prove2me | solution 1 for OracleDistill.corollary_8_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:39:22.509713+00:00
-- url     : https://prove2.me/submissions/f458bbd5-d318-4564-968c-0a6d6baacc80

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace C82Lib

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


theorem conjChan_comp_conjChan {a b c : Type} [Fintype a] [Fintype b] (V : Matrix c b ℂ)
    (W : Matrix b a ℂ) : conjChan V ∘ₗ conjChan W = conjChan (V * W) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, conjChan_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem krausMap_unit2 {a b : Type} [Fintype a] (W : Matrix b a ℂ) :
    krausMap (fun _ : Unit × Unit => W) = conjChan W := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply, Fintype.sum_prod_type]

/-! ## Single-qubit depolarizing noise through the repetition code -/

/-- Kraus operators of `D_p`. -/
noncomputable def Kd (p : ℝ) : Fin 4 → Matrix Bool Bool ℂ
  | 0 => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)
  | 1 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pX
  | 2 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pY
  | 3 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • pZ

theorem smul_conj (c : ℝ) (P X : Matrix Bool Bool ℂ) :
    ((c : ℂ) • P) * X * ((c : ℂ) • P)ᴴ = ((c * c : ℝ) : ℂ) • (P * X * Pᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  simp [Complex.conj_ofReal]

theorem depol_kraus (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : depol p = krausMap (Kd p) := by
  apply LinearMap.ext; intro X
  rw [krausMap_apply, Fin.sum_univ_four]
  simp only [Kd, smul_conj]
  rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (by linarith)]
  simp only [depol, conjChan, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
    AddHom.coe_mk, idS, LinearMap.id_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [smul_add, smul_add]
  abel

/-- The decoded single-qubit operators `Σ_b D_σ(·, (x, x, b)) K_t(b, x)`. -/
noncomputable def dd (p : ℝ) (σ t : Fin 4) : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => ∑ b : Bool, repRecKraus σ y ((x, x), b) * Kd p t b x

theorem dd_apply (p : ℝ) (σ t : Fin 4) (y x : Bool) :
    dd p σ t y x = if σ = 0 then (if y = x then Kd p t x x else 0)
      else if σ = 3 then (if y = x then Kd p t (!x) x else 0) else 0 := by
  simp only [dd, Matrix.of_apply, repRecKraus_apply', Fintype.sum_bool]
  fin_cases σ <;> cases y <;> cases x <;> simp [blkFlip]

theorem dd_channel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    krausMap (fun q : Fin 4 × Fin 4 => dd p q.1 q.2) = dephase (2 * p / 3) := by
  apply superop_ext; intro u v
  ext i j
  rw [krausMap_single_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [dd_apply, Fin.sum_univ_four]
  have h1 : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt (by linarith)
  have h2 : Real.sqrt (p / 3) * Real.sqrt (p / 3) = p / 3 := Real.mul_self_sqrt (by linarith)
  have h2' : Real.sqrt p / Real.sqrt 3 * (Real.sqrt p / Real.sqrt 3) = p / 3 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hp0, Real.mul_self_sqrt (by norm_num)]
  simp only [dephase, conjChan, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk,
    AddHom.coe_mk, idS, LinearMap.id_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  cases u <;> cases v <;> cases i <;> cases j <;>
    simp [Kd, pX, pY, pZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.single_apply,
      Matrix.conjTranspose_apply, Complex.ext_iff, ← mul_assoc] <;>
    nlinarith [h1, h2, h2']

theorem mul_VV_apply {c : Type} (n m : ℕ) (Q : Matrix c ((Fin n → Blk) × (Fin m → Blk)) ℂ) (z : c)
    (x₁ : Bits n) (x₂ : Bits m) :
    (Q * (Vk n ⊗ₖ Vk m)) z (x₁, x₂) = Q z (cw x₁, cw x₂) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Vk_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (cw x₁)]
  · rw [Finset.sum_eq_single (cw x₂)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro b' _; simp [hb]
  · simp

theorem eAll_apply (n m : ℕ) (b₁ : Fin n → Blk) (b₂ : Fin m → Blk) :
    eAll n m (b₁, b₂) = (((eThird n b₁).1, (eThird m b₂).1), ((eThird n b₁).2, (eThird m b₂).2)) := by
  simp [eAll]

theorem eAll_cw (n m : ℕ) (x₁ : Bits n) (x₂ : Bits m) :
    eAll n m (cw x₁, cw x₂) = (((fun l => (x₁ l, x₁ l)), (fun l => (x₂ l, x₂ l))), (x₁, x₂)) := by
  rw [eAll_apply, eThird_cw, eThird_cw]

theorem key_mat2 (n m : ℕ) (s₁ : Fin n → Fin 4) (s₂ : Fin m → Fin 4)
    (M₁ : Matrix (Bits n) (Bits n) ℂ) (M₂ : Matrix (Bits m) (Bits m) ℂ)
    (U : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ) (hdiag : ∀ i j, i ≠ j → U i j = 0) :
    (Dk n s₁ ⊗ₖ Dk m s₂) * (permMat (eAll n m).symm *
      (((1 : Matrix ((Fin n → Bool × Bool) × (Fin m → Bool × Bool))
        ((Fin n → Bool × Bool) × (Fin m → Bool × Bool)) ℂ) ⊗ₖ ((M₁ ⊗ₖ M₂) * U)) *
        (permMat (eAll n m) * (Vk n ⊗ₖ Vk m)))) = (Lop n s₁ M₁ ⊗ₖ Lop m s₂ M₂) * U := by
  have hUd : ∀ (Y : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ) z x, (Y * U) z x = Y z x * U x x := by
    intro Y z x
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · intro w _ hw; rw [hdiag w x hw, mul_zero]
    · simp
  ext ⟨x₁', x₂'⟩ ⟨x₁, x₂⟩
  rw [hUd, kroneckerMap_apply, Lop_apply, Lop_apply]
  have hQ : ∀ (b₁ : Fin n → Blk) (b₂ : Fin m → Blk), (permMat (eAll n m).symm *
      (((1 : Matrix ((Fin n → Bool × Bool) × (Fin m → Bool × Bool))
        ((Fin n → Bool × Bool) × (Fin m → Bool × Bool)) ℂ) ⊗ₖ ((M₁ ⊗ₖ M₂) * U)) *
        (permMat (eAll n m) * (Vk n ⊗ₖ Vk m)))) (b₁, b₂) (x₁, x₂) =
      (if (eThird n b₁).1 = (fun l => (x₁ l, x₁ l)) ∧ (eThird m b₂).1 = (fun l => (x₂ l, x₂ l))
        then 1 else 0) * (M₁ (eThird n b₁).2 x₁ * M₂ (eThird m b₂).2 x₂ * U (x₁, x₂) (x₁, x₂)) := by
    intro b₁ b₂
    rw [permMat_mul_apply, Equiv.symm_symm, ← Matrix.mul_assoc, mul_VV_apply, mul_permMat_apply,
      eAll_cw, eAll_apply, kroneckerMap_apply, hUd, kroneckerMap_apply, Matrix.one_apply]
    congr 1
    simp only [Prod.mk.injEq]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply]
  simp_rw [hQ]
  -- reindex both block sums through `eThird`
  rw [← (eThird n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (fun l => (x₁ l, x₁ l))]
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z₁ _
    rw [← (eThird m).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (fun l => (x₂ l, x₂ l))]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z₂ _
      rw [eThird_symm_apply, eThird_symm_apply]
      simp only [and_self, if_true, one_mul, true_and]
      ring
    · intro u _ hu
      apply Finset.sum_eq_zero; intro z₂ _
      rw [if_neg (fun h => hu h.2)]; ring
    · simp
  · intro u _ hu
    apply Finset.sum_eq_zero; intro z₁ _
    apply Finset.sum_eq_zero; intro b₂ _
    rw [if_neg (fun h => hu h.1)]; ring
  · simp

theorem Lop_prod (p : ℝ) (k : ℕ) (s τ : Fin k → Fin 4) :
    Lop k s (Matrix.of fun y x => ∏ i, Kd p (τ i) (y i) (x i)) =
      Matrix.of fun y x => ∏ i, dd p (s i) (τ i) (y i) (x i) := by
  ext x' x
  rw [Lop_apply]
  simp only [Dk, Matrix.of_apply, dd]
  simp_rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun i b => repRecKraus (s i) (x' i) ((x i, x i), b) * Kd p (τ i) b (x i)),
    Fintype.piFinset_univ]

end C82Lib


/-- **Corollary 8.2** (Stage 1 for i.i.d. depolarizing noise after a diagonal unitary;
arXiv:2609.31596v1, Corollary 8.2, p. 35). Let `U` be a unitary on the `n + m` oracle qubits that is
diagonal in the computational basis, `U(·) = U(·)U†`, and let `p ∈ [0, 1]`. Encode all `n + m`
qubits, including the response register, with the repetition code. Then
`Rec_rep^{⊗(n+m)} ∘ ((D_p^{⊗(n+m)} ∘ U) ⊗ I) ∘ Enc_rep^{⊗(n+m)} = (D^Z_{2p/3})^{⊗(n+m)} ∘ U` (B12),
where `(D_p^{⊗(n+m)} ∘ U) ⊗ I` acts on the third qubit of each code block and identity on the rest. -/
theorem solution (n m : ℕ) (U : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bits n × Bits m) ℂ) (hdiag : ∀ i j, i ≠ j → U i j = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stage1All n m (iidOn (depol p) n m ∘ₗ conjChan U) =
      iidOn (dephase (2 * p / 3)) n m ∘ₗ conjChan U := by
  open C82Lib in
  unfold stage1All iidOn
  rw [← dd_channel p hp0 hp1, depol_kraus p hp0 hp1]
  rw [piMap_krausMap (fun (_ : Fin n) (q : Fin 4 × Fin 4) => dd p q.1 q.2),
    piMap_krausMap (fun (_ : Fin m) (q : Fin 4 × Fin 4) => dd p q.1 q.2),
    piMap_krausMap (fun (_ : Fin n) => Kd p), piMap_krausMap (fun (_ : Fin m) => Kd p),
    tensorMap_krausMap, tensorMap_krausMap, krausMap_comp_conjChan, krausMap_comp_conjChan,
    recPow_eq, recPow_eq, tensorMap_krausMap, encPow_eq, encPow_eq,
    conjChan_eq_krausMap (Vk n), conjChan_eq_krausMap (Vk m), tensorMap_krausMap,
    krausMap_unit2,
    reindexChan_eq, reindexChan_eq, tensorMap_id_krausMap,
    conjChan_comp_conjChan, krausMap_comp_conjChan, conjChan_comp_krausMap, krausMap_comp]
  let e : ((Fin n → Fin 4) × (Fin m → Fin 4)) × ((Fin n → Fin 4) × (Fin m → Fin 4)) ≃
      (Fin n → Fin 4 × Fin 4) × (Fin m → Fin 4 × Fin 4) :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 4) (fun _ => Fin 4)).symm
        (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 4) (fun _ => Fin 4)).symm)
  conv_rhs => rw [← krausMap_equiv e]
  congr 1
  funext q
  rw [key_mat2 n m q.1.1 q.1.2 _ _ U hdiag, Lop_prod, Lop_prod]
  rfl


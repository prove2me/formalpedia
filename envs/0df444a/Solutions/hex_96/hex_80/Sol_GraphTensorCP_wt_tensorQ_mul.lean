-- Prove2me | solution 1 for GraphTensorCP_wt_tensorQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T01:59:57.928517+00:00
-- url     : https://prove2.me/submissions/21aefac9-37e5-4af2-97ef-db9d96317973

import Mathlib
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient

universe u
open GraphTensorCP

private lemma interchange_tprod {K : Type u} [Field K] {n : ℕ} {V W : Fin n → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (PiTensorProduct.tprod K v) (PiTensorProduct.tprod K w) =
      PiTensorProduct.tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (PiTensorProduct.tprod K v)) (PiTensorProduct.tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (PiTensorProduct.tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private lemma wt_tensorQ_mul {K : Type u} [Field K] {n : ℕ}
    (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℕ) (h1s : Q₁.IsSymm) (h2s : Q₂.IsSymm) :
    MME.TensorQ.toQ (wt K Q₁) * MME.TensorQ.toQ (wt K Q₂) =
      MME.TensorQ.toQ (wt K (fun i j => Q₁ i j * Q₂ i j)) := by
  classical
  rw [MME.TensorQ.toQ_mul, MME.TensorQ.toQ_eq_iff]
  set Q₁₂ : Matrix (Fin n) (Fin n) ℕ := fun i j => Q₁ i j * Q₂ i j
  let e : ∀ v : Fin n, (((j : Fin n) → Fin (Q₁ v j)) × ((j : Fin n) → Fin (Q₂ v j))) ≃
      ((j : Fin n) → Fin (Q₁₂ v j)) := fun v =>
    { toFun := fun p j => finProdFinEquiv (p.1 j, p.2 j)
      invFun := fun c => (fun j => (finProdFinEquiv.symm (c j)).1, fun j => (finProdFinEquiv.symm (c j)).2)
      left_inv := fun _ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
      right_inv := fun c => funext fun j => finProdFinEquiv.apply_symm_apply (c j) }
  let S₁ := Finset.univ.filter (fun l : (i : Fin n) → (j : Fin n) → Fin (Q₁ i j) => IsSymmLabel l)
  let S₂ := Finset.univ.filter (fun l : (i : Fin n) → (j : Fin n) → Fin (Q₂ i j) => IsSymmLabel l)
  have hkron : (MME.TensorObj.kron (wt K Q₁) (wt K Q₂)).t = ∑ p ∈ S₁ ×ˢ S₂, PiTensorProduct.tprod K (fun v =>
      (Pi.single (p.1 v) (1 : K) : (wt K Q₁).V v) ⊗ₜ[K] (Pi.single (p.2 v) (1 : K) : (wt K Q₂).V v)) := by
    change (MME.interchange (∑ l₁ ∈ S₁, PiTensorProduct.tprod K fun v => (Pi.single (l₁ v) (1 : K) : (wt K Q₁).V v)))
      (∑ l₂ ∈ S₂, PiTensorProduct.tprod K fun v => (Pi.single (l₂ v) (1 : K) : (wt K Q₂).V v)) = _
    rw [map_sum MME.interchange, LinearMap.sum_apply, Finset.sum_product]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun l₂ _ => interchange_tprod _ _
  have hwt : (wt K Q₁₂).t = ∑ p ∈ S₁ ×ˢ S₂, PiTensorProduct.tprod K (fun v => (Pi.single (e v (p.1 v, p.2 v)) (1 : K) : (wt K Q₁₂).V v)) := by
    change (∑ lab ∈ Finset.univ.filter (fun l : (i : Fin n) → (j : Fin n) → Fin (Q₁₂ i j) => IsSymmLabel l),
      PiTensorProduct.tprod K (fun v => (Pi.single (lab v) (1 : K) : (wt K Q₁₂).V v))) = _
    refine (Finset.sum_bij (fun p _ => fun i j => finProdFinEquiv (p.1 i j, p.2 i j)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · rintro ⟨l₁, l₂⟩ hp; rw [Finset.mem_product] at hp
      have hval : ∀ {a a' b b' : ℕ}, a' = a → b' = b → ∀ (x₁ : Fin a) (y₁ : Fin a') (x₂ : Fin b) (y₂ : Fin b'),
          (x₁ : ℕ) = y₁ → (x₂ : ℕ) = y₂ → (finProdFinEquiv (x₁, x₂) : ℕ) = finProdFinEquiv (y₁, y₂) := by
        rintro a _ b _ rfl rfl x₁ y₁ x₂ y₂ hx hy; obtain rfl := Fin.ext hx; obtain rfl := Fin.ext hy; rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => hval (h1s.apply i j)
        (h2s.apply i j) _ _ _ _ ((Finset.mem_filter.mp hp.1).2 i j) ((Finset.mem_filter.mp hp.2).2 i j)⟩
    · rintro ⟨l₁, l₂⟩ _ ⟨l₁', l₂'⟩ _ heq
      have h := fun i j => Prod.ext_iff.mp (finProdFinEquiv.injective (congr_fun (congr_fun heq i) j))
      exact Prod.ext (funext fun i => funext fun j => (h i j).1) (funext fun i => funext fun j => (h i j).2)
    · intro lab hlab
      have hsymm : ∀ {a a' b b' : ℕ}, a' = a → b' = b → ∀ (x : Fin (a * b)) (y : Fin (a' * b')), (x : ℕ) = y →
          ((finProdFinEquiv.symm x).1 : ℕ) = (finProdFinEquiv.symm y).1 ∧ ((finProdFinEquiv.symm x).2 : ℕ) = (finProdFinEquiv.symm y).2 := by
        rintro a _ b _ rfl rfl x y h; obtain rfl := Fin.ext h; exact ⟨rfl, rfl⟩
      refine ⟨(fun i j => (finProdFinEquiv.symm (lab i j)).1, fun i j => (finProdFinEquiv.symm (lab i j)).2),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => (hsymm (h1s.apply i j) (h2s.apply i j) _ _ ((Finset.mem_filter.mp hlab).2 i j)).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => (hsymm (h1s.apply i j) (h2s.apply i j) _ _ ((Finset.mem_filter.mp hlab).2 i j)).2⟩⟩,
        funext fun i => funext fun j => finProdFinEquiv.apply_symm_apply (lab i j)⟩
  let g : ∀ v : Fin n, (wt K Q₁₂).V v →ₗ[K] (MME.TensorObj.kron (wt K Q₁) (wt K Q₂)).V v := fun v =>
    { toFun := fun h => ∑ c, h c • ((Pi.single ((e v).symm c).1 (1 : K) : (wt K Q₁).V v) ⊗ₜ[K] (Pi.single ((e v).symm c).2 (1 : K) : (wt K Q₂).V v))
      map_add' := fun a b => (Finset.sum_congr rfl fun c _ => add_smul (a c) (b c) _).trans Finset.sum_add_distrib
      map_smul' := fun r a => (Finset.sum_congr rfl fun c _ => mul_smul r (a c) _).trans Finset.smul_sum.symm }
  let B : ∀ v : Fin n, (wt K Q₁).V v →ₗ[K] (wt K Q₂).V v →ₗ[K] (wt K Q₁₂).V v := fun v =>
    LinearMap.mk₂ K (fun x y c => x ((e v).symm c).1 * y ((e v).symm c).2)
      (fun _ _ _ => funext fun _ => add_mul _ _ _)
      (fun r _ _ => funext fun _ => mul_assoc r _ _)
      (fun _ _ _ => funext fun _ => mul_add _ _ _)
      (fun r _ _ => funext fun _ => mul_left_comm _ r _)
  let f : ∀ v : Fin n, (MME.TensorObj.kron (wt K Q₁) (wt K Q₂)).V v →ₗ[K] (wt K Q₁₂).V v := fun v =>
    TensorProduct.lift (B v)
  refine ⟨⟨g, ?_⟩, ⟨f, ?_⟩⟩
  · rw [hwt, hkron]
    refine (map_sum ..).trans (Finset.sum_congr rfl fun p _ => (PiTensorProduct.map_tprod ..).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_)))
    change (∑ c, (Pi.single (e v (p.1 v, p.2 v)) (1 : K) : (wt K Q₁₂).V v) c •
        ((Pi.single ((e v).symm c).1 (1 : K) : (wt K Q₁).V v) ⊗ₜ[K]
          (Pi.single ((e v).symm c).2 (1 : K) : (wt K Q₂).V v))) = _
    rw [Finset.sum_eq_single (e v (p.1 v, p.2 v))]
    · rw [Pi.single_eq_same, one_smul, (e v).symm_apply_apply]
    · intro c _ hc; rw [Pi.single_eq_of_ne hc, zero_smul]
    · exact fun hc => absurd (Finset.mem_univ _) hc
  · rw [hkron, hwt]
    refine (map_sum ..).trans (Finset.sum_congr rfl fun p _ => (PiTensorProduct.map_tprod ..).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_)))
    change TensorProduct.lift (B v)
      ((Pi.single (p.1 v) (1 : K) : (wt K Q₁).V v) ⊗ₜ[K]
        (Pi.single (p.2 v) (1 : K) : (wt K Q₂).V v)) = _
    refine Eq.trans (TensorProduct.lift.tmul _ _) ?_
    funext c
    change ((Pi.single (p.1 v) (1 : K) : (wt K Q₁).V v) ((e v).symm c).1 *
        (Pi.single (p.2 v) (1 : K) : (wt K Q₂).V v) ((e v).symm c).2) =
      (Pi.single (e v (p.1 v, p.2 v)) (1 : K) : (wt K Q₁₂).V v) c
    by_cases hc : c = e v (p.1 v, p.2 v)
    · subst hc
      have hs1 : (Pi.single (p.1 v) (1 : K) : (wt K Q₁).V v) (p.1 v) = 1 := Pi.single_eq_same _ _
      have hs2 : (Pi.single (p.2 v) (1 : K) : (wt K Q₂).V v) (p.2 v) = 1 := Pi.single_eq_same _ _
      have hs12 : (Pi.single (e v (p.1 v, p.2 v)) (1 : K) : (wt K Q₁₂).V v) (e v (p.1 v, p.2 v)) = 1 :=
        Pi.single_eq_same _ _
      rw [(e v).symm_apply_apply, hs1, hs2, hs12, mul_one]
    · have hne : (e v).symm c ≠ (p.1 v, p.2 v) := fun h => hc ((e v).symm_apply_eq.mp h)
      have hz12 : (Pi.single (e v (p.1 v, p.2 v)) (1 : K) : (wt K Q₁₂).V v) c = 0 := by
        simp only [Pi.single_apply, if_neg hc]
      rw [hz12]
      by_cases h1 : ((e v).symm c).1 = p.1 v
      · have h2 : ((e v).symm c).2 ≠ p.2 v := fun h2 => hne (Prod.ext h1 h2)
        have hz2 : (Pi.single (p.2 v) (1 : K) : (wt K Q₂).V v) ((e v).symm c).2 = 0 := by
          simp only [Pi.single_apply, if_neg h2]
        rw [hz2, mul_zero]
      · have hz1 : (Pi.single (p.1 v) (1 : K) : (wt K Q₁).V v) ((e v).symm c).1 = 0 := by
          simp only [Pi.single_apply, if_neg h1]
        rw [hz1, zero_mul]

private lemma wt_one {K : Type u} [Field K] {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ)
    (hQ : ∀ i j, Q i j = 1) : MME.TensorQ.toQ (wt K Q) = 1 := by
  classical
  rw [MME.TensorQ.toQ_one, MME.TensorQ.toQ_eq_iff]
  let z : ∀ v : Fin n, (j : Fin n) → Fin (Q v j) := fun v j => ⟨0, by rw [hQ]; omega⟩
  have ht : (wt K Q).t = PiTensorProduct.tprod K (fun v => (Pi.single (z v) (1 : K) : (wt K Q).V v)) := by
    change (∑ lab ∈ Finset.univ.filter (fun l : (i : Fin n) → (j : Fin n) → Fin (Q i j) => IsSymmLabel l),
      PiTensorProduct.tprod K (fun v => (Pi.single (lab v) (1 : K) : (wt K Q).V v))) = _
    rw [Finset.sum_eq_single (fun i j => (⟨0, by rw [hQ]; omega⟩ : Fin (Q i j)))
      (fun b _ hb => absurd (funext fun i => funext fun j => Fin.ext (by have := (b i j).2; have := hQ i j; omega)) hb)
      (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) h)]
  let g : ∀ v : Fin n, (wt K Q).V v →ₗ[K] MME.TensorObj.oneObj.V v := fun v => LinearMap.proj (z v)
  let f : ∀ v : Fin n, MME.TensorObj.oneObj.V v →ₗ[K] (wt K Q).V v := fun _ =>
    { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsame : ∀ v : Fin n, (Pi.single (z v) (1 : K) : (wt K Q).V v) (z v) = 1 := fun v =>
    Pi.single_eq_same (z v) 1
  refine ⟨⟨f, ?_⟩, ⟨g, ?_⟩⟩
  · rw [ht]; refine (PiTensorProduct.map_tprod f (fun _ => (1 : K))).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => funext fun u => ?_))
    have hu : u = z v := funext fun j => Fin.ext (by have := (u j).2; have := hQ v j; omega)
    rw [hu]
    change (1 : K) = (Pi.single (z v) (1 : K) : (wt K Q).V v) (z v)
    exact (hsame v).symm
  · rw [ht]; refine (PiTensorProduct.map_tprod g _).trans (congrArg (PiTensorProduct.tprod K) (funext fun v => ?_))
    change (Pi.single (z v) (1 : K) : (wt K Q).V v) (z v) = (1 : K)
    exact hsame v

theorem solution {K : Type u} [Field K] {n : ℕ} :
    (∀ Q₁ Q₂ : Matrix (Fin n) (Fin n) ℕ,
      Q₁.IsSymm → (∀ i j, 0 < Q₁ i j) → Q₂.IsSymm → (∀ i j, 0 < Q₂ i j) →
      MME.TensorQ.toQ (wt K Q₁) * MME.TensorQ.toQ (wt K Q₂) =
        MME.TensorQ.toQ (wt K (fun i j => Q₁ i j * Q₂ i j))) ∧
    (∀ Q : Matrix (Fin n) (Fin n) ℕ, IsDimMatrix Q →
      MME.TensorQ.toQ (wt K Q) =
        ∏ i : Fin n, ∏ j : Fin n, if i < j then MME.TensorQ.toQ (edgeTensor K i j (Q i j)) else 1) := by
  refine ⟨fun Q₁ Q₂ h1s _ h2s _ => wt_tensorQ_mul Q₁ Q₂ h1s h2s, fun Q hQ => ?_⟩
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let matOf : Finset (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℕ := fun T =>
    Matrix.of (fun i j => if (i, j) ∈ T ∨ (j, i) ∈ T then Q i j else 1)
  have hmat_symm : ∀ T, (matOf T).IsSymm := fun T => by
    ext i j; simp only [Matrix.transpose_apply, matOf, Matrix.of_apply]; exact if_congr or_comm (hQ.1.apply i j) rfl
  have hT : ∀ T ⊆ S, MME.TensorQ.toQ (wt K (matOf T)) =
      ∏ p ∈ T, MME.TensorQ.toQ (edgeTensor K p.1 p.2 (Q p.1 p.2)) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty]; exact wt_one _ (fun _ _ => rfl)
    | @insert a T ha ih =>
      obtain ⟨a₁, a₂⟩ := a; intro hTS
      have hTS' : T ⊆ S := Finset.Subset.trans (Finset.subset_insert _ T) hTS
      have hswap : (a₂, a₁) ∉ T := fun h => lt_asymm (Finset.mem_filter.mp (hTS (Finset.mem_insert_self _ T))).2 (Finset.mem_filter.mp (hTS' h)).2
      have hprod : matOf (insert (a₁, a₂) T) = fun i j => matOf T i j * edgeDim a₁ a₂ (Q a₁ a₂) i j := by
        ext i j; simp only [matOf, Matrix.of_apply, edgeDim]
        by_cases h1 : i = a₁ ∧ j = a₂; · rw [h1.1, h1.2]; simp [ha, hswap]
        · by_cases h2 : i = a₂ ∧ j = a₁; · rw [h2.1, h2.2]; simp [ha, hswap, hQ.1.apply a₁ a₂]
          · simp [h1, h2, show ¬(j = a₁ ∧ i = a₂) from fun h => h2 ⟨h.2, h.1⟩]
      have he_symm : (edgeDim a₁ a₂ (Q a₁ a₂)).IsSymm := by
        ext i j; simp only [Matrix.transpose_apply, edgeDim]; exact if_congr (by tauto) rfl rfl
      rw [hprod, ← wt_tensorQ_mul _ _ (hmat_symm T) he_symm, ih hTS', Finset.prod_insert ha, mul_comm]; rfl
  have hQS : matOf S = Q := by
    ext i j; simp only [matOf, Matrix.of_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp [hQ.2.2]
    · simp [hji, lt_asymm hji]
  rw [show wt K Q = wt K (matOf S) from congrArg (wt K) hQS.symm, hT S Finset.Subset.rfl]
  dsimp only [S]; rw [Finset.prod_filter]; exact Fintype.prod_prod_type _

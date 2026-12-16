-- Prove2me | solution 1 for GraphTensorCP.lemma_4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T05:18:11.355092+00:00
-- url     : https://prove2.me/submissions/ecb17c86-94e3-4fe4-8804-6d1dc89064fb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_46.hex_59.Def_GraphTensorCP_profile
import Theorems.hex_2d.hex_60.Thm_GraphTensorCP_lemma_2_25
import Theorems.hex_1a.hex_30.Thm_GraphTensorCP_theorem_2_20
import Theorems.hex_da.hex_3f.Thm_GraphTensorCP_sum_perm_specWeight
import Theorems.hex_03.hex_43.Thm_GraphTensorCP_lemma_3_2

universe u
open GraphTensorCP
open scoped Classical

private noncomputable def tprodOf {K : Type u} [Field K] {d : ℕ} (X : MME.TensorObj K d)
    (v : ∀ i, X.V i) : PiTensorProduct K X.V := PiTensorProduct.tprod K v

private lemma map_tprodOf {K : Type u} [Field K] {d : ℕ} {X Y : MME.TensorObj K d}
    (f : ∀ i, X.V i →ₗ[K] Y.V i) (v : ∀ i, X.V i) :
    PiTensorProduct.map f (tprodOf X v) = tprodOf Y (fun i => f i (v i)) := PiTensorProduct.map_tprod f v

private lemma reindex_tprodOf {K : Type u} [Field K] {d : ℕ} (X : MME.TensorObj K d)
    (π : Equiv.Perm (Fin d)) (v : ∀ i, X.V i) :
    PiTensorProduct.reindex K X.V π (tprodOf X v) =
      tprodOf (MME.TensorObj.permObj π X) (fun i => v (π.symm i)) := PiTensorProduct.reindex_tprod π v

private lemma tPhi_pos {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (_hn3 : 3 ≤ n) (φ : Spec K n hn) :
    0 < tPhi φ := by
  have h225 := lemma_2_25 hn φ
  have hm : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  let i0 : Fin n := ⟨0, by omega⟩
  have hterm : ∑ j : Fin n, (if i0 < j then specWeight φ i0 j else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then specWeight φ i j else 0 :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin n, if i < j then specWeight φ i j else 0)
      (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs with hij <;> [exact (h225.1 i j hij).1; exact le_rfl]) (Finset.mem_univ i0)
  dsimp [tPhi]; exact mul_pos (one_div_pos.mpr hm) (lt_of_lt_of_le zero_lt_one (le_trans h225.2.2.2.2 hterm))

private noncomputable def basisLift {K : Type u} [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    {W : Type u} [AddCommGroup W] [Module K W] (w : α → W) : (α → K) →ₗ[K] W :=
  ∑ a : α, LinearMap.smulRight (LinearMap.proj a) (w a)

private lemma basisLift_single {K : Type u} [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    {W : Type u} [AddCommGroup W] [Module K W] (w : α → W) (a₀ : α) :
    basisLift w (Pi.single a₀ (1 : K)) = w a₀ := by
  dsimp [basisLift]; rw [LinearMap.coe_sum, Finset.sum_apply]
  change ∑ a : α, ((Pi.single a₀ (1 : K) : α → K) a) • w a = w a₀
  rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [Pi.single_eq_of_ne ha, zero_smul]) (fun h => absurd (Finset.mem_univ a₀) h),
    Pi.single_eq_same, one_smul]

private lemma permObj_permObj_iso {K : Type u} [Field K] {d : ℕ} (π τ : Equiv.Perm (Fin d)) (X : MME.TensorObj K d) :
    MME.TensorObj.Isomorphic (MME.TensorObj.permObj π (MME.TensorObj.permObj τ X)) (MME.TensorObj.permObj (π * τ) X) := by
  have key : (MME.TensorObj.permObj π (MME.TensorObj.permObj τ X)).t = (MME.TensorObj.permObj (π * τ) X).t := by
    show PiTensorProduct.reindex K _ π (PiTensorProduct.reindex K X.V τ X.t) = PiTensorProduct.reindex K X.V (π * τ) X.t
    generalize X.t = t; induction t using PiTensorProduct.induction_on with
    | smul_tprod c v => simp only [map_smul, PiTensorProduct.reindex_tprod]; rfl
    | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]; rfl
  exact ⟨⟨fun _ => LinearMap.id, by show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact key.symm⟩,
    ⟨fun _ => LinearMap.id, by show PiTensorProduct.map (fun _ => LinearMap.id) _ = _; rw [PiTensorProduct.map_id]; exact key⟩⟩

private lemma one_le_phi_perm_polyMul {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (φ : Spec K n hn) (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) (π : Equiv.Perm (Fin n)) :
    1 ≤ φ (MME.TensorQ.toQ (MME.TensorObj.permObj π (polyMulTensor K n a))) := by
  have hpos : ∀ d : Fin n, 0 < polyDims a d := fun d => by unfold polyDims; split_ifs with h <;> [exact ha ⟨d.1, h⟩; omega]
  let f : ∀ d : Fin n, (polyMulTensor K n a).V d →ₗ[K] (MME.TensorObj.oneObj : MME.TensorObj K n).V d :=
    fun d => LinearMap.proj (⟨0, hpos d⟩ : Fin (polyDims a d))
  let i0 : (j : Fin (n - 1)) → Fin (a j) := fun j => ⟨0, ha j⟩
  have ht : (polyMulTensor K n a).t = ∑ i, tprodOf (polyMulTensor K n a) (fun d => Pi.single (polyIdx a i d) 1) := rfl
  have hf_t : PiTensorProduct.map f (polyMulTensor K n a).t = (MME.TensorObj.oneObj : MME.TensorObj K n).t := by
    rw [ht, map_sum, Finset.sum_eq_single i0]
    · refine (map_tprodOf f _).trans (congrArg (PiTensorProduct.tprod K) (funext fun d => ?_))
      change (Pi.single (polyIdx a i0 d) (1 : K) : Fin (polyDims a d) → K) ⟨0, hpos d⟩ = 1
      rw [show polyIdx a i0 d = ⟨0, hpos d⟩ from Fin.ext (by unfold polyIdx; split_ifs <;> simp [i0]), Pi.single_eq_same]
    · intro i _ hi; obtain ⟨j, hj⟩ := Function.ne_iff.mp hi; let d0 : Fin n := ⟨j.1, by omega⟩
      have hne : polyIdx a i d0 ≠ ⟨0, hpos d0⟩ := fun heq => by
        have hv := congrArg Fin.val heq; dsimp [polyIdx, d0] at hv; rw [if_pos j.2] at hv; exact hj (Fin.ext (by simpa [i0] using hv))
      refine (map_tprodOf f _).trans (MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) d0 ?_)
      change (Pi.single (polyIdx a i d0) (1 : K) : Fin (polyDims a d0) → K) ⟨0, hpos d0⟩ = 0; rw [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hmono := φ.monotone' ((MME.TensorQ.le_toQ _ _).mpr ((MME.TensorObj.permObj_one_iso (K := K) π).2.trans (MME.TensorObj.permObj_restrict π ⟨f, hf_t⟩)))
  rwa [show MME.TensorQ.toQ (MME.TensorObj.oneObj : MME.TensorObj K n) = 1 from rfl, map_one] at hmono

private lemma polyMulTensor_perm_iso {K : Type u} [Field K] {n : ℕ} (_hn3 : 3 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1))) (a : Fin (n - 1) → ℕ) :
    ∃ τ : Equiv.Perm (Fin n),
      MME.TensorObj.Isomorphic (MME.TensorObj.permObj τ (polyMulTensor K n a)) (polyMulTensor K n (a ∘ σ)) := by
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun d => if hd : d.1 < n - 1 then ⟨(σ.symm ⟨d.1, hd⟩).1, by omega⟩ else d
      invFun := fun d => if hd : d.1 < n - 1 then ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ else d
      left_inv := fun d => by by_cases hd : d.1 < n - 1 <;> simp [hd, (σ.symm _).2]
      right_inv := fun d => by by_cases hd : d.1 < n - 1 <;> simp [hd, (σ _).2] }
  have hout : ∑ j, (a (σ j) - 1) = ∑ j, (a j - 1) := Fintype.sum_equiv σ _ _ fun _ => rfl
  have hdim : ∀ d : Fin n, polyDims a (τ.symm d) = polyDims (a ∘ σ) d := fun d => by
    unfold polyDims; by_cases hd : d.1 < n - 1 <;> simp [τ, hd, hout, (σ _).2]
  let e : ∀ d : Fin n, (MME.TensorObj.permObj τ (polyMulTensor K n a)).V d ≃ₗ[K] (polyMulTensor K n (a ∘ σ)).V d :=
    fun d => LinearEquiv.funCongrLeft K K (finCongr (hdim d).symm)
  let idxEquiv : ((j : Fin (n - 1)) → Fin (a j)) ≃ ((j : Fin (n - 1)) → Fin ((a ∘ σ) j)) :=
    { toFun := fun i j => i (σ j), invFun := fun i' j => Fin.cast (congrArg a (σ.apply_symm_apply j)) (i' (σ.symm j))
      left_inv := fun i => funext fun j => Fin.ext (congrArg (fun x => (i x).1) (σ.apply_symm_apply j))
      right_inv := fun i' => funext fun j => Fin.ext (by simpa using congrArg (fun x => (i' x).1) (σ.symm_apply_apply j)) }
  have ht₁ : (polyMulTensor K n a).t = ∑ i, tprodOf (polyMulTensor K n a)
      (fun d => (Pi.single (polyIdx a i d) (1 : K) : (polyMulTensor K n a).V d)) := rfl
  have ht₂ : (polyMulTensor K n (a ∘ σ)).t = ∑ i, tprodOf (polyMulTensor K n (a ∘ σ))
      (fun d => (Pi.single (polyIdx (a ∘ σ) i d) (1 : K) : (polyMulTensor K n (a ∘ σ)).V d)) := rfl
  have hmap : PiTensorProduct.map (fun d => (e d).toLinearMap) (MME.TensorObj.permObj τ (polyMulTensor K n a)).t =
      (polyMulTensor K n (a ∘ σ)).t := by
    change PiTensorProduct.map (fun d => (e d).toLinearMap)
      (PiTensorProduct.reindex K (polyMulTensor K n a).V τ (polyMulTensor K n a).t) = _
    rw [ht₁, ht₂, map_sum, map_sum]; refine Fintype.sum_equiv idxEquiv _ _ fun i => ?_
    refine (congrArg (PiTensorProduct.map (fun d => (e d).toLinearMap))
      (reindex_tprodOf (polyMulTensor K n a) τ _)).trans
      ((map_tprodOf (X := MME.TensorObj.permObj τ (polyMulTensor K n a))
        (Y := polyMulTensor K n (a ∘ σ)) (fun d => (e d).toLinearMap) _).trans ?_)
    refine congrArg (tprodOf (polyMulTensor K n (a ∘ σ))) (funext fun d => ?_); refine funext fun x => ?_
    simp only [Function.comp_apply]
    change (Pi.single (polyIdx a i (τ.symm d)) (1 : K) : Fin (polyDims a (τ.symm d)) → K) (Fin.cast (hdim d).symm x) =
      (Pi.single (polyIdx (a ∘ σ) (idxEquiv i) d) (1 : K) : Fin (polyDims (a ∘ σ) d) → K) x
    have hpoly : (polyIdx a i (τ.symm d)).1 = (polyIdx (a ∘ σ) (idxEquiv i) d).1 := by
      by_cases hd : d.1 < n - 1
      · have hτ : τ.symm d = ⟨(σ ⟨d.1, hd⟩).1, by omega⟩ := by change (if h : d.1 < n - 1 then (⟨(σ ⟨d.1, h⟩).1, _⟩ : Fin n) else d) = _; exact dif_pos hd
        rw [hτ]; unfold polyIdx; dsimp; rw [if_pos (σ ⟨d.1, hd⟩).2, dif_pos hd]; rfl
      · have hτ : τ.symm d = d := by change (if h : d.1 < n - 1 then (⟨(σ ⟨d.1, h⟩).1, _⟩ : Fin n) else d) = d; exact dif_neg hd
        rw [hτ]; unfold polyIdx; dsimp; rw [dif_neg hd, dif_neg hd]
        exact (Fintype.sum_equiv σ (fun j => (i (σ j)).1) (fun j => (i j).1) fun _ => rfl).symm
    by_cases hx : x.1 = (polyIdx (a ∘ σ) (idxEquiv i) d).1
    · rw [show Fin.cast (hdim d).symm x = polyIdx a i (τ.symm d) from Fin.ext (by rw [Fin.val_cast, hx, hpoly]),
        show x = polyIdx (a ∘ σ) (idxEquiv i) d from Fin.ext hx, Pi.single_eq_same, Pi.single_eq_same]
    · have hne1 : Fin.cast (hdim d).symm x ≠ polyIdx a i (τ.symm d) := fun h =>
        hx (by have := congrArg Fin.val h; rwa [Fin.val_cast, hpoly] at this)
      have hne2 : x ≠ polyIdx (a ∘ σ) (idxEquiv i) d := fun h => hx (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  refine ⟨τ, ⟨fun d => (e d).symm.toLinearMap, ?_⟩, ⟨fun d => (e d).toLinearMap, hmap⟩⟩
  rw [← hmap, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun i => (e i).symm.toLinearMap ∘ₗ (e i).toLinearMap) = fun i => LinearMap.id from funext fun i => by ext x; simp, PiTensorProduct.map_id]; rfl

private lemma permObj_polyMul_single_edge_iso {K : Type u} [Field K] {n : ℕ} (hn3 : 3 ≤ n)
    (π : Equiv.Perm (Fin n)) {b : ℕ} (hb : 0 < b) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.permObj π (polyMulTensor K n (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b)))
      (edgeTensor K (π ⟨n - 2, by omega⟩) (π ⟨n - 1, by omega⟩) b) := by
  let a_b : Fin (n - 1) → ℕ := Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b
  let u0 : Fin n := ⟨n - 2, by omega⟩; let v0 : Fin n := ⟨n - 1, by omega⟩
  let pu := π u0; let pv := π v0
  let X := MME.TensorObj.permObj π (polyMulTensor K n a_b); let Y := edgeTensor K pu pv b
  have hpuv : pu ≠ pv := π.injective.ne fun h => by have := congrArg Fin.val h; dsimp [u0, v0] at this; omega
  have hpd : ∀ d : Fin n, polyDims a_b d = if d = u0 ∨ d = v0 then b else 1 := fun d => by
    unfold polyDims; by_cases hd : d.1 < n - 1
    · rw [dif_pos hd]; dsimp [a_b]; by_cases hu : d = u0
      · subst hu; simp [u0]
      · have hne : (⟨d.1, hd⟩ : Fin (n - 1)) ≠ ⟨n - 2, by omega⟩ := fun h => hu (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h))
        simp [hne, hu, show d ≠ v0 from fun h => by have := congrArg Fin.val h; dsimp [v0] at this; omega]
    · have hsum : ∑ j : Fin (n - 1), (a_b j - 1) = b - 1 := by
        rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]; simp [a_b]; (intro j _ hj; simp [a_b, hj]); intro h; exact absurd (Finset.mem_univ _) h
      rw [dif_neg hd, hsum, if_pos (Or.inr (Fin.ext (by dsimp [v0]; have := d.2; omega)))]; omega
  have hedge_pos : ∀ d j : Fin n, 0 < edgeDim pu pv b d j := fun d j => by dsimp [edgeDim]; split_ifs <;> omega
  let tupOf : Fin b → ((j : Fin (n - 1)) → Fin (a_b j)) := fun k j =>
    if hj : j = ⟨n - 2, by omega⟩ then ⟨k.1, by simp [a_b, hj]⟩ else ⟨0, by simp [a_b, hj]⟩
  let labOf : Fin b → (i j : Fin n) → Fin (edgeDim pu pv b i j) := fun k i j =>
    if h : (i = pu ∧ j = pv) ∨ (i = pv ∧ j = pu) then ⟨k.1, by simp [edgeDim, h, k.2]⟩ else ⟨0, hedge_pos i j⟩
  have hpoly_val : ∀ k d, (polyIdx a_b (tupOf k) (π.symm d)).1 = if d = pu ∨ d = pv then k.1 else 0 := fun k d => by
    unfold polyIdx; by_cases h1 : d = pu
    · subst h1; simp [pu, u0, tupOf, show u0.1 < n - 1 by dsimp [u0]; omega]
    · by_cases h2 : d = pv
      · subst h2; have hv0 : ¬ v0.1 < n - 1 := by dsimp [v0]; omega
        simp only [pv, Equiv.symm_apply_apply, dif_neg hv0, or_true, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]; simp [tupOf]; (intro j _ hj; simp [tupOf, hj]); intro h; exact absurd (Finset.mem_univ _) h
      · have hd1 : (π.symm d).1 < n - 1 := by
          have := (π.symm d).2; have : (π.symm d).1 ≠ n - 1 := fun h => h2 (π.symm_apply_eq.mp (Fin.ext h)); omega
        have hd2 : (⟨(π.symm d).1, hd1⟩ : Fin (n - 1)) ≠ ⟨n - 2, by omega⟩ := fun h =>
          h1 (π.symm_apply_eq.mp (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h)))
        simp [h1, h2, hd1, hd2, tupOf]
  have htX : X.t = ∑ k : Fin b, tprodOf X (fun d => Pi.single (polyIdx a_b (tupOf k) (π.symm d)) 1) := by
    have ht0 : (polyMulTensor K n a_b).t = ∑ i, tprodOf (polyMulTensor K n a_b) (fun d => Pi.single (polyIdx a_b i d) 1) := rfl
    change PiTensorProduct.reindex K (polyMulTensor K n a_b).V π (polyMulTensor K n a_b).t = _
    rw [ht0, map_sum]; refine (Finset.sum_bij (fun k _ => tupOf k) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa [tupOf] using congrArg Fin.val (congr_fun h ⟨n - 2, by omega⟩))
    · intro i _; refine ⟨⟨(i ⟨n - 2, by omega⟩).1, by simpa [a_b] using (i ⟨n - 2, by omega⟩).2⟩, Finset.mem_univ _, funext fun j => Fin.ext ?_⟩
      dsimp [tupOf]; split_ifs with hj
      · subst hj; rfl
      · have h1 : a_b j = 1 := by simp [a_b, hj]
        have := (i j).2; omega
    · intro k _; exact (reindex_tprodOf (polyMulTensor K n a_b) π
        (fun d => (Pi.single (polyIdx a_b (tupOf k) d) 1 : (polyMulTensor K n a_b).V d))).symm
  have htY : Y.t = ∑ k : Fin b, tprodOf Y (fun d => Pi.single (labOf k d) 1) := by
    have ht0 : Y.t = ∑ lab ∈ Finset.univ.filter (fun l : (i j : Fin n) → Fin (edgeDim pu pv b i j) => IsSymmLabel l),
        tprodOf Y (fun d => Pi.single (lab d) 1) := rfl
    rw [ht0]; refine (Finset.sum_bij (fun k _ => labOf k) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro k _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩
      by_cases h1 : (i = pu ∧ j = pv) ∨ (i = pv ∧ j = pu) <;>
        by_cases h2 : (j = pu ∧ i = pv) ∨ (j = pv ∧ i = pu) <;> simp [labOf, h1, h2] <;> tauto
    · intro k₁ _ k₂ _ heq; have hc : (pu = pu ∧ pv = pv) ∨ (pu = pv ∧ pv = pu) := Or.inl ⟨rfl, rfl⟩
      exact Fin.ext (by simpa [labOf, hc] using congrArg Fin.val (congr_fun (congr_fun heq pu) pv))
    · intro lab hlab; have hsym := (Finset.mem_filter.mp hlab).2
      have hq : (lab pu pv).1 < b := by simpa [edgeDim] using (lab pu pv).2
      refine ⟨⟨(lab pu pv).1, hq⟩, Finset.mem_univ _, funext fun i => funext fun j => Fin.ext ?_⟩
      dsimp [labOf]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsym pu pv]
      · have h1 : edgeDim pu pv b i j = 1 := by simp [edgeDim, h]
        have := (lab i j).2; omega
  have hidx_lt : ∀ d (y : (j : Fin n) → Fin (edgeDim pu pv b d j)),
      (if d = pu then (y pv).1 else (y pu).1) < polyDims a_b (π.symm d) := fun d y => by
    by_cases h1 : d = pu
    · subst h1; have hy := (y pv).2; rw [if_pos rfl, hpd, π.symm_apply_apply]; simp [edgeDim] at hy; simp [u0, hy]
    · by_cases h2 : d = pv
      · subst h2; have hy := (y pu).2; rw [if_neg h1, hpd, π.symm_apply_apply]; simp [edgeDim] at hy; simp [v0, hy]
      · have hy := (y pu).2; rw [if_neg h1, hpd]
        have hne : π.symm d ≠ u0 ∧ π.symm d ≠ v0 := ⟨fun h => h1 (π.symm_apply_eq.mp h), fun h => h2 (π.symm_apply_eq.mp h)⟩
        simp [edgeDim, h1, h2] at hy; simp [hne, hy]
  let f : ∀ d : Fin n, X.V d →ₗ[K] Y.V d := fun d =>
    basisLift (fun x => if h : x.1 < b then (Pi.single (labOf ⟨x.1, h⟩ d) 1 : Y.V d) else 0)
  let g : ∀ d : Fin n, Y.V d →ₗ[K] X.V d := fun d =>
    basisLift (fun y => (Pi.single ⟨if d = pu then (y pv).1 else (y pu).1, hidx_lt d y⟩ 1 : X.V d))
  refine ⟨⟨g, ?_⟩, ⟨f, ?_⟩⟩
  · rw [htY, htX, map_sum]; refine Finset.sum_congr rfl fun k _ => (map_tprodOf g _).trans (congrArg (tprodOf X) (funext fun d => ?_))
    erw [basisLift_single]; congr 1; apply Fin.ext; rw [hpoly_val]; dsimp [labOf]; by_cases h1 : d = pu <;> by_cases h2 : d = pv <;> simp [h1, h2, hpuv.symm]
  · rw [htX, htY, map_sum]; refine Finset.sum_congr rfl fun k _ => (map_tprodOf f _).trans (congrArg (tprodOf Y) (funext fun d => ?_))
    have hlt : (polyIdx a_b (tupOf k) (π.symm d)).1 < b := by rw [hpoly_val]; split_ifs <;> [exact k.2; exact hb]
    erw [basisLift_single, dif_pos hlt]; congr 1; funext j; apply Fin.ext; dsimp [labOf]; split_ifs with h
    · simp [hpoly_val, h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)]
    · rfl

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n) (φ : Spec K n hn) :
    (∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) → 0 < profile φ a) ∧
    (∀ (σ : Equiv.Perm (Fin (n - 1))) (a : Fin (n - 1) → ℕ), (∀ j, 0 < a j) → profile φ (a ∘ σ) = profile φ a) ∧
    (∀ b : ℕ, 0 < b → profile φ (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b) = (b : ℝ)) ∧
    (∀ a : Fin (n - 1) → ℕ, (∀ j, 0 < a j) → profile φ a ≤ ((1 + ∑ j, (a j - 1) : ℕ) : ℝ) ^ (1 / tPhi φ)) := by
  have ht_pos : 0 < tPhi φ := tPhi_pos hn hn3 φ
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨fun a ha => Real.rpow_pos_of_pos (Finset.prod_pos fun π _ =>
    lt_of_lt_of_le zero_lt_one (one_le_phi_perm_polyMul hn φ a ha π)) _, fun σ a _ => ?_, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨τ, hiso⟩ := polyMulTensor_perm_iso (K := K) hn3 σ a
    dsimp [profile]; congr 1; refine Fintype.prod_equiv (Equiv.mulRight τ) _ _ fun π => ?_
    exact congrArg φ (Quotient.sound ((MME.TensorObj.permObj_isomorphic π hiso).symm.trans (permObj_permObj_iso π τ (polyMulTensor K n a))))
  · let u0 : Fin n := ⟨n - 2, by omega⟩; let v0 : Fin n := ⟨n - 1, by omega⟩
    have huv0 : u0 ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [u0, v0] at this; omega
    have hval : ∀ π : Equiv.Perm (Fin n), φ (MME.TensorQ.toQ (MME.TensorObj.permObj π
        (polyMulTensor K n (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b)))) = (b : ℝ) ^ specWeight φ (π u0) (π v0) := fun π => by
      have hq : MME.TensorQ.toQ (MME.TensorObj.permObj π (polyMulTensor K n (Function.update (fun _ => 1) ⟨n - 2, by omega⟩ b))) =
          MME.TensorQ.toQ (edgeTensor K (π u0) (π v0) b) := Quotient.sound (permObj_polyMul_single_edge_iso hn3 π hb)
      rw [hq]; rcases lt_trichotomy (π u0) (π v0) with hlt | heq | hgt
      · exact (lemma_2_25 hn φ).2.1 (π u0) (π v0) hlt b hb
      · exact absurd heq (π.injective.ne huv0)
      · have hsym_ed : ∀ q, edgeDim (π u0) (π v0) q = edgeDim (π v0) (π u0) q := fun q => by funext x y; simp only [edgeDim, or_comm]
        have hsym_w : specWeight φ (π u0) (π v0) = specWeight φ (π v0) (π u0) := by
          have hne1 := π.injective.ne huv0; simp [specWeight, hne1, hne1.symm, edgeTensor, hsym_ed 2]
        rw [show edgeTensor K (π u0) (π v0) b = edgeTensor K (π v0) (π u0) b by simp [edgeTensor, hsym_ed b], hsym_w]
        exact (lemma_2_25 hn φ).2.1 (π v0) (π u0) hgt b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    dsimp [profile]; simp_rw [hval, ← Real.rpow_sum_of_pos hb_pos]
    rw [GraphTensorCP_sum_perm_specWeight hn hn3 φ huv0, ← Real.rpow_mul hb_pos.le, mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
  · set D : ℕ := 1 + ∑ j, (a j - 1)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hle_D : ∀ π : Equiv.Perm (Fin n), φ (MME.TensorQ.toQ (MME.TensorObj.permObj π (polyMulTensor K n a))) ≤ (D : ℝ) := fun π =>
      let φπ : Spec K n hn := { toRingHom := φ.toRingHom.comp (MME.TensorQ.permAut π), monotone' := fun h => φ.monotone' (MME.TensorQ.permAut_le π h) }
      (((theorem_2_20 hn).1 (polyMulTensor K n a)).2 ⟨φπ, rfl⟩).trans_eq (lemma_3_2 hn a ha).1
    have hprod_le : (∏ π : Equiv.Perm (Fin n), φ (MME.TensorQ.toQ (MME.TensorObj.permObj π (polyMulTensor K n a)))) ≤ (D : ℝ) ^ n.factorial :=
      (Finset.prod_le_prod (fun π _ => φ.nonneg _) (fun π _ => hle_D π)).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin])
    dsimp [profile]; refine (Real.rpow_le_rpow (Finset.prod_nonneg fun π _ => φ.nonneg _) hprod_le (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; congr 1; field_simp [hnf_pos.ne', ht_pos.ne']

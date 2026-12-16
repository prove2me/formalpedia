-- Prove2me | solution 1 for GraphTensorCP_wt_blockMap_asymptoticRank_le
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T20:04:11.842651+00:00
-- url     : https://prove2.me/submissions/4bd0871e-3a24-468c-bcbf-d07303ba717e

import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Definitions.hex_10.hex_e6.Def_mme_rank_bridge
import Theorems.hex_96.hex_80.Thm_GraphTensorCP_wt_tensorQ_mul

universe u
open GraphTensorCP
open scoped Classical

private noncomputable def blockQ {n : ℕ} (b : Fin n → ℕ) (q : ℕ) : Matrix (Fin n) (Fin n) ℕ := fun i j => if i = j then 1 else q ^ (b i * b j)
private lemma blockQ_ne {n : ℕ} (b : Fin n → ℕ) (q : ℕ) {i j : Fin n} (hij : i ≠ j) : blockQ b q i j = q ^ (b i * b j) := by dsimp [blockQ]; rw [if_neg hij]
private lemma topQ_eq {m : ℕ} (q : ℕ) {u v : Fin m} (hne : u ≠ v) : graphDim (⊤ : SimpleGraph (Fin m)) q u v = q := by dsimp [graphDim]; rw [if_pos (show (⊤ : SimpleGraph (Fin m)).Adj u v from hne)]
private lemma block_ne {n : ℕ} {b : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin (b i)) (y : Fin (b j)) : finSigmaFinEquiv ⟨i, x⟩ ≠ finSigmaFinEquiv ⟨j, y⟩ := fun h => hij (congrArg Sigma.fst (finSigmaFinEquiv.injective h))
private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b := ⟨Fin.cast h, Fin.cast h.symm, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
private def flipEquiv {A B C : Type*} : (A × B → C) ≃ (B × A → C) := ⟨fun f p => f (p.2, p.1), fun f p => f (p.2, p.1), fun _ => rfl, fun _ => rfl⟩
private noncomputable def pairEquiv {n : ℕ} (b : Fin n → ℕ) (q : ℕ) (i j : Fin n) : (Fin (b i) × Fin (b j) → Fin q) ≃ Fin (q ^ (b i * b j)) := Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
private noncomputable def edgeEquiv {n : ℕ} (b : Fin n → ℕ) (q : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (Fin (b i) × Fin (b j) → Fin q) ≃ Fin (blockQ b q i j) :=
  if _ : i < j then (pairEquiv b q i j).trans (finCastEquiv (blockQ_ne b q hij).symm)
  else flipEquiv.trans ((pairEquiv b q j i).trans (finCastEquiv (by rw [blockQ_ne b q hij, mul_comm])))
private lemma edgeEquiv_symm {n : ℕ} (b : Fin n → ℕ) {q : ℕ} {i j : Fin n} (hij : i ≠ j)
    (f₁ : Fin (b i) × Fin (b j) → Fin q) (f₂ : Fin (b j) × Fin (b i) → Fin q) (hf : ∀ x y, f₁ (x, y) = f₂ (y, x)) :
    (edgeEquiv b q hij f₁ : ℕ) = edgeEquiv b q (Ne.symm hij) f₂ := by
  have h1 : f₁ = flipEquiv f₂ := funext fun ⟨x, y⟩ => hf x y
  have h2 : flipEquiv f₁ = f₂ := funext fun ⟨y, x⟩ => hf x y
  dsimp [edgeEquiv]; rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le)]; simp only [Equiv.trans_apply, finCastEquiv, Equiv.coe_fn_mk, Fin.val_cast]; rw [h1]
  · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]; simp only [Equiv.trans_apply, finCastEquiv, Equiv.coe_fn_mk, Fin.val_cast]; rw [h2]
private lemma edgeEquiv_inv_symm {n : ℕ} (b : Fin n → ℕ) {q : ℕ} {i j : Fin n} (hij : i ≠ j)
    {c₁ : Fin (blockQ b q i j)} {c₂ : Fin (blockQ b q j i)} (hc : (c₁ : ℕ) = c₂) (x : Fin (b i)) (y : Fin (b j)) :
    (edgeEquiv b q (Ne.symm hij)).symm c₂ (y, x) = (edgeEquiv b q hij).symm c₁ (x, y) := by
  have h : edgeEquiv b q hij (fun xy => (edgeEquiv b q (Ne.symm hij)).symm c₂ (xy.2, xy.1)) = c₁ :=
    Fin.ext ((edgeEquiv_symm b hij _ _ (fun _ _ => rfl)).trans (by simp [hc]))
  exact congr_fun ((edgeEquiv b q hij).eq_symm_apply.mpr h) (x, y)

private noncomputable def locLabel {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (_hq : 0 < q)
    (i : Fin n) (c : (j : Fin n) → Fin (blockQ b q i j)) (x : Fin (b i)) (v : Fin (∑ k, b k)) :
    Fin (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q (finSigmaFinEquiv ⟨i, x⟩) v) :=
  let p := finSigmaFinEquiv.symm v
  if hij : i = p.1 then ⟨0, by dsimp [graphDim]; split_ifs <;> omega⟩
  else ⟨((edgeEquiv b q hij).symm (c p.1) (x, p.2)).1, by
    rw [topQ_eq q fun heq => hij (congrArg Sigma.fst (finSigmaFinEquiv.symm_apply_eq.mpr heq.symm)).symm]
    exact ((edgeEquiv b q hij).symm (c p.1) (x, p.2)).2⟩
private lemma locLabel_apply_ne {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q) {i j : Fin n} (hij : i ≠ j)
    (c : (k : Fin n) → Fin (blockQ b q i k)) (x : Fin (b i)) (y : Fin (b j)) :
    (locLabel b hq i c x (finSigmaFinEquiv ⟨j, y⟩) : ℕ) = (edgeEquiv b q hij).symm (c j) (x, y) := by
  dsimp [locLabel]; set p := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, y⟩)
  have hp : p = ⟨j, y⟩ := finSigmaFinEquiv.symm_apply_apply _; have hne : i ≠ p.1 := by rw [hp]; exact hij
  rw [dif_neg hne]; change ((edgeEquiv b q hne).symm (c p.1) (x, p.2)).1 = _; clear_value p; subst hp; rfl
private lemma locLabel_ne_of_ne {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    {i : Fin n} {c c' : (j : Fin n) → Fin (blockQ b q i j)} (hc : c ≠ c') :
    ∃ x : Fin (b i), locLabel b hq i c x ≠ locLabel b hq i c' x := by
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ c' j := by by_contra h; push Not at h; exact hc (funext h)
  have hij : i ≠ j := fun heq => hj (Fin.ext (by subst heq; have h1 : (c i).1 < 1 := (by simpa [blockQ] using (c i).2); have h2 : (c' i).1 < 1 := (by simpa [blockQ] using (c' i).2); omega))
  obtain ⟨⟨x, y⟩, hxy⟩ := Function.ne_iff.mp (fun h => hj ((edgeEquiv b q hij).symm.injective h))
  refine ⟨x, fun heq => hxy (Fin.ext ?_)⟩
  have hv := congrArg Fin.val (congr_fun heq (finSigmaFinEquiv ⟨j, y⟩))
  rwa [locLabel_apply_ne b hq hij, locLabel_apply_ne b hq hij] at hv

private noncomputable def toBlockLab {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    (lab' : (i j : Fin n) → Fin (blockQ b q i j)) (u v : Fin (∑ k, b k)) :
    Fin (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q u v) :=
  let p := finSigmaFinEquiv.symm u
  Fin.cast (by rw [finSigmaFinEquiv.apply_symm_apply u]) (locLabel b hq p.1 (lab' p.1) p.2 v)
private lemma toBlockLab_apply {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    (lab' : (i j : Fin n) → Fin (blockQ b q i j)) (i : Fin n) (x : Fin (b i)) :
    toBlockLab b hq lab' (finSigmaFinEquiv ⟨i, x⟩) = locLabel b hq i (lab' i) x := by
  funext v; apply Fin.ext; dsimp [toBlockLab]; set p := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, x⟩)
  have hp : p = ⟨i, x⟩ := finSigmaFinEquiv.symm_apply_apply _; clear_value p; subst hp; rfl
private lemma toBlockLab_symm {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    {lab' : (i j : Fin n) → Fin (blockQ b q i j)} (hlab' : IsSymmLabel lab') : IsSymmLabel (toBlockLab b hq lab') := fun u v => by
  obtain ⟨⟨i, x⟩, rfl⟩ := finSigmaFinEquiv.surjective u; obtain ⟨⟨j, y⟩, rfl⟩ := finSigmaFinEquiv.surjective v
  rw [toBlockLab_apply, toBlockLab_apply]; by_cases hij : i = j
  · subst hij; simp [locLabel]
  · rw [locLabel_apply_ne b hq hij, locLabel_apply_ne b hq (Ne.symm hij)]
    exact congrArg Fin.val (edgeEquiv_inv_symm b hij (hlab' i j) x y).symm
private noncomputable def fromBlockLab {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (_hq : 0 < q)
    (lab : (u v : Fin (∑ k, b k)) → Fin (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q u v)) (i j : Fin n) : Fin (blockQ b q i j) :=
  if hij : i = j then ⟨0, by dsimp [blockQ]; rw [if_pos hij]; omega⟩
  else edgeEquiv b q hij fun xy =>
    ⟨(lab (finSigmaFinEquiv ⟨i, xy.1⟩) (finSigmaFinEquiv ⟨j, xy.2⟩)).1, lt_of_lt_of_eq (lab _ _).2 (topQ_eq q (block_ne hij xy.1 xy.2))⟩
private lemma fromBlockLab_symm {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    {lab : (u v : Fin (∑ k, b k)) → Fin (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q u v)}
    (hsymm : IsSymmLabel lab) : IsSymmLabel (fromBlockLab b hq lab) := fun i j => by
  dsimp [fromBlockLab]; by_cases hij : i = j
  · subst hij; simp
  · simp only [dif_neg hij, dif_neg (Ne.symm hij)]
    exact edgeEquiv_symm b hij _ _ fun x y => Fin.ext (hsymm (finSigmaFinEquiv ⟨i, x⟩) (finSigmaFinEquiv ⟨j, y⟩))
private lemma toBlockLab_fromBlockLab {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    {lab : (u v : Fin (∑ k, b k)) → Fin (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q u v)}
    (hint : ∀ u v, (finSigmaFinEquiv.symm u).1 = (finSigmaFinEquiv.symm v).1 → (lab u v : ℕ) = 0) :
    toBlockLab b hq (fromBlockLab b hq lab) = lab := by
  funext u v; apply Fin.ext
  obtain ⟨⟨i, x⟩, rfl⟩ := finSigmaFinEquiv.surjective u; obtain ⟨⟨j, y⟩, rfl⟩ := finSigmaFinEquiv.surjective v
  rw [toBlockLab_apply]; by_cases hij : i = j
  · dsimp [locLabel]; rw [dif_pos (by simp [finSigmaFinEquiv.symm_apply_apply, hij])]
    exact (hint _ _ (by simp [finSigmaFinEquiv.symm_apply_apply, hij])).symm
  · rw [locLabel_apply_ne b hq hij]; dsimp [fromBlockLab]; rw [dif_neg hij, Equiv.symm_apply_apply]
private lemma fromBlockLab_toBlockLab {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    (lab' : (i j : Fin n) → Fin (blockQ b q i j)) : fromBlockLab b hq (toBlockLab b hq lab') = lab' := by
  funext i j; apply Fin.ext; dsimp [fromBlockLab]; by_cases hij : i = j
  · subst hij; rw [dif_pos rfl]; have h1 : (lab' i i).1 < 1 := by simpa [blockQ] using (lab' i i).2
    change 0 = (lab' i i).1; omega
  · rw [dif_neg hij]
    have hfn : (fun xy : Fin (b i) × Fin (b j) =>
        (⟨(toBlockLab b hq lab' (finSigmaFinEquiv ⟨i, xy.1⟩) (finSigmaFinEquiv ⟨j, xy.2⟩)).1,
          lt_of_lt_of_eq (toBlockLab b hq lab' _ _).2 (topQ_eq q (block_ne hij xy.1 xy.2))⟩ : Fin q)) =
        (edgeEquiv b q hij).symm (lab' i j) :=
      funext fun ⟨x, y⟩ => Fin.ext (by rw [toBlockLab_apply]; exact locLabel_apply_ne b hq hij _ _ _)
    rw [hfn, Equiv.apply_symm_apply]

private noncomputable def blockPhi {K : Type u} [Field K] {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q) (i : Fin n) :
    MultilinearMap K (fun x : Fin (b i) => (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V (finSigmaFinEquiv ⟨i, x⟩))
      ((wt K (blockQ b q)).V i) where
  toFun v c := ∏ x : Fin (b i), v x (locLabel b hq i c x)
  map_update_add' v x₀ y z := by
    funext c; change (∏ x, Function.update v x₀ (y + z) x (locLabel b hq i c x)) =
      (∏ x, Function.update v x₀ y x (locLabel b hq i c x)) + (∏ x, Function.update v x₀ z x (locLabel b hq i c x))
    simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
    have hp : ∀ w, ∏ x ∈ Finset.univ.erase x₀, Function.update v x₀ w x (locLabel b hq i c x) =
        ∏ x ∈ Finset.univ.erase x₀, v x (locLabel b hq i c x) := fun w =>
      Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hp (y + z), hp y, hp z, Function.update_self, Function.update_self, Function.update_self]
    exact add_mul (y (locLabel b hq i c x₀)) (z (locLabel b hq i c x₀)) _
  map_update_smul' v x₀ r y := by
    funext c; change (∏ x, Function.update v x₀ (r • y) x (locLabel b hq i c x)) =
      r * (∏ x, Function.update v x₀ y x (locLabel b hq i c x))
    simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
    have hp : ∀ w, ∏ x ∈ Finset.univ.erase x₀, Function.update v x₀ w x (locLabel b hq i c x) =
        ∏ x ∈ Finset.univ.erase x₀, v x (locLabel b hq i c x) := fun w =>
      Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hp (r • y), hp y, Function.update_self, Function.update_self]; exact mul_assoc r (y (locLabel b hq i c x₀)) _
private lemma blockPhi_update {K : Type u} [Field K] {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q)
    (v : ∀ u, (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V u)
    (i₀ : Fin n) (x₀ : Fin (b i₀)) (w : (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V (finSigmaFinEquiv ⟨i₀, x₀⟩)) :
    (fun i : Fin n => blockPhi b hq i fun x => Function.update v (finSigmaFinEquiv ⟨i₀, x₀⟩) w (finSigmaFinEquiv ⟨i, x⟩)) =
      Function.update (fun i : Fin n => blockPhi b hq i fun x => v (finSigmaFinEquiv ⟨i, x⟩)) i₀
        (blockPhi b hq i₀ (Function.update (fun x => v (finSigmaFinEquiv ⟨i₀, x⟩)) x₀ w)) := by
  funext i; by_cases hi : i = i₀
  · subst hi; rw [Function.update_self]; congr 1; funext x; by_cases hx : x = x₀
    · subst hx; simp
    · rw [Function.update_of_ne (fun h => hx (eq_of_heq (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).2)), Function.update_of_ne hx]
  · rw [Function.update_of_ne hi]; congr 1; funext x; rw [Function.update_of_ne (block_ne hi x x₀)]
private lemma update_dec {ι : Type*} {β : ι → Type*} (i₁ i₂ : DecidableEq ι) {f : ∀ i, β i} {x : ι} (y : β x) :
    @Function.update _ _ i₁ f x y = @Function.update _ _ i₂ f x y := by rw [Subsingleton.elim i₁ i₂]
private noncomputable def blockPsi {K : Type u} [Field K] {n : ℕ} (b : Fin n → ℕ) {q : ℕ} (hq : 0 < q) :
    MultilinearMap K (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V (PiTensorProduct K (wt K (blockQ b q)).V) where
  toFun v := PiTensorProduct.tprod K fun i : Fin n => blockPhi b hq i fun x => v (finSigmaFinEquiv ⟨i, x⟩)
  map_update_add' v u₀ y z := by
    obtain ⟨⟨i₀, x₀⟩, rfl⟩ := finSigmaFinEquiv.surjective u₀
    rw [update_dec _ (instDecidableEqFin _) (y + z), update_dec _ (instDecidableEqFin _) y, update_dec _ (instDecidableEqFin _) z,
      blockPhi_update, MultilinearMap.map_update_add, MultilinearMap.map_update_add, blockPhi_update, blockPhi_update]
  map_update_smul' v u₀ r y := by
    obtain ⟨⟨i₀, x₀⟩, rfl⟩ := finSigmaFinEquiv.surjective u₀
    rw [update_dec _ (instDecidableEqFin _) (r • y), update_dec _ (instDecidableEqFin _) y,
      blockPhi_update, MultilinearMap.map_update_smul, MultilinearMap.map_update_smul, blockPhi_update]

private lemma wt_blockMap_restrict_diag {K : Type u} [Field K] {n : ℕ} (b : Fin n → ℕ) {q r : ℕ} (hq : 0 < q)
    (hR : MME.TensorObj.Restrict (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)) (MME.TensorObj.diagObj K (∑ k, b k) r)) :
    MME.TensorObj.Restrict (wt K (blockQ b q)) (MME.TensorObj.diagObj K n r) := by
  obtain ⟨f, hf⟩ := hR
  let L := PiTensorProduct.lift (blockPsi (K := K) b hq)
  let F : ∀ i : Fin n, (MME.TensorObj.diagObj K n r).V i →ₗ[K] (wt K (blockQ b q)).V i := fun i =>
    { toFun := fun g => ∑ m : Fin r, g m • (blockPhi b hq i fun x => f (finSigmaFinEquiv ⟨i, x⟩) (Pi.single m 1))
      map_add' := fun a c => (Finset.sum_congr rfl fun m _ => add_smul (a m) (c m) _).trans Finset.sum_add_distrib
      map_smul' := fun c a => (Finset.sum_congr rfl fun m _ => mul_smul c (a m) _).trans Finset.smul_sum.symm }
  refine ⟨F, ?_⟩
  have hL_tprod (v : ∀ u, (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V u) :
      L (PiTensorProduct.tprod K v) = PiTensorProduct.tprod K fun i => blockPhi b hq i fun x => v (finSigmaFinEquiv ⟨i, x⟩) :=
    PiTensorProduct.lift.tprod v
  have hL_diag : PiTensorProduct.map F (MME.TensorObj.diagObj K n r).t = L (PiTensorProduct.map f (MME.TensorObj.diagObj K (∑ k, b k) r).t) := by
    show PiTensorProduct.map F (∑ k : Fin r, PiTensorProduct.tprod K fun _ => (Pi.single k 1 : Fin r → K)) =
      L (PiTensorProduct.map f (∑ k : Fin r, PiTensorProduct.tprod K fun _ => (Pi.single k 1 : Fin r → K)))
    rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    let v_n : ∀ i : Fin n, (MME.TensorObj.diagObj K n r).V i := fun _ => (Pi.single k 1 : Fin r → K)
    let v_B : ∀ u : Fin (∑ k, b k), (MME.TensorObj.diagObj K (∑ k, b k) r).V u := fun _ => (Pi.single k 1 : Fin r → K)
    change PiTensorProduct.map F (PiTensorProduct.tprod K v_n) = L (PiTensorProduct.map f (PiTensorProduct.tprod K v_B))
    rw [PiTensorProduct.map_tprod F v_n, PiTensorProduct.map_tprod f v_B, hL_tprod]; congr 1; funext i
    change (∑ m : Fin r, (Pi.single k (1 : K) : Fin r → K) m • (blockPhi b hq i fun x => f (finSigmaFinEquiv ⟨i, x⟩) (Pi.single m 1))) = _
    rw [Finset.sum_eq_single k (fun m _ hm => by rw [Pi.single_eq_of_ne hm, zero_smul]) (fun hm => absurd (Finset.mem_univ k) hm), Pi.single_eq_same, one_smul]
  rw [hL_diag, hf]
  let S_B := Finset.univ.filter (fun lab : (u v : Fin (∑ k, b k)) → Fin (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q u v) => IsSymmLabel lab)
  let S_n := Finset.univ.filter (fun lab' : (i j : Fin n) → Fin (blockQ b q i j) => IsSymmLabel lab')
  let P_int : ((u v : Fin (∑ k, b k)) → Fin (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q u v)) → Prop :=
    fun lab => ∀ u v, (finSigmaFinEquiv.symm u).1 = (finSigmaFinEquiv.symm v).1 → (lab u v : ℕ) = 0
  change L (∑ lab ∈ S_B, PiTensorProduct.tprod K fun u => (Pi.single (lab u) (1 : K) : (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V u)) =
    ∑ lab' ∈ S_n, PiTensorProduct.tprod K fun i => (Pi.single (lab' i) (1 : K) : (wt K (blockQ b q)).V i)
  rw [map_sum, ← Finset.sum_filter_add_sum_filter_not S_B P_int]
  have hzero : (∑ lab ∈ S_B.filter (fun lab => ¬P_int lab),
      L (PiTensorProduct.tprod K fun u => (Pi.single (lab u) (1 : K) : (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V u))) = 0 := by
    refine Finset.sum_eq_zero fun lab hlab => ?_
    have hnp := (Finset.mem_filter.mp hlab).2; dsimp only [P_int] at hnp; push Not at hnp; obtain ⟨u, v, huv_eq, huv_ne⟩ := hnp
    obtain ⟨⟨i, x⟩, rfl⟩ := finSigmaFinEquiv.surjective u; simp only [finSigmaFinEquiv.symm_apply_apply] at huv_eq
    erw [hL_tprod]; refine MultilinearMap.map_coord_zero (PiTensorProduct.tprod K) i (funext fun c => ?_)
    have hloc_ne : locLabel b hq i c x ≠ lab (finSigmaFinEquiv ⟨i, x⟩) := fun heq => by
      have hv0 := congrArg Fin.val (congr_fun heq v); have hloc0 : (locLabel b hq i c x v : ℕ) = 0 := by dsimp [locLabel]; rw [dif_pos huv_eq]
      rw [hloc0] at hv0; exact huv_ne hv0.symm
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_; dsimp only; rw [Pi.single_eq_of_ne hloc_ne]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun lab' _ => toBlockLab b hq lab')
    (fun lab' hlab' => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, toBlockLab_symm b hq (Finset.mem_filter.mp hlab').2⟩,
      fun u v huv => by dsimp [toBlockLab, locLabel]; rw [dif_pos huv]⟩)
    (fun l₁ _ l₂ _ h => by rw [← fromBlockLab_toBlockLab b hq l₁, ← fromBlockLab_toBlockLab b hq l₂, h])
    (fun lab hlab => ⟨fromBlockLab b hq lab, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fromBlockLab_symm b hq (Finset.mem_filter.mp (Finset.mem_filter.mp hlab).1).2⟩, toBlockLab_fromBlockLab b hq (Finset.mem_filter.mp hlab).2⟩)
    fun lab' _ => ?_).symm
  erw [hL_tprod]; refine congrArg (PiTensorProduct.tprod K) (funext fun i => funext fun c => ?_); simp_rw [toBlockLab_apply]
  change (Pi.single (lab' i) (1 : K) : (wt K (blockQ b q)).V i) c = ∏ x : Fin (b i),
    (Pi.single (locLabel b hq i (lab' i) x) (1 : K) : (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ k, b k))) q)).V (finSigmaFinEquiv ⟨i, x⟩)) (locLabel b hq i c x)
  by_cases hc : c = lab' i
  · subst hc; rw [Pi.single_eq_same]; refine (Finset.prod_eq_one fun x _ => ?_).symm; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hc]; obtain ⟨x, hx⟩ := locLabel_ne_of_ne b hq hc
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (by rw [Pi.single_eq_of_ne hx])).symm

private lemma wt_kronPow_iso {K : Type u} [Field K] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℕ) (hQs : Q.IsSymm) (hQp : ∀ i j, 0 < Q i j) (k : ℕ) (hk : 1 ≤ k) :
    MME.TensorObj.Isomorphic (MME.TensorObj.kronPow (wt K Q) k) (wt K (fun i j => Q i j ^ k)) := by
  rw [← MME.TensorQ.toQ_eq_iff, MME.TensorQ.toQ_kronPow]; induction k, hk using Nat.le_induction with
  | base => rw [pow_one]; exact congrArg (fun M => MME.TensorQ.toQ (wt K M)) (by ext i j; exact (pow_one (Q i j)).symm)
  | succ m hm ih =>
    let Qm : Matrix (Fin d) (Fin d) ℕ := fun i j => Q i j ^ m
    have hQm_s : Qm.IsSymm := by ext i j; exact congrArg (· ^ m) (hQs.apply i j)
    rw [pow_succ, ih, (GraphTensorCP_wt_tensorQ_mul (K := K) (n := d)).1 Qm Q hQm_s (fun i j => pow_pos (hQp i j) m) hQs hQp]
    exact congrArg (fun M => MME.TensorQ.toQ (wt K M)) (by ext i j; exact (pow_succ (Q i j) m).symm)

theorem solution {K : Type u} [Field K] {n : ℕ} (b : Fin n → ℕ) (hb : 2 ≤ ∑ i, b i) :
    MME.tensorAsymptoticRank (wt K (fun i j => if i = j then 1 else 2 ^ (b i * b j))) ≤
    MME.tensorAsymptoticRank (wt K (graphDim (⊤ : SimpleGraph (Fin (∑ i, b i))) 2)) := by
  let B := ∑ i : Fin n, b i
  have hB : 1 < B := by omega
  let Q_b : Matrix (Fin n) (Fin n) ℕ := blockQ b 2
  let Q_K : Matrix (Fin B) (Fin B) ℕ := graphDim (⊤ : SimpleGraph (Fin B)) 2
  have hQ_b_symm : Q_b.IsSymm := by ext i j; dsimp [Q_b, blockQ]; split_ifs with h1 h2 <;> simp_all [mul_comm]
  have hQ_b_pos : ∀ i j, 0 < Q_b i j := fun i j => by dsimp [Q_b, blockQ]; split_ifs; exact one_pos; exact pow_pos zero_lt_two _
  have hQ_K_symm : Q_K.IsSymm := by ext u v; simp [Q_K, graphDim, SimpleGraph.adj_comm]
  have hQ_K_pos : ∀ u v, 0 < Q_K u v := fun u v => by dsimp [Q_K, graphDim]; split_ifs <;> omega
  refine ciInf_mono ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩ fun m => Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) (by positivity)
  let k := m + 1
  have hne : {r | MME.TensorObj.Restrict (MME.TensorObj.kronPow (wt K Q_K) k) (MME.TensorObj.diagObj K B r)}.Nonempty := by
    obtain ⟨r, hr⟩ := (MME.TensorQ.tensorStrassen K B hB).upper_archimedean (MME.TensorQ.toQ (MME.TensorObj.kronPow (wt K Q_K) k))
    exact ⟨r, by change MME.TensorQ.le _ _ at hr; rwa [MME.TensorQ.natCast_eq, MME.TensorQ.le_toQ] at hr⟩
  have hiso_K := wt_kronPow_iso (K := K) Q_K hQ_K_symm hQ_K_pos k (Nat.succ_pos m)
  rw [show (fun u v => Q_K u v ^ k) = graphDim (⊤ : SimpleGraph (Fin B)) (2 ^ k) from by ext u v; dsimp [Q_K, graphDim]; split_ifs <;> simp] at hiso_K
  have hR_b := wt_blockMap_restrict_diag b (pow_pos zero_lt_two k) (MME.TensorObj.Restrict.trans hiso_K.2 (Nat.sInf_mem hne))
  have hiso_b := wt_kronPow_iso (K := K) Q_b hQ_b_symm hQ_b_pos k (Nat.succ_pos m)
  rw [show (fun i j => Q_b i j ^ k) = blockQ b (2 ^ k) from by ext i j; dsimp [Q_b, blockQ]; split_ifs <;> [simp; rw [← pow_mul, ← pow_mul, mul_comm (b i * b j) k]]] at hiso_b
  exact Nat.sInf_le (MME.TensorObj.Restrict.trans hiso_b.1 hR_b)

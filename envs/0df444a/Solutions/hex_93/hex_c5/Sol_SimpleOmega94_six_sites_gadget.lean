-- Prove2me | solution 1 for SimpleOmega94.six_sites_gadget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:29:20.886675+00:00
-- url     : https://prove2.me/submissions/e72ae857-6a31-4a03-ad5e-9cee36f2c65e

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_b9.hex_95.Thm_SimpleOmega94_strict_comparison
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators PiTensorProduct TensorProduct Filter Topology
open scoped Classical

namespace SimpleOmega94.SixSitesGadget

/-! ## Section 1: Concrete 6-site graph, tensor helpers, and spectral bound `λ₀ < 2` -/

/-- The 8 permitted row/column edges on `Fin 6` (`0=A, 1=B, 2=C, 3=D, 4=M, 5=N`):
first 4 are row pairs (`ND, CM, CB, MB`), last 4 are column pairs (`AN, AC, NC, DM`). -/
private def ePerm : Fin 8 → Fin 6 × Fin 6 :=
  ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]

private lemma ePerm_ne (e : Fin 8) : (ePerm e).1 ≠ (ePerm e).2 := by
  fin_cases e <;> decide

/-- Build an isomorphism of `MME.TensorObj` from mode-wise `LinearEquiv`s matching `.t`. -/
private lemma isomorphic_of_linearEquiv {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (e : ∀ s : Fin d, X.V s ≃ₗ[K] Y.V s)
    (ht : PiTensorProduct.map (fun s => (e s).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  refine ⟨⟨fun s => (e s).symm.toLinearMap, ?_⟩, ⟨fun s => (e s).toLinearMap, ht⟩⟩
  rw [← ht, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun s => (e s).symm.toLinearMap ∘ₗ (e s).toLinearMap) =
      (fun s => (LinearMap.id : X.V s →ₗ[K] X.V s)) := by
    funext s; ext x; simp
  rw [hid, PiTensorProduct.map_id]; rfl

/-- Linear equivalence `(A → K) ⊗[K] (B → K) ≃ₗ[K] (C → K)` induced by `e : A × B ≃ C`,
carrying `Pi.single a 1 ⊗ₜ Pi.single b 1` to `Pi.single (e (a, b)) 1`. -/
private def funTensorEquiv (K : Type) [Field K] {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] (e : A × B ≃ C) :
    (A → K) ⊗[K] (B → K) ≃ₗ[K] (C → K) :=
  ((Pi.basisFun K A).tensorProduct (Pi.basisFun K B)).equiv (Pi.basisFun K C) e

private lemma funTensorEquiv_single (K : Type) [Field K] {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A × B ≃ C) (a : A) (b : B) :
    funTensorEquiv K e (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K)) =
      Pi.single (e (a, b)) (1 : K) := by
  have h1 : (Pi.single a (1 : K) : A → K) = Pi.basisFun K A a := by
    ext x; simp [Pi.basisFun_apply]
  have h2 : (Pi.single b (1 : K) : B → K) = Pi.basisFun K B b := by
    ext x; simp [Pi.basisFun_apply]
  have h3 : (Pi.single (e (a, b)) (1 : K) : C → K) = Pi.basisFun K C (e (a, b)) := by
    ext x; simp [Pi.basisFun_apply]
  rw [h1, h2, h3]
  unfold funTensorEquiv
  rw [← Module.Basis.tensorProduct_apply, Module.Basis.equiv_apply]

/-- Mode-wise `interchange` on pure tensors. -/
private lemma interchange_tprod {K : Type} [Field K] {d : ℕ}
    {V W : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

/-- `oneObj.t ≠ 0` over any field. -/
private lemma oneObj_t_ne_zero (K : Type) [Field K] {d : ℕ} :
    (MME.TensorObj.oneObj : MME.TensorObj K d).t ≠ 0 := by
  intro h
  have h0 : (tprod K (fun _ : Fin d => (1 : K))) = 0 := h
  have h1 := congrArg (PiTensorProduct.constantBaseRingEquiv (Fin d) K) h0
  rw [PiTensorProduct.constantBaseRingEquiv_tprod, map_zero] at h1
  simp at h1

/-- Nonzeroness of a tensor object matches nonzeroness in `TensorQ`. -/
private lemma toQ_ne_zero_iff {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (X : MME.TensorObj K d) : MME.TensorQ.toQ X ≠ 0 ↔ X.t ≠ 0 := by
  constructor
  · intro hne ht0
    apply hne
    have h := (MME.TensorQ.tensorStrassen K d hd).lower_archimedean (MME.TensorQ.toQ X)
    rcases h with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨f, hf⟩ := h1
      rw [ht0, map_zero] at hf
      exact oneObj_t_ne_zero K hf.symm
  · intro ht hq
    have hres : MME.TensorObj.Restrict X MME.TensorObj.zeroObj :=
      (MME.TensorQ.toQ_eq_iff.mp hq).1
    obtain ⟨f, hf⟩ := hres
    have hz : (MME.TensorObj.zeroObj : MME.TensorObj K d).t = 0 := rfl
    rw [hz, map_zero] at hf
    exact ht hf.symm

/-- `edgeObj K d i j q` is nonzero whenever `0 < q`. -/
private lemma edgeObj_t_ne_zero (K : Type) [Field K] {d : ℕ} (i j : Fin d)
    (q : ℕ) (hq : 0 < q) : (edgeObj K d i j q).t ≠ 0 := by
  by_cases hij : i = j
  · have hEq : edgeObj K d i j q = MME.TensorObj.oneObj := by
      unfold edgeObj; rw [dif_pos hij]
    rw [hEq]; exact oneObj_t_ne_zero K
  · let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    let t0 : PiTensorProduct K (finSpace K dims) :=
      ∑ k : Fin q, tprod K (s := finSpace K dims) fun s =>
        if hs : s = i ∨ s = j then
          Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)
    have hEq : edgeObj K d i j q = mkFinObj K dims t0 := by
      unfold edgeObj; rw [dif_neg hij]
    rw [hEq]
    intro h0
    change t0 = 0 at h0
    let B := Basis.piTensorProduct (fun s : Fin d => Pi.basisFun K (Fin (dims s)))
    let idx0 : ∀ s : Fin d, Fin (dims s) := fun s =>
      ⟨0, by dsimp [dims]; split_ifs <;> omega⟩
    have hrepr : B.repr t0 idx0 = 1 := by
      dsimp only [t0]
      rw [map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
      · rw [Basis.piTensorProduct_repr_tprod_apply]
        refine Finset.prod_eq_one fun s _ => ?_
        split_ifs with hs <;> simp [Pi.basisFun_repr, idx0]
      · intro k _ hk0
        rw [Basis.piTensorProduct_repr_tprod_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [dif_pos (Or.inl rfl), Pi.basisFun_repr]
        have hne : (⟨k.1, by simp only [dims, if_pos (Or.inl rfl)]; exact k.2⟩ : Fin (dims i)) ≠ idx0 i := by
          intro heq
          have hv : k.1 = 0 := congrArg Fin.val heq
          exact hk0 (Fin.ext hv)
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, map_zero, Finsupp.zero_apply] at hrepr
    exact zero_ne_one hrepr

/-- Dimension of the `e`-th edge slot at site `s` in `edgeMonomial K w`. -/
private def siteEdgeDim (w : Fin 8 → ℕ) (s : Fin 6) (e : Fin 8) : ℕ :=
  if (ePerm e).1 = s ∨ (ePerm e).2 = s then 2 ^ w e else 1

/-- Local index tuple at site `s` for edge widths `w`. -/
private abbrev SiteIdx (w : Fin 8 → ℕ) (s : Fin 6) : Type :=
  ∀ e : Fin 8, Fin (siteEdgeDim w s e)

/-- Project a global wire assignment `wire : ∀ e, Fin (2 ^ w e)` to site `s`. -/
private def projSite {w : Fin 8 → ℕ} (wire : ∀ e : Fin 8, Fin (2 ^ w e))
    (s : Fin 6) : SiteIdx w s := fun e =>
  if h : (ePerm e).1 = s ∨ (ePerm e).2 = s then
    ⟨(wire e).1, by simp only [siteEdgeDim, if_pos h]; exact (wire e).2⟩
  else
    ⟨0, by simp only [siteEdgeDim, if_neg h]; omega⟩

/-- Concrete 6-site tensor realizing `∏ e : Fin 8, E_{ePerm e}(2 ^ w e)`. -/
@[reducible]
private def edgeMonomial (K : Type) [Field K] (w : Fin 8 → ℕ) : MME.TensorObj K 6 where
  V s := SiteIdx w s → K
  acg _ := inferInstance
  mod _ := inferInstance
  fin _ := inferInstance
  t := ∑ wire : ∀ e : Fin 8, Fin (2 ^ w e),
    tprod K (s := fun s => SiteIdx w s → K) (fun s => Pi.single (projSite wire s) (1 : K))

private lemma toQ_edgeMonomial_zero (K : Type) [Field K] :
    MME.TensorQ.toQ (edgeMonomial K (fun _ => 0)) = 1 := by
  apply Quotient.sound
  let idx0 (s : Fin 6) : SiteIdx (fun _ => 0) s := fun e =>
    ⟨0, by simp only [siteEdgeDim, pow_zero]; split_ifs <;> omega⟩
  have huniq : ∀ (s : Fin 6) (a : SiteIdx (fun _ => 0) s), a = idx0 s := by
    intro s a; funext e; apply Fin.ext
    have h := (a e).2
    dsimp only [siteEdgeDim, idx0] at h ⊢
    split_ifs at h <;> simp at h <;> omega
  let e (s : Fin 6) : (SiteIdx (fun _ => 0) s → K) ≃ₗ[K] K :=
    { toFun := fun f => f (idx0 s)
      invFun := fun c _ => c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by funext a; rw [huniq s a]
      right_inv := fun _ => rfl }
  refine isomorphic_of_linearEquiv e ?_
  change PiTensorProduct.map (fun s => (e s).toLinearMap) (edgeMonomial K (fun _ => 0)).t =
    (MME.TensorObj.oneObj : MME.TensorObj K 6).t
  dsimp only [edgeMonomial, MME.TensorObj.oneObj]
  rw [map_sum]
  let w0 : ∀ _ : Fin 8, Fin (2 ^ 0) := fun _ => ⟨0, by norm_num⟩
  rw [Finset.sum_eq_single w0]
  · rw [PiTensorProduct.map_tprod]
    congr 1; funext s
    change (Pi.single (projSite w0 s) (1 : K) : SiteIdx (fun _ => 0) s → K) (idx0 s) = 1
    rw [huniq s (projSite w0 s), Pi.single_eq_same]
  · intro wire _ hne
    exfalso; apply hne; funext e'; apply Fin.ext; have := (wire e').2; omega
  · intro h; exact absurd (Finset.mem_univ _) h

private def edgePairEquiv (w : Fin 8 → ℕ) (e₀ : Fin 8) (s : Fin 6) :
    SiteIdx w s × Fin (if s = (ePerm e₀).1 ∨ s = (ePerm e₀).2 then 2 else 1) ≃
      SiteIdx (Function.update w e₀ (w e₀ + 1)) s where
  toFun := fun ⟨loc, b⟩ e =>
    if he : e = e₀ then
      if hs : (ePerm e₀).1 = s ∨ (ePerm e₀).2 = s then
        ⟨(loc e₀).1 + 2 ^ w e₀ * b.1, by
          have h1 : (loc e₀).1 < 2 ^ w e₀ := by
            simpa only [siteEdgeDim, if_pos hs] using (loc e₀).2
          have hs' : s = (ePerm e₀).1 ∨ s = (ePerm e₀).2 := by
            rcases hs with h | h <;> simp [h]
          have h2 : b.1 < 2 := by simpa only [if_pos hs'] using b.2
          subst he
          simp only [siteEdgeDim, if_pos hs, Function.update_self, pow_succ]
          nlinarith⟩
      else
        ⟨0, by subst he; simp only [siteEdgeDim, if_neg hs]; omega⟩
    else
      ⟨(loc e).1, by
        simpa only [siteEdgeDim, Function.update_of_ne he] using (loc e).2⟩
  invFun := fun loc' =>
    (fun e =>
      if he : e = e₀ then
        if hs : (ePerm e₀).1 = s ∨ (ePerm e₀).2 = s then
          ⟨(loc' e₀).1 % 2 ^ w e₀, by
            simp only [siteEdgeDim, if_pos hs, he]
            exact Nat.mod_lt _ (by positivity)⟩
        else
          ⟨0, by subst he; simp only [siteEdgeDim, if_neg hs]; omega⟩
      else
        ⟨(loc' e).1, by
          simpa only [siteEdgeDim, Function.update_of_ne he] using (loc' e).2⟩,
     if hs : (ePerm e₀).1 = s ∨ (ePerm e₀).2 = s then
       ⟨(loc' e₀).1 / 2 ^ w e₀, by
         have hs' : s = (ePerm e₀).1 ∨ s = (ePerm e₀).2 := by rcases hs with h | h <;> simp [h]
         have hlt : (loc' e₀).1 < 2 ^ w e₀ * 2 := by
           simpa only [siteEdgeDim, if_pos hs, Function.update_self, pow_succ] using (loc' e₀).2
         simp only [if_pos hs']
         exact Nat.div_lt_of_lt_mul (by linarith)⟩
     else
       ⟨0, by
         have hs' : ¬ (s = (ePerm e₀).1 ∨ s = (ePerm e₀).2) := by
           intro h; apply hs; rcases h with h | h <;> simp [h]
         simp only [if_neg hs']; omega⟩)
  left_inv := fun ⟨loc, b⟩ => by
    apply Prod.ext
    · funext e; apply Fin.ext
      by_cases he : e = e₀
      · subst he
        by_cases hs : (ePerm e).1 = s ∨ (ePerm e).2 = s
        · simp only [↓reduceDIte, hs]
          have h1 : (loc e).1 < 2 ^ w e := by
            simpa only [siteEdgeDim, if_pos hs] using (loc e).2
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
        · simp only [↓reduceDIte, hs]
          have := (loc e).2; simp only [siteEdgeDim, if_neg hs] at this; omega
      · simp [he]
    · apply Fin.ext
      by_cases hs : (ePerm e₀).1 = s ∨ (ePerm e₀).2 = s
      · simp only [↓reduceDIte, hs]
        have h1 : (loc e₀).1 < 2 ^ w e₀ := by
          simpa only [siteEdgeDim, if_pos hs] using (loc e₀).2
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add]
      · simp only [↓reduceDIte, hs]
        have hs' : ¬ (s = (ePerm e₀).1 ∨ s = (ePerm e₀).2) := by
          intro h; apply hs; rcases h with h | h <;> simp [h]
        have := b.2; simp only [if_neg hs'] at this; omega
  right_inv := fun loc' => by
    funext e; apply Fin.ext
    by_cases he : e = e₀
    · subst he
      by_cases hs : (ePerm e).1 = s ∨ (ePerm e).2 = s
      · simp only [↓reduceDIte, hs]
        have := Nat.mod_add_div (loc' e).1 (2 ^ w e)
        omega
      · simp only [↓reduceDIte, hs]
        have := (loc' e).2; simp only [siteEdgeDim, if_neg hs] at this; omega
    · simp [he]

private def edgeWireEquiv (w : Fin 8 → ℕ) (e₀ : Fin 8) :
    ((∀ e : Fin 8, Fin (2 ^ w e)) × Fin 2) ≃
      (∀ e : Fin 8, Fin (2 ^ Function.update w e₀ (w e₀ + 1) e)) where
  toFun := fun ⟨wire, b⟩ e =>
    if he : e = e₀ then
      ⟨(wire e₀).1 + 2 ^ w e₀ * b.1, by
        subst he; simp only [Function.update_self, pow_succ]
        have := (wire e).2; have := b.2; nlinarith⟩
    else
      ⟨(wire e).1, by simp only [Function.update_of_ne he]; exact (wire e).2⟩
  invFun := fun wire' =>
    (fun e =>
      if he : e = e₀ then
        ⟨(wire' e₀).1 % 2 ^ w e₀, by rw [he]; exact Nat.mod_lt _ (by positivity)⟩
      else
        ⟨(wire' e).1, by simpa only [Function.update_of_ne he] using (wire' e).2⟩,
     ⟨(wire' e₀).1 / 2 ^ w e₀, by
       have hlt : (wire' e₀).1 < 2 ^ w e₀ * 2 := by
         simpa only [Function.update_self, pow_succ] using (wire' e₀).2
       exact Nat.div_lt_of_lt_mul (by linarith)⟩)
  left_inv := fun ⟨wire, b⟩ => by
    apply Prod.ext
    · funext e; apply Fin.ext
      by_cases he : e = e₀
      · subst he; simp only [↓reduceDIte]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wire e).2]
      · simp [he]
    · apply Fin.ext; simp only [↓reduceDIte]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (wire e₀).2, zero_add]
  right_inv := fun wire' => by
    funext e; apply Fin.ext
    by_cases he : e = e₀
    · subst he; simp only [↓reduceDIte]; have := Nat.mod_add_div (wire' e).1 (2 ^ w e); omega
    · simp [he]

private lemma edgeMonomial_update_iso (K : Type) [Field K] (w : Fin 8 → ℕ) (e₀ : Fin 8) :
    MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (edgeMonomial K w)
        (edgeObj K 6 (ePerm e₀).1 (ePerm e₀).2 2))
      (edgeMonomial K (Function.update w e₀ (w e₀ + 1))) := by
  let w' := Function.update w e₀ (w e₀ + 1)
  have hne : (ePerm e₀).1 ≠ (ePerm e₀).2 := ePerm_ne e₀
  let dims : Fin 6 → ℕ := fun s => if s = (ePerm e₀).1 ∨ s = (ePerm e₀).2 then 2 else 1
  have hEdgeEq : edgeObj K 6 (ePerm e₀).1 (ePerm e₀).2 2 =
      mkFinObj K dims (∑ b : Fin 2, tprod K (s := finSpace K dims) fun s =>
        if hs : s = (ePerm e₀).1 ∨ s = (ePerm e₀).2 then
          Pi.single (⟨b.1, by simp only [dims, if_pos hs]; exact b.2⟩ : Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)) := by
    unfold edgeObj; rw [dif_neg hne]
  have hgen : ∀ (E : MME.TensorObj K 6) (heq : E = mkFinObj K dims (∑ b : Fin 2,
      tprod K (s := finSpace K dims) fun s =>
        if hs : s = (ePerm e₀).1 ∨ s = (ePerm e₀).2 then
          Pi.single (⟨b.1, by simp only [dims, if_pos hs]; exact b.2⟩ : Fin (dims s)) (1 : K)
        else
          Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K))),
      MME.TensorObj.Isomorphic (MME.TensorObj.kron (edgeMonomial K w) E) (edgeMonomial K w') := by
    rintro _ rfl
    refine isomorphic_of_linearEquiv (fun s => funTensorEquiv K (edgePairEquiv w e₀ s)) ?_
    change PiTensorProduct.map (fun s => (funTensorEquiv K (edgePairEquiv w e₀ s)).toLinearMap)
        (MME.interchange (edgeMonomial K w).t (mkFinObj K dims _).t) = (edgeMonomial K w').t
    dsimp only [edgeMonomial, mkFinObj]
    rw [map_sum MME.interchange, LinearMap.sum_apply, map_sum]
    have hstep : ∀ wire : ∀ e : Fin 8, Fin (2 ^ w e),
        PiTensorProduct.map (fun s => (funTensorEquiv K (edgePairEquiv w e₀ s)).toLinearMap)
          ((MME.interchange (tprod K (s := fun s => SiteIdx w s → K) (fun s => Pi.single (projSite wire s) (1 : K))))
            (∑ b : Fin 2, tprod K (s := finSpace K dims) fun s =>
              if hs : s = (ePerm e₀).1 ∨ s = (ePerm e₀).2 then
                Pi.single (⟨b.1, by simp only [dims, if_pos hs]; exact b.2⟩ : Fin (dims s)) (1 : K)
              else
                Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K))) =
        ∑ b : Fin 2, tprod K (s := fun s => SiteIdx w' s → K)
          (fun s => Pi.single (projSite (edgeWireEquiv w e₀ (wire, b)) s) (1 : K)) := by
      intro wire
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [interchange_tprod, PiTensorProduct.map_tprod]
      congr 1; funext s
      simp only [LinearEquiv.coe_coe]
      by_cases hs : s = (ePerm e₀).1 ∨ s = (ePerm e₀).2
      · rw [dif_pos hs, funTensorEquiv_single]
        congr 1; funext e; apply Fin.ext
        by_cases he : e = e₀
        · subst he
          have hs' : (ePerm e).1 = s ∨ (ePerm e).2 = s := by rcases hs with h | h <;> simp [h]
          simp [edgePairEquiv, projSite, edgeWireEquiv, hs']
        · by_cases hse : (ePerm e).1 = s ∨ (ePerm e).2 = s <;>
            simp [edgePairEquiv, projSite, edgeWireEquiv, he, hse]
      · rw [dif_neg hs, funTensorEquiv_single]
        congr 1; funext e; apply Fin.ext
        by_cases he : e = e₀
        · subst he
          have hs' : ¬ ((ePerm e).1 = s ∨ (ePerm e).2 = s) := by
            intro h; apply hs; rcases h with h | h <;> simp [h]
          simp [edgePairEquiv, projSite, hs']
        · by_cases hse : (ePerm e).1 = s ∨ (ePerm e).2 = s <;>
            simp [edgePairEquiv, projSite, edgeWireEquiv, he, hse]
    simp_rw [hstep]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (edgeWireEquiv w e₀) _ _ (fun _ => rfl)
  exact hgen (edgeObj K 6 (ePerm e₀).1 (ePerm e₀).2 2) hEdgeEq

private lemma toQ_edgeMonomial (K : Type) [Field K] (w : Fin 8 → ℕ) :
    MME.TensorQ.toQ (edgeMonomial K w) =
      ∏ e : Fin 8, (MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2)) ^ (w e) := by
  suffices h : ∀ n : ℕ, ∀ w : Fin 8 → ℕ, (∑ e : Fin 8, w e) = n →
      MME.TensorQ.toQ (edgeMonomial K w) =
        ∏ e : Fin 8, (MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2)) ^ (w e) by
    exact h _ w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    have hw0 : w = fun _ => 0 := by
      funext e
      have hle : w e ≤ ∑ e' : Fin 8, w e' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      omega
    subst hw0
    simp only [pow_zero, Finset.prod_const_one, toQ_edgeMonomial_zero]
  | succ n ih =>
    intro w hw
    have hex : ∃ e₀ : Fin 8, 0 < w e₀ := by
      by_contra hall; push Not at hall
      have : ∑ e : Fin 8, w e = 0 := Finset.sum_eq_zero fun e _ => Nat.le_zero.mp (hall e)
      omega
    obtain ⟨e₀, he₀⟩ := hex
    let w₀ : Fin 8 → ℕ := Function.update w e₀ (w e₀ - 1)
    have hupd : Function.update w₀ e₀ (w₀ e₀ + 1) = w := by
      funext e
      by_cases he : e = e₀
      · subst he; simp only [w₀, Function.update_self]; omega
      · simp [w₀, he]
    have hsum0 : ∑ e : Fin 8, w₀ e = n := by
      have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ e₀)
      have h2 := Finset.add_sum_erase Finset.univ w₀ (Finset.mem_univ e₀)
      have hrest : ∑ e ∈ Finset.univ.erase e₀, w₀ e = ∑ e ∈ Finset.univ.erase e₀, w e :=
        Finset.sum_congr rfl fun e he => Function.update_of_ne (Finset.ne_of_mem_erase he) _ _
      have hw0e : w₀ e₀ = w e₀ - 1 := Function.update_self e₀ (w e₀ - 1) w
      omega
    have hiso := edgeMonomial_update_iso K w₀ e₀
    rw [hupd] at hiso
    have hq : MME.TensorQ.toQ (edgeMonomial K w) =
        MME.TensorQ.toQ (edgeMonomial K w₀) *
          MME.TensorQ.toQ (edgeObj K 6 (ePerm e₀).1 (ePerm e₀).2 2) :=
      (Quotient.sound hiso).symm
    rw [hq, ih w₀ hsum0]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun e => (MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2)) ^ (w e)) (Finset.mem_univ e₀)]
    have hrest : ∏ e ∈ Finset.univ.erase e₀, (MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2)) ^ (w₀ e) =
        ∏ e ∈ Finset.univ.erase e₀, (MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2)) ^ (w e) :=
      Finset.prod_congr rfl fun e he => by rw [show w₀ e = w e from Function.update_of_ne (Finset.ne_of_mem_erase he) _ _]
    rw [hrest]
    have hw0e : w₀ e₀ + 1 = w e₀ := by simp only [w₀, Function.update_self]; omega
    rw [mul_right_comm, ← pow_succ, hw0e]

/-- The 5 spanning-tree edges (`ND=0, MB=3, AN=4, NC=6, DM=7`) indicator. -/
private def wTree : Fin 8 → ℕ := ![1, 0, 0, 1, 1, 0, 1, 1]

/-- `diagObj K 6 2` restricts to `edgeMonomial K wTree`. -/
private lemma diagObj_two_restrict_tree (K : Type) [Field K] :
    MME.TensorObj.Restrict (MME.TensorObj.diagObj K 6 2) (edgeMonomial K wTree) := by
  let constIdx (s : Fin 6) (b : Fin 2) : SiteIdx wTree s := fun e =>
    if h : ((ePerm e).1 = s ∨ (ePerm e).2 = s) ∧ wTree e = 1 then
      ⟨b.1, by simp only [siteEdgeDim, if_pos h.1, h.2, pow_one]; exact b.2⟩
    else
      ⟨0, by
        simp only [siteEdgeDim]
        by_cases h1 : (ePerm e).1 = s ∨ (ePerm e).2 = s
        · rw [if_pos h1]
          have h0 : wTree e = 0 := by fin_cases e <;> simp_all [wTree]
          rw [h0]; norm_num
        · rw [if_neg h1]; norm_num⟩
  let f (s : Fin 6) : (SiteIdx wTree s → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v b => v (constIdx s b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  change PiTensorProduct.map f (edgeMonomial K wTree).t = (MME.TensorObj.diagObj K 6 2).t
  dsimp only [edgeMonomial, MME.TensorObj.diagObj]
  rw [map_sum]
  let constWire (b : Fin 2) : ∀ e : Fin 8, Fin (2 ^ wTree e) := fun e =>
    if h : wTree e = 1 then ⟨b.1, by rw [h, pow_one]; exact b.2⟩
    else ⟨0, by positivity⟩
  have hterm : ∀ wire : ∀ e : Fin 8, Fin (2 ^ wTree e),
      PiTensorProduct.map f (tprod K (s := fun s => SiteIdx wTree s → K)
        (fun s => Pi.single (projSite wire s) (1 : K))) =
      if ∃ b : Fin 2, wire = constWire b then
        tprod K (fun _ : Fin 6 => (Pi.single (wire 0) (1 : K) : Fin 2 → K))
      else 0 := by
    intro wire
    rw [PiTensorProduct.map_tprod]
    by_cases hconst : ∃ b : Fin 2, wire = constWire b
    · rw [if_pos hconst]
      rcases hconst with ⟨b, rfl⟩
      have hw0 : constWire b 0 = b := by ext; simp [constWire, wTree]
      rw [hw0]
      congr 1; funext s; funext b'
      change (Pi.single (projSite (constWire b) s) (1 : K) : SiteIdx wTree s → K) (constIdx s b') =
        (Pi.single b (1 : K) : Fin 2 → K) b'
      by_cases hbb : b' = b
      · subst hbb
        have hpeq : projSite (constWire b') s = constIdx s b' := by
          funext e; apply Fin.ext
          fin_cases s <;> fin_cases e <;> simp [projSite, constWire, constIdx, ePerm, wTree]
        rw [hpeq, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hbb]
        have hpne : constIdx s b' ≠ projSite (constWire b) s := by
          intro heq
          have hval : ∀ e : Fin 8, (constIdx s b' e).1 = (projSite (constWire b) s e).1 :=
            fun e => congrArg Fin.val (congrFun heq e)
          apply hbb
          apply Fin.ext
          fin_cases s
          · simpa [constIdx, projSite, constWire, ePerm, wTree] using hval 4
          · simpa [constIdx, projSite, constWire, ePerm, wTree] using hval 3
          · simpa [constIdx, projSite, constWire, ePerm, wTree] using hval 6
          · simpa [constIdx, projSite, constWire, ePerm, wTree] using hval 0
          · simpa [constIdx, projSite, constWire, ePerm, wTree] using hval 7
          · simpa [constIdx, projSite, constWire, ePerm, wTree] using hval 0
        simp [hpne]
    · rw [if_neg hconst]
      have hbad : ∃ s : Fin 6, f s (Pi.single (projSite wire s) (1 : K)) = 0 := by
        by_contra hall
        push Not at hall
        have hsite : ∀ s : Fin 6, ∃ b : Fin 2, projSite wire s = constIdx s b := by
          intro s
          have hne := hall s
          by_contra hno; push Not at hno
          apply hne; funext b
          change (Pi.single (projSite wire s) (1 : K) : SiteIdx wTree s → K) (constIdx s b) = 0
          simp [Ne.symm (hno b)]
        obtain ⟨b3, hb3⟩ := hsite 3
        obtain ⟨b4, hb4⟩ := hsite 4
        obtain ⟨b5, hb5⟩ := hsite 5
        have h30 : (wire 0).1 = b3.1 := by
          have := congrArg Fin.val (congrFun hb3 0); simpa [projSite, constIdx, ePerm, wTree] using this
        have h37 : (wire 7).1 = b3.1 := by
          have := congrArg Fin.val (congrFun hb3 7); simpa [projSite, constIdx, ePerm, wTree] using this
        have h47 : (wire 7).1 = b4.1 := by
          have := congrArg Fin.val (congrFun hb4 7); simpa [projSite, constIdx, ePerm, wTree] using this
        have h43 : (wire 3).1 = b4.1 := by
          have := congrArg Fin.val (congrFun hb4 3); simpa [projSite, constIdx, ePerm, wTree] using this
        have h50 : (wire 0).1 = b5.1 := by
          have := congrArg Fin.val (congrFun hb5 0); simpa [projSite, constIdx, ePerm, wTree] using this
        have h54 : (wire 4).1 = b5.1 := by
          have := congrArg Fin.val (congrFun hb5 4); simpa [projSite, constIdx, ePerm, wTree] using this
        have h56 : (wire 6).1 = b5.1 := by
          have := congrArg Fin.val (congrFun hb5 6); simpa [projSite, constIdx, ePerm, wTree] using this
        apply hconst
        refine ⟨b5, ?_⟩
        funext e; apply Fin.ext
        fin_cases e
        · simp [constWire, wTree, h50]
        · have := (wire 1).2; simp [constWire, wTree] at this ⊢; omega
        · have := (wire 2).2; simp [constWire, wTree] at this ⊢; omega
        · simp [constWire, wTree]; omega
        · simp [constWire, wTree, h54]
        · have := (wire 5).2; simp [constWire, wTree] at this ⊢; omega
        · simp [constWire, wTree, h56]
        · simp [constWire, wTree]; omega
      obtain ⟨s, hs⟩ := hbad
      exact MultilinearMap.map_coord_zero (tprod K) s hs
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun wire : ∀ e : Fin 8, Fin (2 ^ wTree e) => ∃ b : Fin 2, wire = constWire b) =
      Finset.univ.image constWire := by
    ext wire; simp [eq_comm]
  rw [hfilt, Finset.sum_image]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hw0 : constWire b 0 = b := by ext; simp [constWire, wTree]
    rw [hw0]
  · intro b1 _ b2 _ heq
    have := congrArg Fin.val (congrFun heq 0)
    simpa [constWire, wTree] using Fin.ext this

/-- Maximum distance over the 8 permitted edges for a price `P` on `Fin 6`. -/
private def maxPermDist {K : Type} [Field K] (P : Price K 6 (by decide)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun e : Fin 8 => P.dist (ePerm e).1 (ePerm e).2)

private lemma dist_le_maxPermDist {K : Type} [Field K] (P : Price K 6 (by decide)) (e : Fin 8) :
    P.dist (ePerm e).1 (ePerm e).2 ≤ maxPermDist P :=
  Finset.le_sup' (fun e : Fin 8 => P.dist (ePerm e).1 (ePerm e).2) (Finset.mem_univ e)

private lemma eval_edgeMonomial {K : Type} [Field K] (P : Price K 6 (by decide)) (w : Fin 8 → ℕ) :
    P.eval (edgeMonomial K w) =
      (∑ e : Fin 8, (w e : ℝ) * P.dist (ePerm e).1 (ePerm e).2) * Real.log 2 := by
  cases P with
  | none =>
    simp [Price.eval, Price.dist]
  | some H =>
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [Price.eval, Price.dist, toQ_edgeMonomial]
    rw [map_prod]
    have hpos : ∀ e ∈ (Finset.univ : Finset (Fin 8)),
        H.point ((MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2)) ^ w e) ≠ 0 := by
      intro e _
      rw [map_pow]
      have hne : MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2) ≠ 0 :=
        (toQ_ne_zero_iff (by decide) _).mpr (edgeObj_t_ne_zero K _ _ 2 (by omega))
      have h1 : (1 : ℝ) ≤ H.point (MME.TensorQ.toQ (edgeObj K 6 (ePerm e).1 (ePerm e).2 2)) := by
        cases (MME.TensorQ.tensorStrassen K 6 (by decide)).lower_archimedean _ with
        | inl h0 => exact absurd h0 hne
        | inr hle =>
          have hm := H.point.monotone' hle
          rwa [map_one] at hm
      exact pow_ne_zero _ (by linarith)
    rw [Real.log_prod hpos, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_pow, Real.log_pow]
    field_simp [hlog2]

private lemma scale_le_five_mul_maxPermDist {K : Type} [Field K] (P : Price K 6 (by decide)) :
    P.scale ≤ 5 * maxPermDist P := by
  have hpb := SimpleOmega94.price_basics.1 K (by decide : 1 < 6) P
  have hdiag_ne : (MME.TensorObj.diagObj K 6 2).t ≠ 0 := by
    intro h0
    have hres : MME.TensorObj.Restrict (MME.TensorObj.oneObj : MME.TensorObj K 6)
        (MME.TensorObj.diagObj K 6 2) := by
      have h12 := ((MME.TensorQ.tensorStrassen K 6 (by decide)).nat_order_embedding 1 2).mpr (by omega)
      have h1 : ((1 : ℕ) : MME.TensorQ K 6) = MME.TensorQ.toQ MME.TensorObj.oneObj := Nat.cast_one
      rw [h1] at h12
      exact h12
    obtain ⟨f, hf⟩ := hres
    rw [h0, map_zero] at hf
    exact oneObj_t_ne_zero K hf.symm
  have hmono : P.eval (MME.TensorObj.diagObj K 6 2) ≤ P.eval (edgeMonomial K wTree) :=
    hpb.2.2.1 _ _ (diagObj_two_restrict_tree K) hdiag_ne
  have hdiag : P.eval (MME.TensorObj.diagObj K 6 2) = P.scale * Real.log 2 := by
    simpa using hpb.2.2.2.2.2.1 2 (by omega)
  rw [hdiag, eval_edgeMonomial] at hmono
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : P.scale ≤ ∑ e : Fin 8, (wTree e : ℝ) * P.dist (ePerm e).1 (ePerm e).2 :=
    le_of_mul_le_mul_right hmono hlog2
  have hsum : (∑ e : Fin 8, (wTree e : ℝ) * P.dist (ePerm e).1 (ePerm e).2) ≤ 5 * maxPermDist P := by
    have h1 : (∑ e : Fin 8, (wTree e : ℝ) * P.dist (ePerm e).1 (ePerm e).2) ≤
        ∑ e : Fin 8, (wTree e : ℝ) * maxPermDist P := by
      refine Finset.sum_le_sum fun e _ => ?_
      exact mul_le_mul_of_nonneg_left (dist_le_maxPermDist P e) (Nat.cast_nonneg _)
    have hwt : (∑ e : Fin 8, (wTree e : ℝ)) = 5 := by
      rw [Fin.sum_univ_eight]
      simp [wTree]
      norm_num
    rw [← Finset.sum_mul, hwt] at h1
    exact h1
  exact hle.trans hsum

/-- Pointwise strict inequality for every scale-1 price on `Fin 6` assuming unique midpoints. -/
private lemma dist_pair_lt_four_maxPermDist (K : Type) [Field K]
    (hUniqueMid : ∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
      (a b z z' : Fin d),
      0 < P.dist a b →
      P.dist a z = (1 / 2) * P.dist a b →
      P.dist z b = (1 / 2) * P.dist a b →
      P.dist a z' = (1 / 2) * P.dist a b →
      P.dist z' b = (1 / 2) * P.dist a b →
      P.dist z z' = 0)
    (P : Price K 6 (by decide)) (hscale : P.scale = 1) :
    P.dist 0 1 + P.dist 2 3 < 4 * maxPermDist P := by
  have hdist := SimpleOmega94.price_basics.2.2.1 K (by decide : 1 < 6) P
  have hsym := hdist.2.2.1
  have htri := hdist.2.2.2.1
  set m := maxPermDist P
  have hm_pos : 0 < m := by
    have := scale_le_five_mul_maxPermDist P
    linarith
  have hND : P.dist 5 3 ≤ m := dist_le_maxPermDist P 0
  have hCM : P.dist 2 4 ≤ m := dist_le_maxPermDist P 1
  have hCB : P.dist 2 1 ≤ m := dist_le_maxPermDist P 2
  have hMB : P.dist 4 1 ≤ m := dist_le_maxPermDist P 3
  have hAN : P.dist 0 5 ≤ m := dist_le_maxPermDist P 4
  have hAC : P.dist 0 2 ≤ m := dist_le_maxPermDist P 5
  have hNC : P.dist 5 2 ≤ m := dist_le_maxPermDist P 6
  have hDM : P.dist 3 4 ≤ m := dist_le_maxPermDist P 7
  have hMD : P.dist 4 3 ≤ m := by rw [hsym 4 3]; exact hDM
  have hCN : P.dist 2 5 ≤ m := by rw [hsym 2 5]; exact hNC
  have hAB_le : P.dist 0 1 ≤ 2 * m := by linarith [htri 0 2 1]
  have hCD_le : P.dist 2 3 ≤ 2 * m := by linarith [htri 2 4 3]
  by_contra hnot
  push Not at hnot
  have hAB_eq : P.dist 0 1 = 2 * m := by linarith
  have hCD_eq : P.dist 2 3 = 2 * m := by linarith
  have hCM_eq : P.dist 2 4 = m := by linarith [htri 2 4 3]
  have hMD_eq : P.dist 4 3 = m := by linarith [htri 2 4 3]
  have hCN_eq : P.dist 2 5 = m := by linarith [htri 2 5 3]
  have hND_eq : P.dist 5 3 = m := by linarith [htri 2 5 3]
  have hMN : P.dist 4 5 = 0 :=
    hUniqueMid K (by decide : 1 < 6) P 2 3 4 5 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hNM : P.dist 5 4 = 0 := by rw [hsym 5 4]; exact hMN
  have hNB_le : P.dist 5 1 ≤ m := by linarith [htri 5 4 1]
  have hAC_eq : P.dist 0 2 = m := by linarith [htri 0 2 1]
  have hCB_eq : P.dist 2 1 = m := by linarith [htri 0 2 1]
  have hAN_eq : P.dist 0 5 = m := by linarith [htri 0 5 1]
  have hNB_eq : P.dist 5 1 = m := by linarith [htri 0 5 1]
  have hCN0 : P.dist 2 5 = 0 :=
    hUniqueMid K (by decide : 1 < 6) P 0 1 2 5 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- Ultrafilter compactness upgrades the pointwise strict inequality to a uniform `λ₀ < 2`. -/
private lemma exists_lam0_lt_two (K : Type) [Field K]
    (hUniqueMid : ∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
      (a b z z' : Fin d),
      0 < P.dist a b →
      P.dist a z = (1 / 2) * P.dist a b →
      P.dist z b = (1 / 2) * P.dist a b →
      P.dist a z' = (1 / 2) * P.dist a b →
      P.dist z' b = (1 / 2) * P.dist a b →
      P.dist z z' = 0) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ lam0 < 2 ∧
      ∀ P : Price K 6 (by decide), P.scale = 1 →
        P.dist 0 1 + P.dist 2 3 ≤ 2 * lam0 * maxPermDist P := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ P : Price K 6 (by decide),
      P.scale = 1 ∧
      (4 - 1 / ((n : ℝ) + 1)) * maxPermDist P < P.dist 0 1 + P.dist 2 3 := by
    intro n
    set lam : ℝ := 2 - 1 / (2 * ((n : ℝ) + 1))
    have hlam_pos : 0 < lam := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hlam_lt : lam < 2 := by
      have : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      linarith
    obtain ⟨P, hPs, hPlt⟩ := hno lam hlam_pos hlam_lt
    refine ⟨P, hPs, ?_⟩
    have h2lam : 2 * lam = 4 - 1 / ((n : ℝ) + 1) := by
      dsimp [lam]; field_simp; ring
    rwa [h2lam] at hPlt
  choose P hPscale hPlt using hseq
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hcomp := SimpleOmega94.price_basics.2.2.2.2.2.2.2.2 K (by decide : 1 < 6) u P 1 zero_le_one
    (fun n => le_of_eq (hPscale n))
  obtain ⟨Plim, _, hscale_lim, heval_lim⟩ := hcomp
  have hPlim_scale : Plim.scale = 1 := by
    have hconst : Tendsto (fun n => (P n).scale) u (𝓝 (1 : ℝ)) := by
      simp_rw [hPscale]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hscale_lim hconst
  have hdist_lim : ∀ i j : Fin 6, Tendsto (fun n => (P n).dist i j) u (𝓝 (Plim.dist i j)) := by
    intro i j
    have he := heval_lim (edgeObj K 6 i j 2) (edgeObj_t_ne_zero K i j 2 (by omega))
    exact he.div_const (Real.log 2)
  have hmax_lim : Tendsto (fun n => maxPermDist (P n)) u (𝓝 (maxPermDist Plim)) := by
    have hmax_eq : ∀ Q : Price K 6 (by decide),
        maxPermDist Q =
          max (Q.dist (ePerm 0).1 (ePerm 0).2)
            (max (Q.dist (ePerm 1).1 (ePerm 1).2)
              (max (Q.dist (ePerm 2).1 (ePerm 2).2)
                (max (Q.dist (ePerm 3).1 (ePerm 3).2)
                  (max (Q.dist (ePerm 4).1 (ePerm 4).2)
                    (max (Q.dist (ePerm 5).1 (ePerm 5).2)
                      (max (Q.dist (ePerm 6).1 (ePerm 6).2)
                        (Q.dist (ePerm 7).1 (ePerm 7).2))))))) := by
      intro Q
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun e _ => ?_
        fin_cases e <;> simp
      · simp [dist_le_maxPermDist]
    simp_rw [hmax_eq]
    exact (hdist_lim _ _).max ((hdist_lim _ _).max ((hdist_lim _ _).max ((hdist_lim _ _).max
      ((hdist_lim _ _).max ((hdist_lim _ _).max ((hdist_lim _ _).max (hdist_lim _ _)))))))
  have hcoeff_lim : Tendsto (fun n : ℕ => (4 : ℝ) - 1 / ((n : ℝ) + 1)) u (𝓝 (4 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h4 : Tendsto (fun n : ℕ => (4 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (4 - 0 : ℝ)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h4
    exact h4.mono_left (Ultrafilter.of_le atTop)
  have hlhs_lim : Tendsto (fun n : ℕ => ((4 : ℝ) - 1 / ((n : ℝ) + 1)) * maxPermDist (P n)) u
      (𝓝 (4 * maxPermDist Plim)) := hcoeff_lim.mul hmax_lim
  have hrhs_lim : Tendsto (fun n : ℕ => (P n).dist 0 1 + (P n).dist 2 3) u
      (𝓝 (Plim.dist 0 1 + Plim.dist 2 3)) := (hdist_lim 0 1).add (hdist_lim 2 3)
  have hge : 4 * maxPermDist Plim ≤ Plim.dist 0 1 + Plim.dist 2 3 :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun n : ℕ => le_of_lt (hPlt n))
  have hlt := dist_pair_lt_four_maxPermDist K hUniqueMid Plim hPlim_scale
  linarith

/-! ## Section 2: Concrete target tensor, direct sum, and single-copy `b_*`-bit decomposition -/

/-- External dimension at site `s : Fin 6` for `b` bits per active pair `(A,B)` and `(C,D)`. -/
private def extDim (b : ℕ) (s : Fin 6) : ℕ :=
  if s.1 < 4 then 2 ^ b else 1

/-- Concrete 6-site target tensor `E_{AB}(2^b) ⊗ E_{CD}(2^b)`. -/
@[reducible]
private def targetTensor (K : Type) [Field K] (b : ℕ) : MME.TensorObj K 6 :=
  mkFinObj K (extDim b) <|
    ∑ idx : ∀ s : Fin 6, Fin (extDim b s),
      (if (idx 0).1 = (idx 1).1 ∧ (idx 2).1 = (idx 3).1 then (1 : K) else 0) •
        tprod K (s := finSpace K (extDim b)) (fun s => Pi.single (idx s) (1 : K))

/-- Helper index bijection `Fin (2^b) × Fin 2 ≃ Fin (2^(b+1))`. -/
private def powTwoSuccEquiv (b : ℕ) : Fin (2 ^ b) × Fin 2 ≃ Fin (2 ^ (b + 1)) where
  toFun := fun ⟨x, a⟩ => ⟨x.1 + 2 ^ b * a.1, by rw [pow_succ]; have := x.2; have := a.2; nlinarith⟩
  invFun := fun z =>
    (⟨z.1 % 2 ^ b, Nat.mod_lt _ (by positivity)⟩,
     ⟨z.1 / 2 ^ b, Nat.div_lt_of_lt_mul (by
       have hz : z.1 < 2 ^ b * 2 := by simpa [pow_succ] using z.2
       linarith)⟩)
  left_inv := fun ⟨x, a⟩ => by
    apply Prod.ext <;> apply Fin.ext
    · dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2]
    · dsimp; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt x.2, zero_add]
  right_inv := fun z => by
    apply Fin.ext; dsimp; have := Nat.mod_add_div z.1 (2 ^ b); omega

/-- Site-wise index combination for `targetTensor (b + 1)` from `targetTensor b ⊗ E_{01}(2) ⊗ E_{23}(2)`. -/
private def targetCombineEquiv (b : ℕ) (s : Fin 6) :
    Fin (extDim b s) × (Fin (if s = 0 ∨ s = 1 then 2 else 1) × Fin (if s = 2 ∨ s = 3 then 2 else 1)) ≃
      Fin (extDim (b + 1) s) :=
  if h01 : s = 0 ∨ s = 1 then
    have hlt4 : s.1 < 4 := by rcases h01 with rfl | rfl <;> decide
    have hn23 : ¬ (s = 2 ∨ s = 3) := by rcases h01 with rfl | rfl <;> decide
    have e1 : Fin (extDim b s) ≃ Fin (2 ^ b) := finCongr (by simp [extDim, hlt4])
    have e2 : Fin (if s = 0 ∨ s = 1 then 2 else 1) ≃ Fin 2 := finCongr (if_pos h01)
    have e3 : Fin (if s = 2 ∨ s = 3 then 2 else 1) ≃ Fin 1 := finCongr (if_neg hn23)
    have eOut : Fin (2 ^ (b + 1)) ≃ Fin (extDim (b + 1) s) := finCongr (by simp [extDim, hlt4])
    (Equiv.prodCongr e1 ((Equiv.prodCongr e2 e3).trans (Equiv.prodUnique _ _))).trans
      ((powTwoSuccEquiv b).trans eOut)
  else if h23 : s = 2 ∨ s = 3 then
    have hlt4 : s.1 < 4 := by rcases h23 with rfl | rfl <;> decide
    have e1 : Fin (extDim b s) ≃ Fin (2 ^ b) := finCongr (by simp [extDim, hlt4])
    have e2 : Fin (if s = 0 ∨ s = 1 then 2 else 1) ≃ Fin 1 := finCongr (if_neg h01)
    have e3 : Fin (if s = 2 ∨ s = 3 then 2 else 1) ≃ Fin 2 := finCongr (if_pos h23)
    have eOut : Fin (2 ^ (b + 1)) ≃ Fin (extDim (b + 1) s) := finCongr (by simp [extDim, hlt4])
    (Equiv.prodCongr e1 ((Equiv.prodCongr e2 e3).trans (Equiv.uniqueProd _ _))).trans
      ((powTwoSuccEquiv b).trans eOut)
  else
    have hn4 : ¬ (s.1 < 4) := by fin_cases s <;> simp_all
    have e1 : Fin (extDim b s) ≃ Fin 1 := finCongr (by simp [extDim, hn4])
    have e2 : Fin (if s = 0 ∨ s = 1 then 2 else 1) ≃ Fin 1 := finCongr (if_neg h01)
    have e3 : Fin (if s = 2 ∨ s = 3 then 2 else 1) ≃ Fin 1 := finCongr (if_neg h23)
    have eOut : Fin 1 ≃ Fin (extDim (b + 1) s) := finCongr (by simp [extDim, hn4])
    (Equiv.prodCongr e1 ((Equiv.prodCongr e2 e3).trans (Equiv.prodUnique _ _))).trans
      ((Equiv.prodUnique _ _).trans eOut)

private lemma targetCombineEquiv_val (b : ℕ) (s : Fin 6)
    (i : Fin (extDim b s))
    (a : Fin (if s = 0 ∨ s = 1 then 2 else 1))
    (c : Fin (if s = 2 ∨ s = 3 then 2 else 1)) :
    (targetCombineEquiv b s (i, (a, c))).1 =
      if s = 0 ∨ s = 1 then i.1 + 2 ^ b * a.1
      else if s = 2 ∨ s = 3 then i.1 + 2 ^ b * c.1
      else 0 := by
  by_cases h01 : s = 0 ∨ s = 1
  · simp [targetCombineEquiv, h01, powTwoSuccEquiv]
  · by_cases h23 : s = 2 ∨ s = 3
    · simp [targetCombineEquiv, h01, h23, powTwoSuccEquiv]
    · simp [targetCombineEquiv, h01, h23]
      have hn4 : ¬ (s.1 < 4) := by fin_cases s <;> simp_all
      have hi := i.2; simp [extDim, hn4] at hi; omega

/-- Helper indexing a valid `(x, y)` pair in `targetTensor b`. -/
private def mkTargetIdx (b : ℕ) (x y : Fin (2 ^ b)) (s : Fin 6) : Fin (extDim b s) :=
  if h01 : s = 0 ∨ s = 1 then ⟨x.1, by rcases h01 with rfl | rfl <;> simp [extDim]⟩
  else if h23 : s = 2 ∨ s = 3 then ⟨y.1, by rcases h23 with rfl | rfl <;> simp [extDim]⟩
  else ⟨0, by fin_cases s <;> simp_all [extDim]⟩

private lemma targetTensor_t_eq_sum (K : Type) [Field K] (b : ℕ) :
    (targetTensor K b).t =
      ∑ p : Fin (2 ^ b) × Fin (2 ^ b),
        tprod K (s := finSpace K (extDim b)) (fun s => Pi.single (mkTargetIdx b p.1 p.2 s) (1 : K)) := by
  dsimp only [targetTensor, mkFinObj]
  rw [← Finset.sum_filter_of_ne (p := fun idx : ∀ s : Fin 6, Fin (extDim b s) =>
      (idx 0).1 = (idx 1).1 ∧ (idx 2).1 = (idx 3).1)]
  · refine Finset.sum_bij
      (fun idx _ => (⟨(idx 0).1, by simpa [extDim] using (idx 0).2⟩,
        ⟨(idx 2).1, by simpa [extDim] using (idx 2).2⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 h1 i2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have he0 : (i1 0).1 = (i2 0).1 := congrArg (fun p => p.1.1) heq
      have he2 : (i1 2).1 = (i2 2).1 := congrArg (fun p => p.2.1) heq
      funext s; apply Fin.ext
      fin_cases s <;> dsimp only
      · exact he0
      · change (i1 1).1 = (i2 1).1; omega
      · exact he2
      · change (i1 3).1 = (i2 3).1; omega
      · change (i1 4).1 = (i2 4).1
        have h41 := (i1 4).2; have h42 := (i2 4).2; simp [extDim] at h41 h42; omega
      · change (i1 5).1 = (i2 5).1
        have h51 := (i1 5).2; have h52 := (i2 5).2; simp [extDim] at h51 h52; omega
    · intro ⟨x, y⟩ _
      refine ⟨mkTargetIdx b x y, ?_, ?_⟩
      · simp [mkTargetIdx]
      · ext <;> simp [mkTargetIdx]
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      rw [if_pos hidx, one_smul]
      congr 1; funext s; congr 1; apply Fin.ext
      fin_cases s
      · simp [mkTargetIdx]
      · simp [mkTargetIdx, hidx.1]
      · simp [mkTargetIdx]
      · simp [mkTargetIdx, hidx.2]
      · have := (idx 4).2; simp [mkTargetIdx, extDim] at this ⊢; omega
      · have := (idx 5).2; simp [mkTargetIdx, extDim] at this ⊢; omega
  · intro idx _ hne; by_contra h; rw [if_neg h, zero_smul] at hne; exact hne rfl

private lemma targetTensor_succ_restrict (K : Type) [Field K] (b : ℕ) :
    MME.TensorObj.Restrict (targetTensor K (b + 1))
      (MME.TensorObj.kron (targetTensor K b)
        (MME.TensorObj.kron (edgeObj K 6 0 1 2) (edgeObj K 6 2 3 2))) := by
  let d1 : Fin 6 → ℕ := fun s => if s = 0 ∨ s = 1 then 2 else 1
  let d2 : Fin 6 → ℕ := fun s => if s = 2 ∨ s = 3 then 2 else 1
  have hE1 : edgeObj K 6 0 1 2 = mkFinObj K d1 (∑ a : Fin 2, tprod K (s := finSpace K d1) fun s =>
      if hs : s = 0 ∨ s = 1 then
        Pi.single (⟨a.1, by simp only [d1, if_pos hs]; exact a.2⟩ : Fin (d1 s)) (1 : K)
      else Pi.single (⟨0, by simp only [d1, if_neg hs]; omega⟩ : Fin (d1 s)) (1 : K)) := by
    unfold edgeObj; rw [dif_neg (by decide : (0 : Fin 6) ≠ 1)]
  have hE2 : edgeObj K 6 2 3 2 = mkFinObj K d2 (∑ c : Fin 2, tprod K (s := finSpace K d2) fun s =>
      if hs : s = 2 ∨ s = 3 then
        Pi.single (⟨c.1, by simp only [d2, if_pos hs]; exact c.2⟩ : Fin (d2 s)) (1 : K)
      else Pi.single (⟨0, by simp only [d2, if_neg hs]; omega⟩ : Fin (d2 s)) (1 : K)) := by
    unfold edgeObj; rw [dif_neg (by decide : (2 : Fin 6) ≠ 3)]
  have hgen : ∀ (E1 E2 : MME.TensorObj K 6)
      (he1 : E1 = mkFinObj K d1 (∑ a : Fin 2, tprod K (s := finSpace K d1) fun s =>
        if hs : s = 0 ∨ s = 1 then
          Pi.single (⟨a.1, by simp only [d1, if_pos hs]; exact a.2⟩ : Fin (d1 s)) (1 : K)
        else Pi.single (⟨0, by simp only [d1, if_neg hs]; omega⟩ : Fin (d1 s)) (1 : K)))
      (he2 : E2 = mkFinObj K d2 (∑ c : Fin 2, tprod K (s := finSpace K d2) fun s =>
        if hs : s = 2 ∨ s = 3 then
          Pi.single (⟨c.1, by simp only [d2, if_pos hs]; exact c.2⟩ : Fin (d2 s)) (1 : K)
        else Pi.single (⟨0, by simp only [d2, if_neg hs]; omega⟩ : Fin (d2 s)) (1 : K))),
      MME.TensorObj.Restrict (targetTensor K (b + 1))
        (MME.TensorObj.kron (targetTensor K b) (MME.TensorObj.kron E1 E2)) := by
    rintro _ _ rfl rfl
    let f (s : Fin 6) :
        ((Fin (extDim b s) → K) ⊗[K] ((Fin (d1 s) → K) ⊗[K] (Fin (d2 s) → K))) →ₗ[K]
        (Fin (extDim (b + 1) s) → K) :=
      (funTensorEquiv K (targetCombineEquiv b s)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (funTensorEquiv K (Equiv.refl (Fin (d1 s) × Fin (d2 s)))).toLinearMap
    refine ⟨f, ?_⟩
    change PiTensorProduct.map f
        (MME.interchange (targetTensor K b).t (MME.interchange (mkFinObj K d1 _).t (mkFinObj K d2 _).t)) =
      (targetTensor K (b + 1)).t
    rw [targetTensor_t_eq_sum K b, targetTensor_t_eq_sum K (b + 1)]
    dsimp only [mkFinObj]
    simp only [map_sum, LinearMap.sum_apply]
    have hterm : ∀ (p : Fin (2 ^ b) × Fin (2 ^ b)) (a c : Fin 2),
        PiTensorProduct.map f
          ((MME.interchange (tprod K (s := finSpace K (extDim b))
              (fun s => Pi.single (mkTargetIdx b p.1 p.2 s) (1 : K))))
            ((MME.interchange
              (tprod K (s := finSpace K d1) fun s =>
                if hs : s = 0 ∨ s = 1 then
                  Pi.single (⟨a.1, by simp only [d1, if_pos hs]; exact a.2⟩ : Fin (d1 s)) (1 : K)
                else Pi.single (⟨0, by simp only [d1, if_neg hs]; omega⟩ : Fin (d1 s)) (1 : K)))
              (tprod K (s := finSpace K d2) fun s =>
                if hs : s = 2 ∨ s = 3 then
                  Pi.single (⟨c.1, by simp only [d2, if_pos hs]; exact c.2⟩ : Fin (d2 s)) (1 : K)
                else Pi.single (⟨0, by simp only [d2, if_neg hs]; omega⟩ : Fin (d2 s)) (1 : K)))) =
        tprod K (s := finSpace K (extDim (b + 1)))
          (fun s => Pi.single (mkTargetIdx (b + 1) (powTwoSuccEquiv b (p.1, a))
            (powTwoSuccEquiv b (p.2, c)) s) (1 : K)) := by
      intro p a c
      rw [interchange_tprod, interchange_tprod, PiTensorProduct.map_tprod]
      congr 1; funext s
      simp only [f, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe]
      by_cases h01 : s = 0 ∨ s = 1 <;> by_cases h23 : s = 2 ∨ s = 3 <;>
        (simp only [h01, h23, ↓reduceDIte]
         rw [funTensorEquiv_single K (Equiv.refl (Fin (d1 s) × Fin (d2 s))), Equiv.refl_apply,
           funTensorEquiv_single K (targetCombineEquiv b s)]
         congr 1; apply Fin.ext; rw [targetCombineEquiv_val]
         simp only [h01, h23, ↓reduceIte, mkTargetIdx, ↓reduceDIte, powTwoSuccEquiv, Equiv.coe_fn_mk])
    simp_rw [hterm]
    let eAll : Fin 2 × Fin 2 × (Fin (2 ^ b) × Fin (2 ^ b)) ≃
        Fin (2 ^ (b + 1)) × Fin (2 ^ (b + 1)) :=
      { toFun := fun ⟨c, a, x, y⟩ => (powTwoSuccEquiv b (x, a), powTwoSuccEquiv b (y, c))
        invFun := fun ⟨X, Y⟩ =>
          (((powTwoSuccEquiv b).symm Y).2, ((powTwoSuccEquiv b).symm X).2,
           (((powTwoSuccEquiv b).symm X).1, ((powTwoSuccEquiv b).symm Y).1))
        left_inv := fun ⟨c, a, x, y⟩ => by simp
        right_inv := fun ⟨X, Y⟩ => by simp }
    have hsum : (∑ c : Fin 2, ∑ a : Fin 2, ∑ p : Fin (2 ^ b) × Fin (2 ^ b),
        tprod K (s := finSpace K (extDim (b + 1)))
          (fun s => Pi.single (mkTargetIdx (b + 1) (powTwoSuccEquiv b (p.1, a))
            (powTwoSuccEquiv b (p.2, c)) s) (1 : K))) =
        ∑ q : Fin 2 × Fin 2 × (Fin (2 ^ b) × Fin (2 ^ b)),
          tprod K (s := finSpace K (extDim (b + 1)))
            (fun s => Pi.single (mkTargetIdx (b + 1) (eAll q).1 (eAll q).2 s) (1 : K)) := by
      simp only [Fintype.sum_prod_type, eAll]; rfl
    rw [hsum]
    exact Fintype.sum_equiv eAll _ _ (fun _ => rfl)
  exact hgen (edgeObj K 6 0 1 2) (edgeObj K 6 2 3 2) hE1 hE2

private lemma restrict_targetTensor_kronPow (K : Type) [Field K] (b : ℕ) :
    MME.TensorObj.Restrict (targetTensor K b)
      (kronPow (MME.TensorObj.kron (edgeObj K 6 0 1 2) (edgeObj K 6 2 3 2)) b) := by
  let X := MME.TensorObj.kron (edgeObj K 6 0 1 2) (edgeObj K 6 2 3 2)
  induction b with
  | zero =>
    change MME.TensorObj.Restrict (targetTensor K 0) MME.TensorObj.oneObj
    refine ⟨fun s => LinearMap.smulRight (LinearMap.id : K →ₗ[K] K)
        (Pi.single (⟨0, by simp [extDim]⟩ : Fin (extDim 0 s)) (1 : K)), ?_⟩
    change PiTensorProduct.map (fun s : Fin 6 =>
        LinearMap.smulRight (LinearMap.id : K →ₗ[K] K)
          (Pi.single (⟨0, by simp [extDim]⟩ : Fin (extDim 0 s)) (1 : K)))
        (tprod K (fun _ : Fin 6 => (1 : K))) = (targetTensor K 0).t
    dsimp only [targetTensor, mkFinObj]
    rw [PiTensorProduct.map_tprod]
    let idx0 : ∀ s : Fin 6, Fin (extDim 0 s) := fun s => ⟨0, by simp [extDim]⟩
    rw [Finset.sum_eq_single idx0]
    · simp only [idx0, true_and, ↓reduceIte, one_smul]
      congr 1; funext s; simp
    · intro idx _ hne
      exfalso; apply hne; funext s; apply Fin.ext
      have := (idx s).2
      dsimp only [idx0, extDim] at this ⊢
      split_ifs at this <;> simp at this <;> omega
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ b ih =>
    have hstep := targetTensor_succ_restrict K b
    have hkron : MME.TensorObj.Restrict (MME.TensorObj.kron (targetTensor K b) X)
        (MME.TensorObj.kron (kronPow X b) X) := by
      have h := (MME.TensorQ.tensorStrassen K 6 (by decide)).mul_right
        (MME.TensorQ.toQ (targetTensor K b)) (MME.TensorQ.toQ (kronPow X b)) ih (MME.TensorQ.toQ X)
      exact h
    exact MME.TensorObj.Restrict.trans hstep hkron

/-- Finite direct sum of `m` 6-site tensor objects. -/
@[reducible]
private def bigDirectSum (K : Type) [Field K] {m : ℕ}
    (T : Fin m → MME.TensorObj K 6) : MME.TensorObj K 6 where
  V s := ∀ i : Fin m, (T i).V s
  acg _ := inferInstance
  mod _ := inferInstance
  fin _ := inferInstance
  t := ∑ i : Fin m,
    PiTensorProduct.map (fun s => LinearMap.single K (fun j : Fin m => (T j).V s) i) (T i).t

private lemma toQ_bigDirectSum (K : Type) [Field K] {m : ℕ}
    (T : Fin m → MME.TensorObj K 6) :
    MME.TensorQ.toQ (bigDirectSum K T) = ∑ i : Fin m, MME.TensorQ.toQ (T i) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_zero]
    apply Quotient.sound
    refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
    · change PiTensorProduct.map _ (0 : PiTensorProduct K (fun _ : Fin 6 => PUnit)) =
        (bigDirectSum K T).t
      rw [LinearMap.map_zero]
      simp only [bigDirectSum, Fin.sum_univ_zero]
    · change PiTensorProduct.map _ (bigDirectSum K T).t =
        (0 : PiTensorProduct K (fun _ : Fin 6 => PUnit))
      simp only [bigDirectSum, Fin.sum_univ_zero, LinearMap.map_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, ← ih (fun i => T i.castSucc)]
    apply Quotient.sound
    let snocLin (s : Fin 6) :
        (∀ i : Fin (m + 1), (T i).V s) ≃ₗ[K]
          ((∀ i : Fin m, (T i.castSucc).V s) × (T (Fin.last m)).V s) :=
      { toFun := fun f => (fun i => f i.castSucc, f (Fin.last m))
        invFun := fun p => Fin.lastCases p.2 p.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨g, v⟩ => by
          apply Prod.ext
          · funext i; simp
          · simp }
    refine isomorphic_of_linearEquiv snocLin ?_
    change PiTensorProduct.map (fun s => (snocLin s).toLinearMap) (bigDirectSum K T).t =
      (MME.TensorObj.add (bigDirectSum K (fun i => T i.castSucc)) (T (Fin.last m))).t
    dsimp only [bigDirectSum, MME.TensorObj.add]
    rw [Fin.sum_univ_castSucc, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
        ← PiTensorProduct.map_comp]
      congr 2; funext s; ext x j
      · change (LinearMap.single K (fun k => (T k).V s) i.castSucc x) j.castSucc =
          (LinearMap.single K (fun k => (T k.castSucc).V s) i x) j
        by_cases hji : j = i
        · subst hji; simp [LinearMap.single_apply]
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective m h)
          simp [LinearMap.single_apply, hji, hne]
      · change (LinearMap.single K (fun k => (T k).V s) i.castSucc x) (Fin.last m) = 0
        simp [LinearMap.single_apply, (Fin.castSucc_lt_last i).ne']
    · rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      congr 2; funext s; ext x j
      · change (LinearMap.single K (fun k => (T k).V s) (Fin.last m) x) j.castSucc = 0
        simp [LinearMap.single_apply, (Fin.castSucc_lt_last j).ne]
      · change (LinearMap.single K (fun k => (T k).V s) (Fin.last m) x) (Fin.last m) = x
        simp [LinearMap.single_apply]

/-- Convert a natural number to an `m`-bit little-endian Boolean vector. -/
private def natToBits (m x : ℕ) : Fin m → Bool :=
  fun i => x.testBit i.1

private lemma bitsToNat_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = (if b 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m => b i.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma bitsToNat_natToBits {m x : ℕ} (hx : x < 2 ^ m) :
    bitsToNat (natToBits m x) = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [bitsToNat]
  | succ m ih =>
    rw [bitsToNat_succ]
    have hdiv : x / 2 < 2 ^ m := by rw [pow_succ'] at hx; omega
    have hshift : (fun i : Fin m => natToBits (m + 1) x i.succ) = natToBits m (x / 2) := by
      funext i; simp [natToBits, Nat.testBit_succ]
    rw [hshift, ih hdiv]
    simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> (simp [h]; omega)

private lemma natToBits_bitsToNat {m : ℕ} (b : Fin m → Bool) :
    natToBits m (bitsToNat b) = b := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    rw [bitsToNat_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      cases b 0 <;> simp
    | succ j =>
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m => b k.succ)) / 2 =
          bitsToNat (fun k : Fin m => b k.succ) := by
        cases b 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun k : Fin m => b k.succ)) j

private def bitsToNatEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun n := natToBits m n.1
  left_inv b := natToBits_bitsToNat b
  right_inv n := Fin.ext (bitsToNat_natToBits n.2)

/-- Single-copy `b_*`-bit decomposition over `k` extracted from `strict_comparison`. -/
private lemma exists_single_copy_decomp (k : Type) [Field k]
    (hUniqueMid : ∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
      (a b z z' : Fin d),
      0 < P.dist a b →
      P.dist a z = (1 / 2) * P.dist a b →
      P.dist z b = (1 / 2) * P.dist a b →
      P.dist a z' = (1 / 2) * P.dist a b →
      P.dist z' b = (1 / 2) * P.dist a b →
      P.dist z z' = 0) :
    ∃ (b_star : ℕ) (lam : ℝ) (numSig : ℕ) (r_tree : ℕ) (W_max : ℕ)
      (w : Fin numSig → Fin 8 → ℕ)
      (singleA : Fin numSig → (v : Fin 6) →
        (Fin (if v.1 < 4 then b_star else 0) → Bool) →
        ((e : Fin 8) → Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then W_max else 0) → Bool) → k),
      0 < b_star ∧ 0 < lam ∧ lam < 2 ∧ 0 < numSig ∧ numSig ≤ 2 ^ r_tree ∧
      (∀ σ, ∑ e : Fin 8, w σ e = W_max) ∧
      ((W_max + 8 + 5 * r_tree : ℕ) : ℝ) ≤ 2 * lam * (b_star : ℝ) ∧
      (∀ σ v x w1 w2,
        (∀ e (h : (ePerm e).1 = v ∨ (ePerm e).2 = v) (j : Fin W_max),
          j.1 < w σ e →
          w1 e ⟨j.1, by simp only [if_pos h]; exact j.2⟩ =
          w2 e ⟨j.1, by simp only [if_pos h]; exact j.2⟩) →
        singleA σ v x w1 = singleA σ v x w2) ∧
      (∀ (xA xB xC xD : Fin b_star → Bool),
        let extVec (v : Fin 6) : Fin (if v.1 < 4 then b_star else 0) → Bool := fun j =>
          if h0 : v.1 = 0 then xA (j.cast (if_pos (by omega)))
          else if h1 : v.1 = 1 then xB (j.cast (if_pos (by omega)))
          else if h2 : v.1 = 2 then xC (j.cast (if_pos (by omega)))
          else if h3 : v.1 = 3 then xD (j.cast (if_pos (by omega)))
          else false
        (∑ σ : Fin numSig,
          ∑ wire : (e : Fin 8) → Fin (w σ e) → Bool,
            ∏ v : Fin 6,
              singleA σ v (extVec v) fun e j =>
                if h : j.1 < w σ e then wire e ⟨j.1, h⟩ else false) =
          if xA = xB ∧ xC = xD then (1 : k) else 0) := by
  obtain ⟨lam0, hlam0_pos, hlam0_lt, hlam0_bound⟩ := exists_lam0_lt_two k hUniqueMid
  set lam1 : ℝ := (lam0 + 2) / 2 with hlam1_def
  set lam : ℝ := (lam1 + 2) / 2 with hlam_def
  have hlam0_lt_1 : lam0 < lam1 := by rw [hlam1_def]; linarith
  have hlam1_lt : lam1 < lam := by rw [hlam_def, hlam1_def]; linarith
  have hlam_lt : lam < 2 := by rw [hlam_def, hlam1_def]; linarith
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨q, hq1⟩ := exists_nat_gt (max (15 / (lam - lam1)) (1 / (2 * (lam1 - lam0))))
  have hq_pos : 0 < q := by
    have : 0 < max (15 / (lam - lam1)) (1 / (2 * (lam1 - lam0))) :=
      lt_of_lt_of_le (div_pos (by norm_num) (by linarith)) (le_max_left _ _)
    exact Nat.cast_pos.mp (lt_trans this hq1)
  have hq_cast_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hq_gap1 : 15 < (lam - lam1) * (q : ℝ) := by
    have hlt : 15 / (lam - lam1) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
    rw [div_lt_iff₀ (by linarith)] at hlt; linarith
  have hq_gap2 : 1 < 2 * (lam1 - lam0) * (q : ℝ) := by
    have hlt : 1 / (2 * (lam1 - lam0)) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    rw [div_lt_iff₀ (by linarith)] at hlt; linarith
  set p : ℕ := ⌊2 * lam0 * (q : ℝ)⌋₊ + 1
  have hp_gt : 2 * lam0 * (q : ℝ) < (p : ℝ) := by
    dsimp [p]; push_cast; exact Nat.lt_floor_add_one _
  have hp_lt : (p : ℝ) < 2 * lam1 * (q : ℝ) := by
    have hfl : (⌊2 * lam0 * (q : ℝ)⌋₊ : ℝ) ≤ 2 * lam0 * (q : ℝ) :=
      Nat.floor_le (by positivity)
    dsimp [p]; push_cast; linarith
  let Pstr := MME.TensorQ.tensorStrassen k 6 (by decide)
  let X := MME.TensorObj.kron (edgeObj k 6 0 1 2) (edgeObj k 6 2 3 2)
  let a : MME.TensorQ k 6 := (MME.TensorQ.toQ X) ^ q
  let b : MME.TensorQ k 6 :=
    ∑ e : Fin 8, (MME.TensorQ.toQ (edgeObj k 6 (ePerm e).1 (ePerm e).2 2)) ^ p
  have hX_ne : MME.TensorQ.toQ X ≠ 0 := by
    have h01 : MME.TensorQ.toQ (edgeObj k 6 0 1 2) ≠ 0 :=
      (toQ_ne_zero_iff (by decide) _).mpr (edgeObj_t_ne_zero k 0 1 2 (by omega))
    have h23 : MME.TensorQ.toQ (edgeObj k 6 2 3 2) ≠ 0 :=
      (toQ_ne_zero_iff (by decide) _).mpr (edgeObj_t_ne_zero k 2 3 2 (by omega))
    have h1a : Pstr.le 1 (MME.TensorQ.toQ (edgeObj k 6 0 1 2)) :=
      (Pstr.lower_archimedean _).resolve_left h01
    have h1b : Pstr.le 1 (MME.TensorQ.toQ (edgeObj k 6 2 3 2)) :=
      (Pstr.lower_archimedean _).resolve_left h23
    have hm1 : Pstr.le 1 (MME.TensorQ.toQ (edgeObj k 6 0 1 2) * 1) := by
      rw [mul_one]; exact h1a
    have hm2 : Pstr.le (MME.TensorQ.toQ (edgeObj k 6 0 1 2) * 1)
        (MME.TensorQ.toQ (edgeObj k 6 0 1 2) * MME.TensorQ.toQ (edgeObj k 6 2 3 2)) := by
      rw [mul_comm _ (1 : MME.TensorQ k 6), mul_comm (MME.TensorQ.toQ (edgeObj k 6 0 1 2))]
      exact Pstr.mul_right _ _ h1b _
    have h1ab : Pstr.le 1 (MME.TensorQ.toQ X) := Pstr.le_trans _ _ _ hm1 hm2
    intro h0
    rw [h0] at h1ab
    have hle := (Pstr.nat_order_embedding 1 0).mp (by rwa [Nat.cast_one, Nat.cast_zero])
    omega
  have ha_ne : a ≠ 0 := Pstr.pow_ne_zero q hX_ne
  have hb_ne : b ≠ 0 := by
    have h0 : MME.TensorQ.toQ (edgeObj k 6 (ePerm 0).1 (ePerm 0).2 2) ≠ 0 :=
      (toQ_ne_zero_iff (by decide) _).mpr (edgeObj_t_ne_zero k _ _ 2 (by omega))
    have hpow : (MME.TensorQ.toQ (edgeObj k 6 (ePerm 0).1 (ePerm 0).2 2)) ^ p ≠ 0 :=
      Pstr.pow_ne_zero p h0
    have h1p : Pstr.le 1 ((MME.TensorQ.toQ (edgeObj k 6 (ePerm 0).1 (ePerm 0).2 2)) ^ p) :=
      (Pstr.lower_archimedean _).resolve_left hpow
    have hle_b : Pstr.le ((MME.TensorQ.toQ (edgeObj k 6 (ePerm 0).1 (ePerm 0).2 2)) ^ p) b := by
      dsimp [b]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 8))]
      have h0le : Pstr.le 0 (∑ e ∈ Finset.univ.erase (0 : Fin 8),
          (MME.TensorQ.toQ (edgeObj k 6 (ePerm e).1 (ePerm e).2 2)) ^ p) := Pstr.zero_le _
      have had := Pstr.add_right _ _ h0le ((MME.TensorQ.toQ (edgeObj k 6 (ePerm 0).1 (ePerm 0).2 2)) ^ p)
      rwa [zero_add, add_comm] at had
    have h1b : Pstr.le 1 b := Pstr.le_trans _ _ _ h1p hle_b
    intro h0; rw [h0] at h1b
    have := (Pstr.nat_order_embedding 1 0).mp (by rwa [Nat.cast_one, Nat.cast_zero])
    omega
  have hlt_phi : ∀ φ : MME.AsymptoticSpectrumPoint (MME.TensorQ k 6) Pstr, φ a < φ b := by
    intro φ
    let P : Price k 6 (by decide) := some ⟨1, zero_lt_one, φ⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hphi_edge : ∀ i j : Fin 6, φ (MME.TensorQ.toQ (edgeObj k 6 i j 2)) =
        Real.exp (P.dist i j * Real.log 2) := by
      intro i j
      have hne : MME.TensorQ.toQ (edgeObj k 6 i j 2) ≠ 0 :=
        (toQ_ne_zero_iff (by decide) _).mpr (edgeObj_t_ne_zero k i j 2 (by omega))
      have h1 : (1 : ℝ) ≤ φ (MME.TensorQ.toQ (edgeObj k 6 i j 2)) := by
        have hm := φ.monotone' ((Pstr.lower_archimedean _).resolve_left hne)
        rwa [map_one] at hm
      have hpos : 0 < φ (MME.TensorQ.toQ (edgeObj k 6 i j 2)) := by linarith
      have hd : P.dist i j * Real.log 2 = Real.log (φ (MME.TensorQ.toQ (edgeObj k 6 i j 2))) := by
        simp [P, Price.dist, Price.eval, div_mul_cancel₀ _ (ne_of_gt hlog2)]
      rw [hd, Real.exp_log hpos]
    have hphi_a : φ a = Real.exp ((q : ℝ) * (P.dist 0 1 + P.dist 2 3) * Real.log 2) := by
      dsimp [a, X]
      rw [map_pow, ← MME.TensorQ.toQ_mul, map_mul, hphi_edge 0 1, hphi_edge 2 3,
        ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; ring
    obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun e : Fin 8 => P.dist (ePerm e).1 (ePerm e).2)
    have hm_eq : maxPermDist P = P.dist (ePerm e₀).1 (ePerm e₀).2 := he₀
    have hphi_b_ge : Real.exp ((p : ℝ) * maxPermDist P * Real.log 2) ≤ φ b := by
      dsimp [b]
      rw [map_sum]
      have hterm : Real.exp ((p : ℝ) * maxPermDist P * Real.log 2) =
          φ ((MME.TensorQ.toQ (edgeObj k 6 (ePerm e₀).1 (ePerm e₀).2 2)) ^ p) := by
        rw [map_pow, hphi_edge, ← Real.exp_nat_mul, hm_eq]
        congr 1; ring
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun e : Fin 8 => φ ((MME.TensorQ.toQ (edgeObj k 6 (ePerm e).1 (ePerm e).2 2)) ^ p))
        (fun e _ => φ.nonneg _) (Finset.mem_univ e₀)
    have hm_pos : 0 < maxPermDist P := by
      have := scale_le_five_mul_maxPermDist P
      have hs : P.scale = 1 := rfl
      linarith
    have hbound : P.dist 0 1 + P.dist 2 3 ≤ 2 * lam0 * maxPermDist P :=
      hlam0_bound P rfl
    have hexp_lt : (q : ℝ) * (P.dist 0 1 + P.dist 2 3) * Real.log 2 <
        (p : ℝ) * maxPermDist P * Real.log 2 := by
      have h1 : (q : ℝ) * (P.dist 0 1 + P.dist 2 3) ≤ 2 * lam0 * (q : ℝ) * maxPermDist P := by
        have := mul_le_mul_of_nonneg_left hbound (le_of_lt hq_cast_pos)
        linarith
      have h2 : 2 * lam0 * (q : ℝ) * maxPermDist P < (p : ℝ) * maxPermDist P :=
        mul_lt_mul_of_pos_right hp_gt hm_pos
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hlog2
    rw [hphi_a]
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hexp_lt) hphi_b_ge
  obtain ⟨C, hC_pos, hC_le⟩ := SimpleOmega94.strict_comparison Pstr a b ha_ne hb_ne hlt_phi
  have hmargin : 0 < (2 * lam - 2 * lam1) * (q : ℝ) - 15 := by linarith
  obtain ⟨j0, hj0⟩ := exists_nat_gt ((8 + 5 * (Nat.clog 2 C : ℝ)) / ((2 * lam - 2 * lam1) * (q : ℝ) - 15))
  set j : ℕ := max j0 1
  have hj_pos : 1 ≤ j := le_max_right _ _
  have hj_gt : (8 + 5 * (Nat.clog 2 C : ℝ)) / ((2 * lam - 2 * lam1) * (q : ℝ) - 15) < (j : ℝ) :=
    lt_of_lt_of_le hj0 (by exact_mod_cast le_max_left j0 1)
  set b_star : ℕ := q * j
  set numSig : ℕ := C * 8 ^ j
  set r_tree : ℕ := Nat.clog 2 numSig
  set W_max : ℕ := p * j
  have hb_star_pos : 0 < b_star := Nat.mul_pos hq_pos (by omega)
  have hnumSig_pos : 0 < numSig := Nat.mul_pos hC_pos (by positivity)
  have hnumSig_le : numSig ≤ 2 ^ r_tree := Nat.le_pow_clog (by norm_num) numSig
  have hr_tree_le : r_tree ≤ Nat.clog 2 C + 3 * j := by
    rw [show r_tree = Nat.clog 2 (C * 8 ^ j) from rfl]
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc C * 8 ^ j ≤ 2 ^ Nat.clog 2 C * 8 ^ j :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) C)
      _ = 2 ^ Nat.clog 2 C * 2 ^ (3 * j) := by
          congr 1; rw [pow_mul]; norm_num
      _ = 2 ^ (Nat.clog 2 C + 3 * j) := (pow_add 2 _ _).symm
  have hwidth_bound : ((W_max + 8 + 5 * r_tree : ℕ) : ℝ) ≤ 2 * lam * (b_star : ℝ) := by
    have h1 : (r_tree : ℝ) ≤ (Nat.clog 2 C : ℝ) + 3 * (j : ℝ) := by exact_mod_cast hr_tree_le
    have h2 : (8 + 5 * (Nat.clog 2 C : ℝ)) < ((2 * lam - 2 * lam1) * (q : ℝ) - 15) * (j : ℝ) := by
      rw [div_lt_iff₀ hmargin] at hj_gt; linarith
    have h3 : (p : ℝ) * (j : ℝ) ≤ 2 * lam1 * (q : ℝ) * (j : ℝ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hp_lt) (Nat.cast_nonneg _)
    dsimp [W_max, b_star]; push_cast
    linarith
  let eSig : Fin numSig ≃ Fin C × (Fin j → Fin 8) :=
    (Fintype.equivFinOfCardEq (by simp [numSig])).symm
  let w : Fin numSig → Fin 8 → ℕ := fun σ e =>
    p * (Finset.univ.filter fun r : Fin j => (eSig σ).2 r = e).card
  have hw_sum : ∀ σ : Fin numSig, ∑ e : Fin 8, w σ e = W_max := by
    intro σ
    dsimp [w, W_max]
    rw [← Finset.mul_sum]
    congr 1
    have := Finset.card_eq_sum_card_fiberwise (f := (eSig σ).2) (s := Finset.univ) (t := Finset.univ)
      (fun r _ => Finset.mem_univ _)
    simpa using this.symm
  have hRHS_eq : ((C : MME.TensorQ k 6) * b ^ j) =
      MME.TensorQ.toQ (bigDirectSum k (fun σ : Fin numSig => edgeMonomial k (w σ))) := by
    rw [toQ_bigDirectSum]
    simp_rw [toQ_edgeMonomial]
    have hb_pow : b ^ j = ∑ f : Fin j → Fin 8,
        ∏ e : Fin 8, (MME.TensorQ.toQ (edgeObj k 6 (ePerm e).1 (ePerm e).2 2)) ^
          (p * (Finset.univ.filter fun r : Fin j => f r = e).card) := by
      dsimp [b]
      rw [Fintype.sum_pow]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin j => f r = e),
          (MME.TensorQ.toQ (edgeObj k 6 (ePerm (f r)).1 (ePerm (f r)).2 2)) ^ p =
          (MME.TensorQ.toQ (edgeObj k 6 (ePerm e).1 (ePerm e).2 2)) ^ p := by
        intro r hr; rw [(Finset.mem_filter.mp hr).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, ← pow_mul]
    rw [hb_pow]
    have hC_sum : (C : MME.TensorQ k 6) = ∑ _ : Fin C, (1 : MME.TensorQ k 6) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hC_sum, Finset.sum_mul]
    simp only [one_mul, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eSig _ _ (fun σ => rfl)).symm
  have hLHS_eq : a ^ j = MME.TensorQ.toQ (kronPow X b_star) := by
    dsimp [a, b_star]
    rw [← pow_mul]
    have hkp : ∀ n : ℕ, MME.TensorQ.toQ (kronPow X n) = (MME.TensorQ.toQ X) ^ n := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn =>
        change MME.TensorQ.toQ (MME.TensorObj.kron (kronPow X n) X) = (MME.TensorQ.toQ X) ^ (n + 1)
        rw [← MME.TensorQ.toQ_mul, ihn, pow_succ]
    exact (hkp (q * j)).symm
  have hRes0 : MME.TensorObj.Restrict (kronPow X b_star)
      (bigDirectSum k (fun σ : Fin numSig => edgeMonomial k (w σ))) := by
    have h := hC_le j hj_pos
    rw [hLHS_eq, hRHS_eq] at h
    exact h
  have hRes : MME.TensorObj.Restrict (targetTensor k b_star)
      (bigDirectSum k (fun σ : Fin numSig => edgeMonomial k (w σ))) :=
    MME.TensorObj.Restrict.trans (restrict_targetTensor_kronPow k b_star) hRes0
  obtain ⟨f, hf⟩ := hRes
  let packSite (σ : Fin numSig) (v : Fin 6)
      (wirePad : (e : Fin 8) → Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then W_max else 0) → Bool) :
      SiteIdx (w σ) v := fun e =>
    if h : (ePerm e).1 = v ∨ (ePerm e).2 = v then
      have hwle : w σ e ≤ W_max := by
        rw [← hw_sum σ]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      ⟨bitsToNat (fun j : Fin (w σ e) => wirePad e ⟨j.1, by simp only [if_pos h]; omega⟩),
        by simp only [siteEdgeDim, if_pos h]; exact bitsToNat_lt _⟩
    else
      ⟨0, by simp only [siteEdgeDim, if_neg h]; omega⟩
  let extToFin (v : Fin 6) (x : Fin (if v.1 < 4 then b_star else 0) → Bool) :
      Fin (extDim b_star v) :=
    if h : v.1 < 4 then
      ⟨bitsToNat (fun i : Fin b_star => x (i.cast (if_pos h).symm)),
        by simp only [extDim, if_pos h]; exact bitsToNat_lt _⟩
    else
      ⟨0, by simp only [extDim, if_neg h]; omega⟩
  let singleA : Fin numSig → (v : Fin 6) →
      (Fin (if v.1 < 4 then b_star else 0) → Bool) →
      ((e : Fin 8) → Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then W_max else 0) → Bool) → k :=
    fun σ v x wirePad =>
      f v (LinearMap.single k (fun i : Fin numSig => SiteIdx (w i) v → k) σ
        (Pi.single (packSite σ v wirePad) (1 : k))) (extToFin v x)
  refine ⟨b_star, lam, numSig, r_tree, W_max, w, singleA,
    hb_star_pos, hlam_pos, hlam_lt, hnumSig_pos, hnumSig_le, hw_sum, hwidth_bound, ?_, ?_⟩
  · intro σ v x w1 w2 hagree
    dsimp only [singleA]
    have hpack : packSite σ v w1 = packSite σ v w2 := by
      funext e
      dsimp only [packSite]
      split_ifs with h
      · apply Fin.ext; dsimp only; congr 1; funext j
        have hwle : w σ e ≤ W_max := by
          rw [← hw_sum σ]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        exact hagree e h ⟨j.1, lt_of_lt_of_le j.2 hwle⟩ j.2
      · rfl
    rw [hpack]
  · intro xA xB xC xD
    let extVec (v : Fin 6) : Fin (if v.1 < 4 then b_star else 0) → Bool := fun j =>
      if h0 : v.1 = 0 then xA (j.cast (if_pos (by omega)))
      else if h1 : v.1 = 1 then xB (j.cast (if_pos (by omega)))
      else if h2 : v.1 = 2 then xC (j.cast (if_pos (by omega)))
      else if h3 : v.1 = 3 then xD (j.cast (if_pos (by omega)))
      else false
    let idxX : ∀ v : Fin 6, Fin (extDim b_star v) := fun v => extToFin v (extVec v)
    let B := Basis.piTensorProduct (fun v : Fin 6 => Pi.basisFun k (Fin (extDim b_star v)))
    have hcoord := congrArg (fun t => B.repr t idxX) hf
    have hRHS_coord : B.repr (targetTensor k b_star).t idxX =
        if xA = xB ∧ xC = xD then (1 : k) else 0 := by
      dsimp only [targetTensor, mkFinObj]
      rw [map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single idxX]
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.piTensorProduct_repr_tprod_apply]
        have hprod1 : (∏ v : Fin 6, (Pi.basisFun k (Fin (extDim b_star v))).repr
            (Pi.single (idxX v) (1 : k)) (idxX v)) = 1 := by
          refine Finset.prod_eq_one fun v _ => by simp [Pi.basisFun_repr]
        rw [hprod1, mul_one]
        have h0 : (idxX 0).1 = bitsToNat xA := by simp [idxX, extToFin, extVec]
        have h1 : (idxX 1).1 = bitsToNat xB := by simp [idxX, extToFin, extVec]
        have h2 : (idxX 2).1 = bitsToNat xC := by simp [idxX, extToFin, extVec]
        have h3 : (idxX 3).1 = bitsToNat xD := by simp [idxX, extToFin, extVec]
        rw [h0, h1, h2, h3]
        have heqAB : bitsToNat xA = bitsToNat xB ↔ xA = xB :=
          ⟨fun h => (bitsToNatEquiv b_star).injective (Fin.ext h), fun h => by rw [h]⟩
        have heqCD : bitsToNat xC = bitsToNat xD ↔ xC = xD :=
          ⟨fun h => (bitsToNatEquiv b_star).injective (Fin.ext h), fun h => by rw [h]⟩
        simp [heqAB, heqCD]
      · intro idx _ hne
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.piTensorProduct_repr_tprod_apply]
        have hex : ∃ v : Fin 6, idx v ≠ idxX v := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨v, hv⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
        simp [Pi.basisFun_repr, Pi.single_eq_of_ne' hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hRHS_coord] at hcoord
    rw [← hcoord]
    dsimp only [bigDirectSum, edgeMonomial]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
    let eWire : ((e : Fin 8) → Fin (w σ e) → Bool) ≃ ((e : Fin 8) → Fin (2 ^ w σ e)) :=
      Equiv.piCongrRight fun e => bitsToNatEquiv (w σ e)
    rw [← eWire.sum_comp]
    refine Finset.sum_congr rfl fun wire _ => ?_
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, PiTensorProduct.map_tprod,
      Basis.piTensorProduct_repr_tprod_apply]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [LinearMap.comp_apply, Pi.basisFun_repr, singleA, idxX]
    have hpeq : projSite (eWire wire) v =
        packSite σ v (fun e j => if h : j.1 < w σ e then wire e ⟨j.1, h⟩ else false) := by
      funext e; apply Fin.ext
      dsimp only [projSite, packSite, eWire, bitsToNatEquiv, Equiv.piCongrRight_apply]
      split_ifs with h
      · simp
      · rfl
    rw [hpeq]

/-! ## Section 3: `z`-th power gadget `locTab` and exact tensor contraction identity -/

/-- Bundled single-copy `b_*`-bit decomposition data. -/
private structure SingleCopyData (k : Type) [Field k] where
  b_star : ℕ
  lam : ℝ
  numSig : ℕ
  r_tree : ℕ
  W_max : ℕ
  w : Fin numSig → Fin 8 → ℕ
  singleA : Fin numSig → (v : Fin 6) →
    (Fin (if v.1 < 4 then b_star else 0) → Bool) →
    ((e : Fin 8) → Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then W_max else 0) → Bool) → k
  hb_star_pos : 0 < b_star
  hlam_pos : 0 < lam
  hlam_lt : lam < 2
  hnumSig_pos : 0 < numSig
  hnumSig_le : numSig ≤ 2 ^ r_tree
  hw_sum : ∀ σ, ∑ e : Fin 8, w σ e = W_max
  hwidth_bound : ((W_max + 8 + 5 * r_tree : ℕ) : ℝ) ≤ 2 * lam * (b_star : ℝ)
  hA_indep : ∀ σ v x w1 w2,
    (∀ e (h : (ePerm e).1 = v ∨ (ePerm e).2 = v) (j : Fin W_max),
      j.1 < w σ e →
      w1 e ⟨j.1, by simp only [if_pos h]; exact j.2⟩ =
      w2 e ⟨j.1, by simp only [if_pos h]; exact j.2⟩) →
    singleA σ v x w1 = singleA σ v x w2
  hA_id : ∀ (xA xB xC xD : Fin b_star → Bool),
    let extVec (v : Fin 6) : Fin (if v.1 < 4 then b_star else 0) → Bool := fun j =>
      if h0 : v.1 = 0 then xA (j.cast (if_pos (by omega)))
      else if h1 : v.1 = 1 then xB (j.cast (if_pos (by omega)))
      else if h2 : v.1 = 2 then xC (j.cast (if_pos (by omega)))
      else if h3 : v.1 = 3 then xD (j.cast (if_pos (by omega)))
      else false
    (∑ σ : Fin numSig,
      ∑ wire : (e : Fin 8) → Fin (w σ e) → Bool,
        ∏ v : Fin 6,
          singleA σ v (extVec v) fun e j =>
            if h : j.1 < w σ e then wire e ⟨j.1, h⟩ else false) =
      if xA = xB ∧ xC = xD then (1 : k) else 0

/-- Spanning-tree edge indicator: `{0=ND, 3=MB, 4=AN, 6=NC, 7=DM}`. -/
private def isTreeEdge : Fin 8 → Bool :=
  ![true, false, false, true, true, false, true, true]

/-- Canonical incident tree edge at each site `v : Fin 6` (parent edge, or `ND=0` at root `5`). -/
private def canonTreeEdge : Fin 6 → Fin 8 :=
  ![4, 3, 6, 0, 7, 0]

private lemma canonTreeEdge_isTree (v : Fin 6) : isTreeEdge (canonTreeEdge v) = true := by
  fin_cases v <;> decide

private lemma canonTreeEdge_inc (v : Fin 6) :
    (ePerm (canonTreeEdge v)).1 = v ∨ (ePerm (canonTreeEdge v)).2 = v := by
  fin_cases v <;> decide

private lemma tree_agree_iff {α : Type}
    (tr : (e : Fin 8) → isTreeEdge e = true → α) :
    (∀ v : Fin 6, ∀ e : Fin 8, ∀ (ht : isTreeEdge e = true),
      ((ePerm e).1 = v ∨ (ePerm e).2 = v) →
      tr e ht = tr (canonTreeEdge v) (canonTreeEdge_isTree v)) ↔
    (∀ e : Fin 8, ∀ (ht : isTreeEdge e = true), tr e ht = tr 0 (by decide)) := by
  constructor
  · intro hall
    have h4 : tr 4 (by decide) = tr 0 (by decide) := by
      simpa [canonTreeEdge] using hall 5 4 (by decide) (by decide)
    have h6 : tr 6 (by decide) = tr 0 (by decide) := by
      simpa [canonTreeEdge] using hall 5 6 (by decide) (by decide)
    have h7 : tr 7 (by decide) = tr 0 (by decide) := by
      simpa [canonTreeEdge] using hall 3 7 (by decide) (by decide)
    have h3 : tr 3 (by decide) = tr 7 (by decide) := by
      simpa [canonTreeEdge] using hall 4 3 (by decide) (by decide)
    intro e ht
    fin_cases e
    · rfl
    · simp [isTreeEdge] at ht
    · simp [isTreeEdge] at ht
    · exact h3.trans h7
    · exact h4
    · simp [isTreeEdge] at ht
    · exact h6
    · exact h7
  · intro h0 v e ht _
    rw [h0 e ht, h0 (canonTreeEdge v) (canonTreeEdge_isTree v)]

/-- Finite set of valid rounded mean-width profiles `γ : Fin 8 → ℕ` with `∑ e, γ e ≤ W_max + 8`. -/
private abbrev GadProfile {k : Type} [Field k] (D : SingleCopyData k) : Type :=
  { g : Fin 8 → ℕ // ∑ e : Fin 8, g e ≤ D.W_max + 8 }

private instance {k : Type} [Field k] (D : SingleCopyData k) : Fintype (GadProfile D) := by
  have hfin : Finite (GadProfile D) := by
    refine Finite.of_injective
      (f := fun g : GadProfile D => fun e : Fin 8 =>
        (⟨g.1 e, lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
          (Nat.lt_succ_of_le g.2)⟩ : Fin (D.W_max + 9))) ?_
    intro a b hab
    apply Subtype.ext; funext e
    exact congrArg Fin.val (congrFun hab e)
  exact Fintype.ofFinite (GadProfile D)

private def numGad {k : Type} [Field k] (D : SingleCopyData k) : ℕ :=
  Fintype.card (GadProfile D)

private lemma numGad_pos {k : Type} [Field k] (D : SingleCopyData k) : 0 < numGad D := by
  have : Nonempty (GadProfile D) := ⟨⟨fun _ => 0, by simp⟩⟩
  exact Fintype.card_pos

private def eGad {k : Type} [Field k] (D : SingleCopyData k) : Fin (numGad D) ≃ GadProfile D :=
  (Fintype.equivFin (GadProfile D)).symm

private def gadBundles {k : Type} [Field k] (D : SingleCopyData k)
    (γ : Fin (numGad D)) (e : Fin 8) : ℕ :=
  (eGad D γ).1 e + if isTreeEdge e then D.r_tree else 0

private lemma gadBundles_sum_le {k : Type} [Field k] (D : SingleCopyData k) (γ : Fin (numGad D)) :
    (∑ e : Fin 8, (gadBundles D γ e : ℝ)) ≤ 2 * D.lam * (D.b_star : ℝ) := by
  have hnat : ∑ e : Fin 8, gadBundles D γ e ≤ D.W_max + 8 + 5 * D.r_tree := by
    dsimp only [gadBundles]
    rw [Finset.sum_add_distrib]
    have htree : ∑ e : Fin 8, (if isTreeEdge e = true then D.r_tree else 0) = 5 * D.r_tree := by
      rw [Fin.sum_univ_eight]; simp [isTreeEdge]; ring
    rw [htree]
    exact Nat.add_le_add_right (eGad D γ).2 _
  have hcast : (∑ e : Fin 8, (gadBundles D γ e : ℝ)) ≤ ((D.W_max + 8 + 5 * D.r_tree : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans D.hwidth_bound

private lemma gadBundles_half_le {k : Type} [Field k] (D : SingleCopyData k) (γ : Fin (numGad D)) :
    (∑ i : Fin 4, (gadBundles D γ (Fin.castAdd 4 i) : ℝ)) ≤ D.lam * (D.b_star : ℝ) ∨
    (∑ i : Fin 4, (gadBundles D γ (Fin.natAdd 4 i) : ℝ)) ≤ D.lam * (D.b_star : ℝ) := by
  have hsum : (∑ i : Fin 4, (gadBundles D γ (Fin.castAdd 4 i) : ℝ)) +
      (∑ i : Fin 4, (gadBundles D γ (Fin.natAdd 4 i) : ℝ)) =
      ∑ e : Fin 8, (gadBundles D γ e : ℝ) :=
    (Fin.sum_univ_add (a := 4) (b := 4) (f := fun e : Fin (4 + 4) => (gadBundles D γ e : ℝ))).symm
  have hle := gadBundles_sum_le D γ
  by_cases h1 : (∑ i : Fin 4, (gadBundles D γ (Fin.castAdd 4 i) : ℝ)) ≤ D.lam * (D.b_star : ℝ)
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- Bit lengths and cumulative edge offsets matching `six_sites_gadget`. -/
@[reducible]
private def extBits {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ) (v : Fin 6) : ℕ :=
  if v.1 < 4 then D.b_star * z else 0

@[reducible]
private def edgeLen {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) : ℕ :=
  if (ePerm e).1 = v ∨ (ePerm e).2 = v then gadBundles D γ e * z else 0

@[reducible]
private def siteArity {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) : ℕ :=
  extBits D z v +
    (edgeLen D z γ v 0 + (edgeLen D z γ v 1 + (edgeLen D z γ v 2 + (edgeLen D z γ v 3 +
      (edgeLen D z γ v 4 + (edgeLen D z γ v 5 + (edgeLen D z γ v 6 + edgeLen D z γ v 7)))))))

private def edgeStart {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) : ℕ :=
  let L := edgeLen D z γ v
  let B := extBits D z v
  match e.1 with
  | 0 => B
  | 1 => B + L 0
  | 2 => B + L 0 + L 1
  | 3 => B + L 0 + L 1 + L 2
  | 4 => B + L 0 + L 1 + L 2 + L 3
  | 5 => B + L 0 + L 1 + L 2 + L 3 + L 4
  | 6 => B + L 0 + L 1 + L 2 + L 3 + L 4 + L 5
  | _ => B + L 0 + L 1 + L 2 + L 3 + L 4 + L 5 + L 6

private lemma edgeStart_add_le {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) :
    edgeStart D z γ v e + edgeLen D z γ v e ≤ siteArity D z γ v := by
  fin_cases e <;> (simp only [edgeStart, siteArity]; dsimp; omega)

private def unExt {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (i : Fin (extBits D z v)) : Bool :=
  inp ⟨i.1, by dsimp [siteArity]; omega⟩

private def unEdge {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (e : Fin 8) (i : Fin (edgeLen D z γ v e)) : Bool :=
  inp ⟨edgeStart D z γ v e + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) (edgeStart_add_le D z γ v e)⟩

private lemma fin_append_val {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) (i : Fin (m + n)) :
    Fin.append a b i =
      if h : i.1 < m then a ⟨i.1, h⟩ else b ⟨i.1 - m, by omega⟩ := by
  by_cases h : i.1 < m
  · rw [dif_pos h]
    have h1 : i = Fin.castAdd n ⟨i.1, h⟩ := Fin.ext rfl
    conv_lhs => rw [h1]
    exact Fin.append_left a b ⟨i.1, h⟩
  · rw [dif_neg h]
    have h1 : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [h1]
    exact Fin.append_right a b ⟨i.1 - m, by omega⟩

private lemma unExt_pack {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6)
    (ext : Fin (extBits D z v) → Bool)
    (sl : (e : Fin 8) → Fin (edgeLen D z γ v e) → Bool) :
    unExt D z γ v
      (Fin.append ext (Fin.append (sl 0) (Fin.append (sl 1) (Fin.append (sl 2)
        (Fin.append (sl 3) (Fin.append (sl 4) (Fin.append (sl 5) (Fin.append (sl 6) (sl 7))))))))) =
      ext := by
  funext i; unfold unExt; rw [fin_append_val, dif_pos i.2]

private lemma unEdge_pack {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6)
    (ext : Fin (extBits D z v) → Bool)
    (sl : (e : Fin 8) → Fin (edgeLen D z γ v e) → Bool) (e : Fin 8) :
    unEdge D z γ v
      (Fin.append ext (Fin.append (sl 0) (Fin.append (sl 1) (Fin.append (sl 2)
        (Fin.append (sl 3) (Fin.append (sl 4) (Fin.append (sl 5) (Fin.append (sl 6) (sl 7))))))))) e =
      sl e := by
  funext i
  unfold unEdge
  fin_cases e
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_pos (by dsimp; omega)]
    exact congrArg (sl 0) (Fin.ext (by dsimp; omega))
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_pos (by dsimp; omega)]
    exact congrArg (sl 1) (Fin.ext (by dsimp; omega))
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_pos (by dsimp; omega)]
    exact congrArg (sl 2) (Fin.ext (by dsimp; omega))
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_pos (by dsimp; omega)]
    exact congrArg (sl 3) (Fin.ext (by dsimp; omega))
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_pos (by dsimp; omega)]
    exact congrArg (sl 4) (Fin.ext (by dsimp; omega))
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_pos (by dsimp; omega)]
    exact congrArg (sl 5) (Fin.ext (by dsimp; omega))
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_pos (by dsimp; omega)]
    exact congrArg (sl 6) (Fin.ext (by dsimp; omega))
  · simp only [edgeStart]
    rw [fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega),
      fin_append_val, dif_neg (by dsimp; omega), fin_append_val, dif_neg (by dsimp; omega)]
    exact congrArg (sl 7) (Fin.ext (by dsimp; omega))

/-- Ceiling division `⌈u / z⌉` for `z ≥ 1`. -/
private def ceilDiv (u z : ℕ) : ℕ := (u + z - 1) / z

private lemma le_ceilDiv_mul (u z : ℕ) (hz : 1 ≤ z) : u ≤ ceilDiv u z * z := by
  unfold ceilDiv
  have h := Nat.div_add_mod (u + z - 1) z
  have hlt : (u + z - 1) % z < z := Nat.mod_lt _ (by omega)
  rw [mul_comm] at h; omega

private lemma ceilDiv_mul_lt (u z : ℕ) : ceilDiv u z * z ≤ u + z - 1 := by
  unfold ceilDiv
  exact Nat.div_mul_le_self (u + z - 1) z

private lemma ceilDiv_eq_iff (u z g : ℕ) (hz : 1 ≤ z) :
    ceilDiv u z = g ↔ (if g = 0 then u = 0 else (g - 1) * z < u ∧ u ≤ g * z) := by
  unfold ceilDiv
  by_cases hg : g = 0
  · subst hg
    simp only [↓reduceIte, Nat.div_eq_zero_iff]
    omega
  · simp only [hg, ↓reduceIte]
    have hq := Nat.div_add_mod (u + z - 1) z
    have hmod : (u + z - 1) % z < z := Nat.mod_lt _ (by omega)
    constructor
    · intro h
      rw [h, mul_comm] at hq
      have hgm : (g - 1) * z + z = g * z := by
        cases g with
        | zero => exact absurd rfl hg
        | succ g' => simp [Nat.add_mul]
      omega
    · rintro ⟨h1, h2⟩
      have hgm : (g - 1) * z + z = g * z := by
        cases g with
        | zero => exact absurd rfl hg
        | succ g' => simp [Nat.add_mul]
      have hlo : g * z ≤ u + z - 1 := by omega
      have hhi : u + z - 1 < (g + 1) * z := by
        rw [add_mul, one_mul]; omega
      have hdiv1 : g ≤ (u + z - 1) / z := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
      have hdiv2 : (u + z - 1) / z < g + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
      omega

/-- Interval-packing bijection for variable-length bit vectors into a padded buffer `Fin N`. -/
private def prefSum {z : ℕ} (len : Fin z → ℕ) (t : Fin z) : ℕ :=
  ∑ s : Fin z, if s.1 < t.1 then len s else 0

private lemma prefSum_add_lt {z : ℕ} (len : Fin z → ℕ) (t : Fin z) (j : Fin (len t)) :
    prefSum len t + j.1 < ∑ s : Fin z, len s := by
  have hle : prefSum len t + len t ≤ ∑ s : Fin z, len s := by
    have hsplit : (∑ s : Fin z, if s.1 ≤ t.1 then len s else 0) = prefSum len t + len t := by
      unfold prefSum
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun s : Fin z => s.1 ≤ t.1) =
          insert t (Finset.univ.filter (fun s : Fin z => s.1 < t.1)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hlt : s.1 < t.1
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext (by omega))
        · rintro (rfl | hlt) <;> omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
    rw [← hsplit]
    exact Finset.sum_le_sum fun s _ => by split_ifs <;> omega
  omega

private lemma prefSum_lt_of_lt {z : ℕ} (len : Fin z → ℕ) {t1 t2 : Fin z} (h : t1.1 < t2.1) :
    prefSum len t1 + len t1 ≤ prefSum len t2 := by
  unfold prefSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hsub : insert t1 (Finset.univ.filter (fun s : Fin z => s.1 < t1.1)) ⊆
      Finset.univ.filter (fun s : Fin z => s.1 < t2.1) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rcases hs with rfl | hlt
    · exact h
    · omega
  have hle := Finset.sum_le_sum_of_subset (f := len) hsub
  rw [Finset.sum_insert (by simp), add_comm] at hle
  exact hle

private def intervalIdxEquiv {z : ℕ} (len : Fin z → ℕ) :
    (Σ t : Fin z, Fin (len t)) ≃ Fin (∑ t : Fin z, len t) :=
  Equiv.ofBijective
    (fun p => ⟨prefSum len p.1 + p.2.1, prefSum_add_lt len p.1 p.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro ⟨t1, j1⟩ ⟨t2, j2⟩ heq
      have hval : prefSum len t1 + j1.1 = prefSum len t2 + j2.1 := congrArg Fin.val heq
      rcases lt_trichotomy t1.1 t2.1 with hlt | heqt | hgt
      · have := prefSum_lt_of_lt len hlt; have := j1.2; omega
      · have ht : t1 = t2 := Fin.ext heqt
        subst ht
        have hv : j1.1 = j2.1 := by simpa using hval
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
      · have := prefSum_lt_of_lt len hgt; have := j2.2; omega,
      by simp⟩)

private def packIntervalEquiv {z N : ℕ} (len : Fin z → ℕ) (hN : ∑ t : Fin z, len t ≤ N) :
    ((t : Fin z) → Fin (len t) → Bool) ≃
      { f : Fin N → Bool // ∀ idx : Fin N, (∑ t : Fin z, len t) ≤ idx.1 → f idx = false } where
  toFun wire :=
    ⟨fun idx =>
      if h : idx.1 < ∑ t : Fin z, len t then
        let p := (intervalIdxEquiv len).symm ⟨idx.1, h⟩
        wire p.1 p.2
      else false,
     fun idx hge => dif_neg (by omega)⟩
  invFun f t j :=
    f.1 ⟨prefSum len t + j.1, lt_of_lt_of_le (prefSum_add_lt len t j) hN⟩
  left_inv wire := by
    funext t j
    have hlt : prefSum len t + j.1 < ∑ s : Fin z, len s := prefSum_add_lt len t j
    dsimp only
    rw [dif_pos hlt]
    have hsymm : (intervalIdxEquiv len).symm ⟨prefSum len t + j.1, hlt⟩ = ⟨t, j⟩ :=
      (intervalIdxEquiv len).symm_apply_apply ⟨t, j⟩
    rw [hsymm]
  right_inv f := by
    apply Subtype.ext; funext idx
    dsimp only
    by_cases h : idx.1 < ∑ t : Fin z, len t
    · rw [dif_pos h]
      set p := (intervalIdxEquiv len).symm ⟨idx.1, h⟩
      have happ : intervalIdxEquiv len p = ⟨idx.1, h⟩ := (intervalIdxEquiv len).apply_symm_apply _
      have hval : prefSum len p.1 + p.2.1 = idx.1 := congrArg Fin.val happ
      exact congrArg f.1 (Fin.ext hval)
    · rw [dif_neg h]
      exact (f.2 idx (by omega)).symm

/-- Local scalar table `locTab` at site `v` for profile `γ` and replication factor `z`. -/
private def wCode {k : Type} [Field k] (D : SingleCopyData k) (c : ℕ) (e : Fin 8) : ℕ :=
  if hc : c < D.numSig then D.w ⟨c, hc⟩ e else 0

private def singleAPad {k : Type} [Field k] (D : SingleCopyData k) (c : ℕ) (v : Fin 6)
    (x : Fin (if v.1 < 4 then D.b_star else 0) → Bool)
    (wpad : (e : Fin 8) → Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then D.W_max else 0) → Bool) : k :=
  if hc : c < D.numSig then D.singleA ⟨c, hc⟩ v x wpad else 0

private def payBit {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (e : Fin 8) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v)
    (idx : Fin ((eGad D γ).1 e * z)) : Bool :=
  unEdge D z γ v inp e ⟨idx.1, by
    simp only [edgeLen, if_pos he, gadBundles, Nat.add_mul]
    exact lt_of_lt_of_le idx.2 (Nat.le_add_right _ _)⟩

private def treeBit {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (e : Fin 8) (ht : isTreeEdge e = true) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v)
    (idx : Fin (D.r_tree * z)) : Bool :=
  unEdge D z γ v inp e ⟨(eGad D γ).1 e * z + idx.1, by
    simp only [edgeLen, if_pos he, gadBundles, if_pos ht, Nat.add_mul]
    exact Nat.add_lt_add_left idx.2 _⟩

private def locTab {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool) : k :=
  let g := (eGad D γ).1
  let myTree : Fin (D.r_tree * z) → Bool :=
    treeBit D z γ v inp (canonTreeEdge v) (canonTreeEdge_isTree v) (canonTreeEdge_inc v)
  let myCode (t : Fin z) : ℕ :=
    bitsToNat (fun r : Fin D.r_tree => myTree (finProdFinEquiv (r, t)))
  let prefOff (t : Fin z) (e : Fin 8) : ℕ :=
    ∑ s : Fin z, if s.1 < t.1 then wCode D (myCode s) e else 0
  let totUse (e : Fin 8) : ℕ := ∑ s : Fin z, wCode D (myCode s) e
  let treeOk : k :=
    if ∀ (e : Fin 8) (ht : isTreeEdge e = true) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v),
      treeBit D z γ v inp e ht he = myTree then 1 else 0
  let codeOk : k :=
    if ∀ t : Fin z, myCode t < D.numSig then 1 else 0
  let meanOk : k :=
    if v = 5 → ∀ e : Fin 8, ceilDiv (totUse e) z = g e then 1 else 0
  let pinOk : k :=
    if ∀ (e : Fin 8) (he : (ePerm e).1 = v) (idx : Fin (g e * z)),
      totUse e ≤ idx.1 → payBit D z γ v inp e (Or.inl he) idx = false then 1 else 0
  let extBlock (t : Fin z) (i : Fin (if v.1 < 4 then D.b_star else 0)) : Bool :=
    if hv : v.1 < 4 then
      unExt D z γ v inp ⟨(finProdFinEquiv (⟨i.1, by simpa [hv] using i.2⟩, t)).1, by
        simp only [extBits, if_pos hv]; exact (finProdFinEquiv _).2⟩
    else false
  let routedPay (t : Fin z) (e : Fin 8)
      (j : Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then D.W_max else 0)) : Bool :=
    if he : (ePerm e).1 = v ∨ (ePerm e).2 = v then
      if hlt : prefOff t e + j.1 < g e * z then
        payBit D z γ v inp e he ⟨prefOff t e + j.1, hlt⟩
      else false
    else false
  treeOk * codeOk * meanOk * pinOk *
    ∏ t : Fin z, singleAPad D (myCode t) v (extBlock t) (routedPay t)

/-- Splitting a bundle wire vector `Fin (gadBundles D γ e * z) → Bool` into payload + tree bits. -/
private def splitBundleEquiv {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) :
    ((e : Fin 8) → Fin (gadBundles D γ e * z) → Bool) ≃
      (((e : Fin 8) → Fin ((eGad D γ).1 e * z) → Bool) ×
       ((e : Fin 8) → isTreeEdge e = true → Fin (D.r_tree * z) → Bool)) where
  toFun wb :=
    (fun e idx => wb e ⟨idx.1, by
       simp only [gadBundles, Nat.add_mul]; exact lt_of_lt_of_le idx.2 (Nat.le_add_right _ _)⟩,
     fun e ht idx => wb e ⟨(eGad D γ).1 e * z + idx.1, by
       simp only [gadBundles, if_pos ht, Nat.add_mul]; exact Nat.add_lt_add_left idx.2 _⟩)
  invFun pt e i :=
    if h : i.1 < (eGad D γ).1 e * z then
      pt.1 e ⟨i.1, h⟩
    else
      if ht : isTreeEdge e = true then
        pt.2 e ht ⟨i.1 - (eGad D γ).1 e * z, by
          have hi := i.2; simp only [gadBundles, if_pos ht, Nat.add_mul] at hi; omega⟩
      else false
  left_inv wb := by
    funext e i
    dsimp only
    by_cases h : i.1 < (eGad D γ).1 e * z
    · simp only [dif_pos h]
    · rw [dif_neg h]
      by_cases ht : isTreeEdge e = true
      · rw [dif_pos ht]
        exact congrArg (wb e) (Fin.ext (by dsimp; omega))
      · exfalso; have hi := i.2
        simp only [gadBundles, if_neg ht, add_zero] at hi; omega
  right_inv pt := by
    apply Prod.ext
    · funext e idx; dsimp only; rw [dif_pos idx.2]
    · funext e ht idx; dsimp only
      rw [dif_neg (by omega), dif_pos ht]
      exact congrArg (pt.2 e ht) (Fin.ext (by dsimp; omega))

/-- Helper: product of `if P a then 1 else 0` over a finite type equals `if ∀ a, P a then 1 else 0`. -/
private lemma prod_ite_one_zero {k : Type} [Field k] {α : Type} [Fintype α]
    (P : α → Prop) [∀ a, Decidable (P a)] [Decidable (∀ a, P a)] :
    (∏ a : α, (if P a then (1 : k) else 0)) = if ∀ a : α, P a then 1 else 0 := by
  by_cases h : ∀ a, P a
  · rw [if_pos h]; exact Finset.prod_eq_one fun a _ => if_pos (h a)
  · rw [if_neg h]; push Not at h; obtain ⟨a, ha⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-- Helper extracting `t`-th external block at site `v` from `xA, xB, xC, xD`. -/
private def blockExt {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (xA xB xC xD : Fin (D.b_star * z) → Bool)
    (t : Fin z) (v : Fin 6) (i : Fin (if v.1 < 4 then D.b_star else 0)) : Bool :=
  if h0 : v.1 = 0 then xA (finProdFinEquiv (⟨i.1, by simpa [h0] using i.2⟩, t))
  else if h1 : v.1 = 1 then xB (finProdFinEquiv (⟨i.1, by simpa [h1] using i.2⟩, t))
  else if h2 : v.1 = 2 then xC (finProdFinEquiv (⟨i.1, by simpa [h2] using i.2⟩, t))
  else if h3 : v.1 = 3 then xD (finProdFinEquiv (⟨i.1, by simpa [h3] using i.2⟩, t))
  else false

/-- Helper building the site-`v` external bit vector from `xA, xB, xC, xD`. -/
private def mkExtVec {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (xA xB xC xD : Fin (D.b_star * z) → Bool)
    (v : Fin 6) (j : Fin (extBits D z v)) : Bool :=
  if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
  else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
  else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
  else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
  else false

/-- Helper building the packed input to `locTab` at site `v` from `wireBits`. -/
private def mkSiteInp {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (xA xB xC xD : Fin (D.b_star * z) → Bool)
    (wireBits : (e : Fin 8) → Fin (gadBundles D γ e * z) → Bool)
    (v : Fin 6) : Fin (siteArity D z γ v) → Bool :=
  let slice (e : Fin 8) : Fin (edgeLen D z γ v e) → Bool :=
    if h : (ePerm e).1 = v ∨ (ePerm e).2 = v then
      fun j => wireBits e (j.cast (if_pos h))
    else fun _ => false
  Fin.append (mkExtVec D z xA xB xC xD v)
    (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
      (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
        (Fin.append (slice 6) (slice 7))))))))

private lemma unExt_mkSiteInp {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (xA xB xC xD : Fin (D.b_star * z) → Bool)
    (wireBits : (e : Fin 8) → Fin (gadBundles D γ e * z) → Bool) (v : Fin 6) :
    unExt D z γ v (mkSiteInp D z γ xA xB xC xD wireBits v) = mkExtVec D z xA xB xC xD v := by
  unfold mkSiteInp
  exact unExt_pack D z γ v (mkExtVec D z xA xB xC xD v) (fun e =>
    if h : (ePerm e).1 = v ∨ (ePerm e).2 = v then
      fun j => wireBits e (j.cast (if_pos h))
    else fun _ => false)

private lemma unEdge_mkSiteInp {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (xA xB xC xD : Fin (D.b_star * z) → Bool)
    (wireBits : (e : Fin 8) → Fin (gadBundles D γ e * z) → Bool) (v : Fin 6) (e : Fin 8) :
    unEdge D z γ v (mkSiteInp D z γ xA xB xC xD wireBits v) e =
      if h : (ePerm e).1 = v ∨ (ePerm e).2 = v then
        fun j => wireBits e (j.cast (if_pos h))
      else fun _ => false := by
  unfold mkSiteInp
  exact unEdge_pack D z γ v (mkExtVec D z xA xB xC xD v) (fun e' =>
    if h : (ePerm e').1 = v ∨ (ePerm e').2 = v then
      fun j => wireBits e' (j.cast (if_pos h))
    else fun _ => false) e

/-- Step 3a: Simplify the 6-site product of `locTab` on a split `(pay, tr)` assignment. -/
private lemma locTab_prod_split {k : Type} [Field k] (D : SingleCopyData k)
    (z : ℕ) (γ : Fin (numGad D)) (xA xB xC xD : Fin (D.b_star * z) → Bool)
    (tr : (e : Fin 8) → isTreeEdge e = true → Fin (D.r_tree * z) → Bool)
    (pay : (e : Fin 8) → Fin ((eGad D γ).1 e * z) → Bool) :
    (∏ v : Fin 6,
      locTab D z γ v (mkSiteInp D z γ xA xB xC xD ((splitBundleEquiv D z γ).symm (pay, tr)) v)) =
    if (∀ e (ht : isTreeEdge e = true), tr e ht = tr 0 (by decide)) ∧
       (∀ t : Fin z, bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, t))) < D.numSig) ∧
       (∀ e : Fin 8, ceilDiv (∑ s : Fin z, wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) z = (eGad D γ).1 e) ∧
       (∀ e : Fin 8, ∀ idx : Fin ((eGad D γ).1 e * z),
         (∑ s : Fin z, wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) ≤ idx.1 →
         pay e idx = false) then
      ∏ v : Fin 6, ∏ t : Fin z,
        singleAPad D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, t)))) v
          (blockExt D z xA xB xC xD t v)
          (fun e j =>
            if _ : (ePerm e).1 = v ∨ (ePerm e).2 = v then
              let off := ∑ s : Fin z, if s.1 < t.1 then
                wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e else 0
              if hlt : off + j.1 < (eGad D γ).1 e * z then pay e ⟨off + j.1, hlt⟩ else false
            else false)
    else 0 := by
  let g := (eGad D γ).1
  let wb := (splitBundleEquiv D z γ).symm (pay, tr)
  let inpV (v : Fin 6) := mkSiteInp D z γ xA xB xC xD wb v
  have hpayBit : ∀ (v : Fin 6) (e : Fin 8) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v)
      (idx : Fin (g e * z)),
      payBit D z γ v (inpV v) e he idx = pay e idx := by
    intro v e he idx
    unfold payBit; dsimp only [inpV]
    rw [unEdge_mkSiteInp]
    simp only [wb, dif_pos he, splitBundleEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast]
    rw [dif_pos idx.2]
  have htreeBit : ∀ (v : Fin 6) (e : Fin 8) (ht : isTreeEdge e = true)
      (he : (ePerm e).1 = v ∨ (ePerm e).2 = v),
      treeBit D z γ v (inpV v) e ht he = tr e ht := by
    intro v e ht he
    funext idx; unfold treeBit; dsimp only [inpV]
    rw [unEdge_mkSiteInp]
    simp only [wb, dif_pos he, splitBundleEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast]
    rw [dif_neg (by omega), dif_pos ht]
    exact congrArg (tr e ht) (Fin.ext (by dsimp; omega))
  change (∏ v : Fin 6, locTab D z γ v (inpV v)) = _
  dsimp only [locTab]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, prod_ite_one_zero, prod_ite_one_zero, prod_ite_one_zero,
    prod_ite_one_zero]
  have htree_cond := tree_agree_iff tr
  by_cases htr : ∀ e (ht : isTreeEdge e = true), tr e ht = tr 0 (by decide)
  · have htr1 : ∀ v : Fin 6, ∀ (e : Fin 8) (ht : isTreeEdge e = true)
        (he : (ePerm e).1 = v ∨ (ePerm e).2 = v),
        treeBit D z γ v (inpV v) e ht he =
        treeBit D z γ v (inpV v) (canonTreeEdge v) (canonTreeEdge_isTree v) (canonTreeEdge_inc v) := by
      intro v e ht he
      rw [htreeBit, htreeBit, htr e ht, htr (canonTreeEdge v) (canonTreeEdge_isTree v)]
    have hmy : ∀ v : Fin 6,
        treeBit D z γ v (inpV v) (canonTreeEdge v) (canonTreeEdge_isTree v) (canonTreeEdge_inc v) =
        tr 0 (by decide) := by
      intro v; rw [htreeBit, htr]
    simp_rw [if_pos htr1, one_mul, hmy]
    have hcode_iff : (∀ _ : Fin 6, ∀ t : Fin z,
        bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, t))) < D.numSig) ↔
        (∀ t : Fin z, bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, t))) < D.numSig) :=
      ⟨fun h => h 0, fun h _ => h⟩
    have hmean_iff : (∀ v : Fin 6, v = 5 → ∀ e : Fin 8,
        ceilDiv (∑ s : Fin z, wCode D (bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) z = g e) ↔
        (∀ e : Fin 8, ceilDiv (∑ s : Fin z, wCode D (bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) z = g e) :=
      ⟨fun h => h 5 rfl, fun h _ _ => h⟩
    have hpin_iff : (∀ v : Fin 6, ∀ (e : Fin 8) (he : (ePerm e).1 = v) (idx : Fin (g e * z)),
        (∑ s : Fin z, wCode D (bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) ≤ idx.1 →
        payBit D z γ v (inpV v) e (Or.inl he) idx = false) ↔
        (∀ e : Fin 8, ∀ idx : Fin (g e * z),
          (∑ s : Fin z, wCode D (bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) ≤ idx.1 →
          pay e idx = false) := by
      constructor
      · intro h e idx hge; have := h (ePerm e).1 e rfl idx hge; rwa [hpayBit] at this
      · intro h v e he idx hge; rw [hpayBit]; exact h e idx hge
    rw [if_congr hcode_iff rfl rfl, if_congr hmean_iff rfl rfl, if_congr hpin_iff rfl rfl]
    by_cases hc : ∀ t : Fin z, bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, t))) < D.numSig
    · by_cases hm : ∀ e : Fin 8, ceilDiv (∑ s : Fin z, wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) z = g e
      · by_cases hp : ∀ e : Fin 8, ∀ idx : Fin (g e * z),
            (∑ s : Fin z, wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) ≤ idx.1 →
            pay e idx = false
        · rw [if_pos hc, if_pos hm, if_pos hp, one_mul, one_mul, one_mul, if_pos ⟨htr, hc, hm, hp⟩]
          refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun t _ => ?_
          congr 1
          · funext i
            dsimp only [inpV]
            rw [unExt_mkSiteInp]
            fin_cases v <;>
              (simp [blockExt, mkExtVec, extBits];
               try exact congrArg _ (Fin.ext (by simp [finProdFinEquiv])))
          · funext e j
            by_cases he : (ePerm e).1 = v ∨ (ePerm e).2 = v
            · rw [dif_pos he, dif_pos he]
              by_cases hlt :
                  (∑ s : Fin z, if s.1 < t.1 then
                    wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e else 0) +
                    j.1 < g e * z
              · rw [dif_pos hlt, dif_pos hlt]; exact hpayBit v e he _
              · rw [dif_neg hlt, dif_neg hlt]
            · rw [dif_neg he, dif_neg he]
        · rw [if_pos hc, if_pos hm, if_neg hp, one_mul, one_mul, zero_mul, if_neg (by tauto)]
      · rw [if_pos hc, if_neg hm, one_mul, zero_mul, zero_mul, if_neg (by tauto)]
    · rw [if_neg hc, zero_mul, zero_mul, zero_mul, if_neg (by tauto)]
  · have htr0 : ¬ (∀ v : Fin 6, ∀ (e : Fin 8) (ht : isTreeEdge e = true)
        (he : (ePerm e).1 = v ∨ (ePerm e).2 = v),
        treeBit D z γ v (inpV v) e ht he =
        treeBit D z γ v (inpV v) (canonTreeEdge v) (canonTreeEdge_isTree v) (canonTreeEdge_inc v)) := by
      intro h; apply htr; apply htree_cond.mp
      intro v e ht he; have := h v e ht he; rwa [htreeBit, htreeBit] at this
    rw [if_neg htr0, zero_mul, zero_mul, zero_mul, zero_mul, if_neg (by tauto)]

/-- Step 3b: Collapse wireBits sum for a single profile `γ` into a sum over `σ` and packed wires. -/
private lemma locTab_sum_gamma {k : Type} [Field k] (D : SingleCopyData k)
    (z : ℕ) (hz : 1 ≤ z) (xA xB xC xD : Fin (D.b_star * z) → Bool) (γ : Fin (numGad D)) :
    (∑ wireBits : (e : Fin 8) → Fin (gadBundles D γ e * z) → Bool,
      ∏ v : Fin 6, locTab D z γ v (mkSiteInp D z γ xA xB xC xD wireBits v)) =
    ∑ σ : Fin z → Fin D.numSig,
      if (∀ e : Fin 8, ceilDiv (∑ s : Fin z, D.w (σ s) e) z = (eGad D γ).1 e) then
        ∑ wire : (e : Fin 8) → (t : Fin z) → Fin (D.w (σ t) e) → Bool,
          ∏ t : Fin z, ∏ v : Fin 6,
            D.singleA (σ t) v (blockExt D z xA xB xC xD t v) fun e j =>
              if h : j.1 < D.w (σ t) e then wire e t ⟨j.1, h⟩ else false
      else 0 := by
  let g := (eGad D γ).1
  rw [← (splitBundleEquiv D z γ).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [locTab_prod_split D z γ xA xB xC xD]
  -- Collapse the `tr` sum to constant `tr` equal to `tr0 : Fin (D.r_tree * z) → Bool`
  let constTr (tr0 : Fin (D.r_tree * z) → Bool) :
      (e : Fin 8) → isTreeEdge e = true → Fin (D.r_tree * z) → Bool := fun _ _ => tr0
  have hsum_tr : (∑ tr : (e : Fin 8) → isTreeEdge e = true → Fin (D.r_tree * z) → Bool,
      ∑ pay : (e : Fin 8) → Fin (g e * z) → Bool,
        if (∀ e (ht : isTreeEdge e = true), tr e ht = tr 0 (by decide)) ∧
           (∀ t : Fin z, bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, t))) < D.numSig) ∧
           (∀ e : Fin 8, ceilDiv (∑ s : Fin z, wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) z = g e) ∧
           (∀ e : Fin 8, ∀ idx : Fin (g e * z),
             (∑ s : Fin z, wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) ≤ idx.1 →
             pay e idx = false) then
          ∏ v : Fin 6, ∏ t : Fin z,
            singleAPad D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, t)))) v
              (blockExt D z xA xB xC xD t v)
              (fun e j =>
                if _ : (ePerm e).1 = v ∨ (ePerm e).2 = v then
                  let off := ∑ s : Fin z, if s.1 < t.1 then
                    wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e else 0
                  if hlt : off + j.1 < g e * z then pay e ⟨off + j.1, hlt⟩ else false
                else false)
        else 0) =
      ∑ tr0 : Fin (D.r_tree * z) → Bool,
        if (∀ t : Fin z, bitsToNat (fun r : Fin D.r_tree => tr0 (finProdFinEquiv (r, t))) < D.numSig) ∧
           (∀ e : Fin 8, ceilDiv (∑ s : Fin z, wCode D (bitsToNat (fun r => tr0 (finProdFinEquiv (r, s)))) e) z = g e) then
          ∑ pay : (e : Fin 8) → Fin (g e * z) → Bool,
            if (∀ e : Fin 8, ∀ idx : Fin (g e * z),
              (∑ s : Fin z, wCode D (bitsToNat (fun r => tr0 (finProdFinEquiv (r, s)))) e) ≤ idx.1 →
              pay e idx = false) then
              ∏ v : Fin 6, ∏ t : Fin z,
                singleAPad D (bitsToNat (fun r => tr0 (finProdFinEquiv (r, t)))) v
                  (blockExt D z xA xB xC xD t v)
                  (fun e j =>
                    if _ : (ePerm e).1 = v ∨ (ePerm e).2 = v then
                      let off := ∑ s : Fin z, if s.1 < t.1 then
                        wCode D (bitsToNat (fun r => tr0 (finProdFinEquiv (r, s)))) e else 0
                      if hlt : off + j.1 < g e * z then pay e ⟨off + j.1, hlt⟩ else false
                    else false)
            else 0
        else 0 := by
    rw [← Finset.sum_filter_of_ne (p := fun tr => ∀ e (ht : isTreeEdge e = true), tr e ht = tr 0 (by decide))]
    · refine Finset.sum_bij (fun tr _ => tr 0 (by decide)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro tr1 h1 tr2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        funext e ht; rw [h1 e ht, h2 e ht, heq]
      · intro tr0 _; exact ⟨constTr tr0, by simp [constTr], rfl⟩
      · intro tr htr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htr
        by_cases hcm : (∀ t : Fin z, bitsToNat (fun r : Fin D.r_tree => tr 0 (by decide) (finProdFinEquiv (r, t))) < D.numSig) ∧
            (∀ e : Fin 8, ceilDiv (∑ s : Fin z, wCode D (bitsToNat (fun r => tr 0 (by decide) (finProdFinEquiv (r, s)))) e) z = g e)
        · rw [if_pos hcm]
          refine Finset.sum_congr rfl fun pay _ => ?_
          refine if_congr ⟨fun h => h.2.2.2, fun hp => ⟨htr, hcm.1, hcm.2, hp⟩⟩ rfl rfl
        · rw [if_neg hcm]
          exact Finset.sum_eq_zero fun pay _ => if_neg (by tauto)
    · intro tr _ hne; by_contra htr
      apply hne; exact Finset.sum_eq_zero fun pay _ => if_neg (by tauto)
  rw [hsum_tr]
  -- Reindex valid `tr0` to `σ : Fin z → Fin D.numSig`
  let trEquiv : (Fin (D.r_tree * z) → Bool) ≃ (Fin z → Fin (2 ^ D.r_tree)) :=
    { toFun := fun tr0 t => ⟨bitsToNat (fun r : Fin D.r_tree => tr0 (finProdFinEquiv (r, t))), bitsToNat_lt _⟩
      invFun := fun f i => natToBits D.r_tree (f (finProdFinEquiv.symm i).2).1 (finProdFinEquiv.symm i).1
      left_inv := fun tr0 => by
        funext i
        have h1 := congrFun (natToBits_bitsToNat (fun r : Fin D.r_tree => tr0 (finProdFinEquiv (r, (finProdFinEquiv.symm i).2))))
          (finProdFinEquiv.symm i).1
        rwa [finProdFinEquiv.apply_symm_apply i] at h1
      right_inv := fun f => by
        funext t; apply Fin.ext; dsimp only
        have h1 : (fun r : Fin D.r_tree => natToBits D.r_tree (f (finProdFinEquiv.symm (finProdFinEquiv (r, t))).2).1
            (finProdFinEquiv.symm (finProdFinEquiv (r, t))).1) = natToBits D.r_tree (f t).1 := by
          funext r; simp
        rw [h1, bitsToNat_natToBits (f t).2] }
  rw [← trEquiv.symm.sum_comp]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin z → Fin (2 ^ D.r_tree) => ∀ t : Fin z, (f t).1 < D.numSig)]
  · refine Finset.sum_bij (fun f hf => fun t => ⟨(f t).1, (Finset.mem_filter.mp hf).2 t⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f1 _ f2 _ heq
      funext t
      have hv : (f1 t).1 = (f2 t).1 := @congrArg (Fin D.numSig) ℕ _ _ Fin.val (congrFun heq t)
      exact Fin.ext hv
    · intro σ _
      exact ⟨fun t => ⟨(σ t).1, lt_of_lt_of_le (σ t).2 D.hnumSig_le⟩, by simp, funext fun t => Fin.ext rfl⟩
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let σ : Fin z → Fin D.numSig := fun t => ⟨(f t).1, hf t⟩
      have hcode : ∀ t : Fin z,
          bitsToNat (fun r : Fin D.r_tree => trEquiv.symm f (finProdFinEquiv (r, t))) = (σ t).1 :=
        fun t => congrArg Fin.val (congrFun (trEquiv.apply_symm_apply f) t)
      have hwcode : ∀ s e, wCode D (bitsToNat (fun r : Fin D.r_tree => trEquiv.symm f (finProdFinEquiv (r, s)))) e =
          D.w (σ s) e := by
        intro s e; rw [hcode s]; simp only [wCode, σ, dif_pos (hf s)]
      simp_rw [hwcode, hcode]
      have hlt_all : ∀ t : Fin z, (σ t).1 < D.numSig := fun t => (σ t).2
      rw [if_congr ⟨fun h => h.2, fun h => ⟨hlt_all, h⟩⟩ rfl rfl]
      split_ifs with hmean
      · have hU_le : ∀ e : Fin 8, (∑ s : Fin z, D.w (σ s) e) ≤ g e * z := by
          intro e; rw [← hmean e]; exact le_ceilDiv_mul _ z hz
        let ePay : ((e : Fin 8) → (t : Fin z) → Fin (D.w (σ t) e) → Bool) ≃
            ((e : Fin 8) → { p : Fin (g e * z) → Bool // ∀ idx : Fin (g e * z),
              (∑ s : Fin z, D.w (σ s) e) ≤ idx.1 → p idx = false }) :=
          Equiv.piCongrRight fun e => packIntervalEquiv (fun t => D.w (σ t) e) (hU_le e)
        rw [← Finset.sum_filter_of_ne (p := fun pay : (e : Fin 8) → Fin (g e * z) → Bool =>
          ∀ e idx, (∑ s : Fin z, D.w (σ s) e) ≤ idx.1 → pay e idx = false)]
        · symm
          refine Finset.sum_bij (fun wire _ e => (ePay wire e).1) ?_ ?_ ?_ ?_
          · intro wire _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro e idx hge; exact (ePay wire e).2 idx hge
          · intro w1 _ w2 _ heq
            apply ePay.injective; funext e; apply Subtype.ext; exact congrFun heq e
          · intro pay hpay
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpay
            refine ⟨ePay.symm (fun e => ⟨pay e, hpay e⟩), Finset.mem_univ _, ?_⟩
            funext e; exact congrArg Subtype.val (congrFun (ePay.apply_symm_apply _) e)
          · intro wire _
            rw [if_pos (fun e idx hge => (ePay wire e).2 idx hge), Finset.prod_comm]
            refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun t _ => ?_
            have hsp : singleAPad D (σ t).1 v (blockExt D z xA xB xC xD t v) =
                D.singleA (σ t) v (blockExt D z xA xB xC xD t v) := by
              funext wp; simp [singleAPad]
            rw [hsp]
            apply D.hA_indep
            intro e he j hj
            have hoff : prefSum (fun s => D.w (σ s) e) t + j.1 < g e * z :=
              lt_of_lt_of_le (prefSum_add_lt (fun s => D.w (σ s) e) t ⟨j.1, hj⟩) (hU_le e)
            have hoff' : (∑ s : Fin z, if s.1 < t.1 then D.w (σ s) e else 0) + j.1 < g e * z := hoff
            dsimp only
            rw [dif_pos hj, dif_pos he, dif_pos hoff']
            have hinv := congrFun (congrFun ((packIntervalEquiv (fun s => D.w (σ s) e) (hU_le e)).left_inv (wire e)) t) ⟨j.1, hj⟩
            exact hinv.symm
        · intro pay _ hne; by_contra hp; rw [if_neg hp] at hne; exact hne rfl
      · rfl
  · intro f _ hne
    by_contra hf
    have hbad : ¬ (∀ t : Fin z, bitsToNat (fun r : Fin D.r_tree => trEquiv.symm f (finProdFinEquiv (r, t))) < D.numSig) := by
      intro hall; apply hf; intro t
      have h1 : bitsToNat (fun r : Fin D.r_tree => trEquiv.symm f (finProdFinEquiv (r, t))) = (f t).1 :=
        congrArg Fin.val (congrFun (trEquiv.apply_symm_apply f) t)
      rw [← h1]; exact hall t
    rw [if_neg (by tauto)] at hne; exact hne rfl

/-- Exact contraction identity for `locTab` at any replication factor `z ≥ 1`. -/
private lemma locTab_contract_eq {k : Type} [Field k] (D : SingleCopyData k)
    (z : ℕ) (hz : 1 ≤ z) (xA xB xC xD : Fin (D.b_star * z) → Bool) :
    (∑ γ : Fin (numGad D),
      ∑ wireBits : (e : Fin 8) → Fin (gadBundles D γ e * z) → Bool,
        ∏ v : Fin 6, locTab D z γ v (mkSiteInp D z γ xA xB xC xD wireBits v)) =
      if xA = xB ∧ xC = xD then (1 : k) else 0 := by
  simp_rw [locTab_sum_gamma D z hz xA xB xC xD]
  rw [Finset.sum_comm]
  have hsum_sigma : ∀ σ : Fin z → Fin D.numSig,
      (∑ γ : Fin (numGad D),
        if (∀ e : Fin 8, ceilDiv (∑ s : Fin z, D.w (σ s) e) z = (eGad D γ).1 e) then
          ∑ wire : (e : Fin 8) → (t : Fin z) → Fin (D.w (σ t) e) → Bool,
            ∏ t : Fin z, ∏ v : Fin 6,
              D.singleA (σ t) v (blockExt D z xA xB xC xD t v) fun e j =>
                if h : j.1 < D.w (σ t) e then wire e t ⟨j.1, h⟩ else false
        else 0) =
      ∑ wire : (e : Fin 8) → (t : Fin z) → Fin (D.w (σ t) e) → Bool,
        ∏ t : Fin z, ∏ v : Fin 6,
          D.singleA (σ t) v (blockExt D z xA xB xC xD t v) fun e j =>
            if h : j.1 < D.w (σ t) e then wire e t ⟨j.1, h⟩ else false := by
    intro σ
    let g_sig : Fin 8 → ℕ := fun e => ceilDiv (∑ s : Fin z, D.w (σ s) e) z
    have hg_sum : ∑ e : Fin 8, g_sig e ≤ D.W_max + 8 := by
      have hmul : (∑ e : Fin 8, g_sig e) * z ≤ (D.W_max + 8) * z := by
        rw [Finset.sum_mul]
        calc ∑ e : Fin 8, g_sig e * z
            ≤ ∑ e : Fin 8, ((∑ s : Fin z, D.w (σ s) e) + z) := by
              refine Finset.sum_le_sum fun e _ => ?_
              dsimp only [g_sig]
              have := ceilDiv_mul_lt (∑ s : Fin z, D.w (σ s) e) z
              omega
          _ = (∑ e : Fin 8, ∑ s : Fin z, D.w (σ s) e) + 8 * z := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp
          _ = (∑ s : Fin z, ∑ e : Fin 8, D.w (σ s) e) + 8 * z := by rw [Finset.sum_comm]
          _ = D.W_max * z + 8 * z := by
              simp_rw [D.hw_sum]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ = (D.W_max + 8) * z := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    let γ₀ : Fin (numGad D) := (eGad D).symm ⟨g_sig, hg_sum⟩
    rw [Finset.sum_eq_single γ₀]
    · rw [if_pos]
      intro e
      have := congrArg Subtype.val ((eGad D).apply_symm_apply ⟨g_sig, hg_sum⟩)
      exact (congrFun this e).symm
    · intro γ _ hne
      rw [if_neg]
      intro hall; apply hne
      apply (eGad D).injective
      rw [(eGad D).apply_symm_apply]
      apply Subtype.ext; funext e; exact (hall e).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum_sigma]
  have hfactor : (∑ σ : Fin z → Fin D.numSig,
      ∑ wire : (e : Fin 8) → (t : Fin z) → Fin (D.w (σ t) e) → Bool,
        ∏ t : Fin z, ∏ v : Fin 6,
          D.singleA (σ t) v (blockExt D z xA xB xC xD t v) fun e j =>
            if h : j.1 < D.w (σ t) e then wire e t ⟨j.1, h⟩ else false) =
      ∏ t : Fin z,
        ∑ σt : Fin D.numSig,
          ∑ wiret : (e : Fin 8) → Fin (D.w σt e) → Bool,
            ∏ v : Fin 6,
              D.singleA σt v (blockExt D z xA xB xC xD t v) fun e j =>
                if h : j.1 < D.w σt e then wiret e ⟨j.1, h⟩ else false := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (Equiv.piComm _) _ _ (fun _ => rfl)
  rw [hfactor]
  have hsingle : ∀ t : Fin z,
      (∑ σt : Fin D.numSig,
        ∑ wiret : (e : Fin 8) → Fin (D.w σt e) → Bool,
          ∏ v : Fin 6,
            D.singleA σt v (blockExt D z xA xB xC xD t v) fun e j =>
              if h : j.1 < D.w σt e then wiret e ⟨j.1, h⟩ else false) =
      if (fun i : Fin D.b_star => xA (finProdFinEquiv (i, t))) =
         (fun i : Fin D.b_star => xB (finProdFinEquiv (i, t))) ∧
         (fun i : Fin D.b_star => xC (finProdFinEquiv (i, t))) =
         (fun i : Fin D.b_star => xD (finProdFinEquiv (i, t))) then (1 : k) else 0 := by
    intro t
    have hid := D.hA_id (fun i => xA (finProdFinEquiv (i, t))) (fun i => xB (finProdFinEquiv (i, t)))
      (fun i => xC (finProdFinEquiv (i, t))) (fun i => xD (finProdFinEquiv (i, t)))
    rw [← hid]
    refine Finset.sum_congr rfl fun σt _ => Finset.sum_congr rfl fun wiret _ =>
      Finset.prod_congr rfl fun v _ => ?_
    apply congrArg (fun x => D.singleA σt v x (fun e j =>
      if h : j.1 < D.w σt e then wiret e ⟨j.1, h⟩ else false))
    funext i
    fin_cases v <;> dsimp <;> simp [blockExt]
  simp_rw [hsingle]
  rw [prod_ite_one_zero]
  refine if_congr ?_ rfl rfl
  constructor
  · intro hall
    constructor
    · funext idx
      have h := congrFun (hall (finProdFinEquiv.symm idx).2).1 (finProdFinEquiv.symm idx).1
      rwa [finProdFinEquiv.apply_symm_apply idx] at h
    · funext idx
      have h := congrFun (hall (finProdFinEquiv.symm idx).2).2 (finProdFinEquiv.symm idx).1
      rwa [finProdFinEquiv.apply_symm_apply idx] at h
  · rintro ⟨rfl, rfl⟩ t; exact ⟨rfl, rfl⟩

/-! ## Section 4: Trivalent network compiler (`AbstractNet`, `SimpleModNet`, and `DetCirc`) -/

/-- A tensor network indexed by arbitrary finite vertex and internal-edge types. -/
private structure AbstractNet (K : Type) [Field K] (nExt : ℕ) where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  deg : V → ℕ
  wire : ∀ v : V, Fin (deg v) → E ⊕ Fin nExt
  int_deg_le_two : ∀ e : E,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e).card ≤ 2
  ext_deg_le_one : ∀ b : Fin nExt,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inr b).card ≤ 1
  table : ∀ v : V, (Fin (deg v) → Bool) → K

attribute [instance] AbstractNet.fV AbstractNet.fE AbstractNet.dV AbstractNet.dE

private def AbstractNet.eval {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) (x : Fin nExt → Bool) : K :=
  ∑ assign : A.E → Bool, ∏ v : A.V, A.table v (fun p => Sum.elim assign x (A.wire v p))

private lemma AbstractNet.toTensorNet_exists {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) (htriv : ∀ v : A.V, A.deg v ≤ 3) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      N.eval = A.eval ∧
      N.size = Fintype.card A.V + Fintype.card A.E + nExt := by
  let eV : A.V ≃ Fin (Fintype.card A.V) := Fintype.equivFin A.V
  let eE : A.E ≃ Fin (Fintype.card A.E) := Fintype.equivFin A.E
  let eVP : (Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v))) ≃
      (Σ v : A.V, Fin (A.deg v)) :=
    { toFun := fun ⟨v, p⟩ => ⟨eV.symm v, p⟩
      invFun := fun ⟨v, p⟩ => ⟨eV v, Fin.cast (congrArg A.deg (eV.symm_apply_apply v).symm) p⟩
      left_inv := fun ⟨v, p⟩ =>
        Sigma.ext (eV.apply_symm_apply v)
          ((Fin.heq_ext_iff (congrArg (fun u => A.deg (eV.symm u)) (eV.apply_symm_apply v))).mpr rfl)
      right_inv := fun ⟨v, p⟩ =>
        Sigma.ext (eV.symm_apply_apply v)
          ((Fin.heq_ext_iff (congrArg A.deg (eV.symm_apply_apply v))).mpr rfl) }
  let N : TensorNet K nExt :=
    { numVerts := Fintype.card A.V
      numIntEdges := Fintype.card A.E
      deg := fun v => A.deg (eV.symm v)
      wire := fun v p => Sum.map eE id (A.wire (eV.symm v) p)
      int_deg_le_two := fun e => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inl e).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inl (eE.symm e)).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ ?_ ?_
          · intro ⟨v, p⟩ hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            cases hw : A.wire (eV.symm v) p with
            | inl e' => rw [hw] at hvp; simp only [Sum.map_inl, Sum.inl.injEq] at hvp; simp [← hvp]
            | inr b => rw [hw] at hvp; simp at hvp
          · intro a _ b _ h; exact eVP.injective h
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 :=
              congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) (eVP.apply_symm_apply vp)
            rw [hrew, hvp]; simp
        rw [hcard]; exact A.int_deg_le_two (eE.symm e)
      ext_deg_le_one := fun b => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inr b).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inr b).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ ?_ ?_
          · intro ⟨v, p⟩ hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            cases hw : A.wire (eV.symm v) p with
            | inl e' => rw [hw] at hvp; simp at hvp
            | inr b' => rw [hw] at hvp; simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hvp; simp [hvp]
          · intro a _ b _ h; exact eVP.injective h
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 :=
              congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) (eVP.apply_symm_apply vp)
            rw [hrew, hvp]; simp
        rw [hcard]; exact A.ext_deg_le_one b
      table := fun v => A.table (eV.symm v) }
  refine ⟨N, fun v => htriv (eV.symm v), ?_, rfl⟩
  funext x
  simp only [TensorNet.eval, AbstractNet.eval, N]
  let eAssign : (Fin (Fintype.card A.E) → Bool) ≃ (A.E → Bool) :=
    Equiv.arrowCongr eE.symm (Equiv.refl Bool)
  rw [← eAssign.sum_comp]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [← eV.symm.prod_comp]
  refine Finset.prod_congr rfl fun v _ => ?_
  congr 1; funext p
  cases hw : A.wire (eV.symm v) p with
  | inl e' => simp [eAssign]
  | inr b => simp

/-- Helper reading the port value of equality-spider vertex `j : Fin d` at port `c`. -/
private def spiderVal {d : ℕ} (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool)
    (j : Fin d) (c : Fin (if j.1 + 1 < d then 3 else 2)) : Bool :=
  if h0 : c.1 = 0 then
    if h : j.1 = 0 then val else chain ⟨j.1 - 1, by omega⟩
  else if h1 : c.1 = 1 then out j
  else chain ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩

private lemma spider_chain_prod {K : Type} [Field K] {d : ℕ}
    (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool) :
    (∏ j : Fin d,
      (if ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
        spiderVal val out chain j a = spiderVal val out chain j b then (1 : K) else 0)) =
    if (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val) then 1 else 0 := by
  by_cases hall : (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val)
  · rw [if_pos hall]
    refine Finset.prod_eq_one fun j _ => if_pos fun a b => ?_
    have hval : ∀ c : Fin (if j.1 + 1 < d then 3 else 2), spiderVal val out chain j c = val := by
      intro c; unfold spiderVal
      by_cases h0 : c.1 = 0
      · simp only [h0, ↓reduceDIte]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceDIte]; exact hall.2 ⟨j.1 - 1, by omega⟩
      · by_cases h1 : c.1 = 1
        · simp only [h1, ↓reduceDIte]; exact hall.1 j
        · simp only [h0, h1, ↓reduceDIte]; exact hall.2 ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩
    rw [hval a, hval b]
  · rw [if_neg hall]
    by_contra hne
    have h1 : ∀ j : Fin d, ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
        spiderVal val out chain j a = spiderVal val out chain j b := by
      intro j; by_contra hj; exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj))
    have hind : ∀ n (hn : n < d),
        out ⟨n, hn⟩ = val ∧ (∀ hlt : n + 1 < d, chain ⟨n, by omega⟩ = val) := by
      intro n; induction n with
      | zero =>
        intro hn
        have h01 := h1 ⟨0, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, one_ne_zero] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨0, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        exact h02.symm
      | succ n ih =>
        intro hn
        have hprev := (ih (by omega)).2 hn
        have h01 := h1 ⟨n + 1, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at h01
        rw [hprev] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨n + 1, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        rw [hprev] at h02; exact h02.symm
    exact hall ⟨fun j => (hind j.1 j.2).1, fun k => (hind k.1 (by omega)).2 (by omega)⟩

/-- A modular network of degree-`≤ 3` vertices sharing Boolean variables with arbitrary fan-out. -/
private structure SimpleModNet (K : Type) [Field K] (nExt : ℕ)
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod] [DecidableEq IntVar] [DecidableEq Mod] where
  deg : Mod → ℕ
  triv : ∀ i : Mod, deg i ≤ 3
  wire : ∀ i : Mod, Fin (deg i) → IntVar ⊕ Fin nExt
  table : ∀ i : Mod, (Fin (deg i) → Bool) → K

private def SimpleModNet.eval {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod] [DecidableEq IntVar] [DecidableEq Mod]
    (M : SimpleModNet K nExt IntVar Mod) (x : Fin nExt → Bool) : K :=
  ∑ assign : IntVar → Bool, ∏ i : Mod, M.table i (fun p => Sum.elim assign x (M.wire i p))

/-- Compile any `SimpleModNet` into a trivalent `TensorNet` via equality-spider chains. -/
private lemma SimpleModNet.compile_exists {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod] [DecidableEq IntVar] [DecidableEq Mod]
    (M : SimpleModNet K nExt IntVar Mod) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      N.eval = M.eval ∧
      N.size ≤ 10 * Fintype.card Mod + Fintype.card IntVar + nExt := by
  let Port := Σ i : Mod, Fin (M.deg i)
  let Var := IntVar ⊕ Fin nExt
  let tgt : Port → Var := fun ip => M.wire ip.1 ip.2
  let fiber (w : Var) := { ip : Port // tgt ip = w }
  let d (w : Var) : ℕ := Fintype.card (fiber w)
  let eFiber (w : Var) : fiber w ≃ Fin (d w) := Fintype.equivFin (fiber w)
  let V := Mod ⊕ (Σ w : Var, Fin (d w))
  let E := Port ⊕ IntVar ⊕ (Σ w : Var, Fin (d w - 1))
  let degV : V → ℕ
    | Sum.inl i => M.deg i
    | Sum.inr ⟨w, j⟩ => if j.1 + 1 < d w then 3 else 2
  let wireV : ∀ v : V, Fin (degV v) → E ⊕ Fin nExt
    | Sum.inl i, p => Sum.inl (Sum.inl ⟨i, p⟩)
    | Sum.inr ⟨w, j⟩, q =>
      if hq0 : q.1 = 0 then
        if h : j.1 = 0 then
          match w with
          | Sum.inl iv => Sum.inl (Sum.inr (Sum.inl iv))
          | Sum.inr b => Sum.inr b
        else Sum.inl (Sum.inr (Sum.inr ⟨w, ⟨j.1 - 1, by omega⟩⟩))
      else if hq1 : q.1 = 1 then
        Sum.inl (Sum.inl ((eFiber w).symm j).1)
      else
        Sum.inl (Sum.inr (Sum.inr ⟨w, ⟨j.1, by
          have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
          dsimp [degV] at hq2; split_ifs at hq2 <;> omega⟩⟩))
  let tableV : ∀ v : V, (Fin (degV v) → Bool) → K
    | Sum.inl i, f => M.table i f
    | Sum.inr ⟨_, _⟩, f => if ∀ a b, f a = f b then 1 else 0
  have hint : ∀ e : E,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    rintro (⟨i₀, p₀⟩ | iv₀ | ⟨w₀, k₀⟩)
    · let w₀ : Var := tgt ⟨i₀, p₀⟩
      let j₀ : Fin (d w₀) := eFiber w₀ ⟨⟨i₀, p₀⟩, rfl⟩
      let vp1 : Σ v : V, Fin (degV v) := ⟨Sum.inl i₀, p₀⟩
      let vp2 : Σ v : V, Fin (degV v) := ⟨Sum.inr ⟨w₀, j₀⟩, ⟨1, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
          wireV vp.1 vp.2 = Sum.inl (Sum.inl ⟨i₀, p₀⟩)) ⊆ {vp1, vp2} := by
        intro ⟨v, q⟩ hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with i | ⟨w, j⟩
        · dsimp [wireV] at hv
          injection hv with h1; injection h1 with h2
          rcases Sigma.mk.inj_iff.mp h2 with ⟨rfl, hp⟩
          cases eq_of_heq hp
          exact Finset.mem_insert_self vp1 _
        · dsimp [wireV] at hv
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hv
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hv; cases w <;> simp at hv
            · simp only [hj0, ↓reduceDIte] at hv; simp at hv
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hv
              injection hv with h1; injection h1 with hEq
              have hw : w = w₀ := by have h2 := ((eFiber w).symm j).2; rw [hEq] at h2; exact h2.symm
              subst hw
              have hj : j = j₀ := by
                apply (eFiber w₀).symm.injective
                exact Subtype.ext (hEq.trans (congrArg Subtype.val ((eFiber w₀).symm_apply_apply ⟨⟨i₀, p₀⟩, rfl⟩).symm))
              have hsp : (⟨Sum.inr ⟨w₀, j⟩, q⟩ : Σ v : V, Fin (degV v)) = vp2 := by
                refine Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj))) ?_
                exact (Fin.heq_ext_iff (congrArg (fun u => degV (Sum.inr ⟨w₀, u⟩)) hj)).mpr hq1
              rw [hsp]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self vp2)
            · rw [dif_neg hq0, dif_neg hq1] at hv; simp [E] at hv
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · by_cases hd : 0 < d (Sum.inl iv₀)
      · let sp : Σ v : V, Fin (degV v) :=
          ⟨Sum.inr ⟨Sum.inl iv₀, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
        have hsub : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (Sum.inr (Sum.inl iv₀))) ⊆ {sp} := by
          intro ⟨v, q⟩ hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases v with i | ⟨w, j⟩
          · dsimp [wireV] at hv; simp [E] at hv
          · dsimp [wireV] at hv
            by_cases hq0 : q.1 = 0
            · rw [dif_pos hq0] at hv
              by_cases hj0 : j.1 = 0
              · rw [dif_pos hj0] at hv
                cases w with
                | inl iv =>
                  injection hv with h1; injection h1 with h2; injection h2 with h3; subst h3
                  have hj : j = ⟨0, hd⟩ := Fin.ext hj0
                  have hsp : (⟨Sum.inr ⟨Sum.inl iv, j⟩, q⟩ : Σ v : V, Fin (degV v)) = sp := by
                    refine Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj))) ?_
                    exact (Fin.heq_ext_iff (congrArg (fun u => degV (Sum.inr ⟨Sum.inl iv, u⟩)) hj)).mpr hq0
                  rw [hsp]
                  exact Finset.mem_singleton_self sp
                | inr b => simp [E] at hv
              · rw [dif_neg hj0] at hv; simp [E] at hv
            · by_cases hq1 : q.1 = 1
              · rw [dif_neg hq0, dif_pos hq1] at hv; simp [E] at hv
              · rw [dif_neg hq0, dif_neg hq1] at hv; simp [E] at hv
        calc (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
              wireV vp.1 vp.2 = Sum.inl (Sum.inr (Sum.inl iv₀))).card
            ≤ ({sp} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 2 := by simp
      · have hempty : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (Sum.inr (Sum.inl iv₀))) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨v, q⟩ _ hv
          rcases v with i | ⟨w, j⟩
          · dsimp [wireV] at hv; simp [E] at hv
          · dsimp [wireV] at hv
            by_cases hq0 : q.1 = 0
            · rw [dif_pos hq0] at hv
              by_cases hj0 : j.1 = 0
              · rw [dif_pos hj0] at hv
                cases w with
                | inl iv => injection hv with h1; injection h1 with h2; injection h2 with h3; subst h3; have := j.2; omega
                | inr b => simp [E] at hv
              · rw [dif_neg hj0] at hv; simp [E] at hv
            · by_cases hq1 : q.1 = 1
              · rw [dif_neg hq0, dif_pos hq1] at hv; simp [E] at hv
              · rw [dif_neg hq0, dif_neg hq1] at hv; simp [E] at hv
        rw [hempty]; simp
    · have hk1 : k₀.1 + 1 < d w₀ := by omega
      let sp1 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1, by omega⟩⟩, ⟨2, by dsimp [degV]; rw [if_pos hk1]; omega⟩⟩
      let sp2 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1 + 1, hk1⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
          wireV vp.1 vp.2 = Sum.inl (Sum.inr (Sum.inr ⟨w₀, k₀⟩))) ⊆ {sp1, sp2} := by
        intro ⟨v, q⟩ hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with i | ⟨w, j⟩
        · dsimp [wireV] at hv; simp [E] at hv
        · dsimp [wireV] at hv
          by_cases hq0 : q.1 = 0
          · rw [dif_pos hq0] at hv
            by_cases hj0 : j.1 = 0
            · rw [dif_pos hj0] at hv; rcases w with iv | b <;> simp [E] at hv
            · rw [dif_neg hj0] at hv
              injection hv with h1; injection h1 with h2; injection h2 with h3
              rcases Sigma.mk.inj_iff.mp h3 with ⟨rfl, hk⟩
              have hval : j.1 - 1 = k₀.1 := by simpa using congrArg Fin.val (eq_of_heq hk)
              have hj : j = ⟨k₀.1 + 1, hk1⟩ := Fin.ext (by dsimp; omega)
              have hsp : (⟨Sum.inr ⟨w, j⟩, q⟩ : Σ v : V, Fin (degV v)) = sp2 := by
                refine Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj))) ?_
                exact (Fin.heq_ext_iff (congrArg (fun u => degV (Sum.inr ⟨w, u⟩)) hj)).mpr hq0
              rw [hsp]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self sp2)
          · by_cases hq1 : q.1 = 1
            · rw [dif_neg hq0, dif_pos hq1] at hv; simp [E] at hv
            · rw [dif_neg hq0, dif_neg hq1] at hv
              have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
              dsimp [degV] at hq2
              have hqeq : q.1 = 2 := by split_ifs at hq2 <;> omega
              injection hv with h1; injection h1 with h2; injection h2 with h3
              rcases Sigma.mk.inj_iff.mp h3 with ⟨rfl, hk⟩
              have hval : j.1 = k₀.1 := by simpa using congrArg Fin.val (eq_of_heq hk)
              have hj : j = ⟨k₀.1, by omega⟩ := Fin.ext hval
              have hsp : (⟨Sum.inr ⟨w, j⟩, q⟩ : Σ v : V, Fin (degV v)) = sp1 := by
                refine Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj))) ?_
                exact (Fin.heq_ext_iff (congrArg (fun u => degV (Sum.inr ⟨w, u⟩)) hj)).mpr hqeq
              rw [hsp]
              exact Finset.mem_insert_self sp1 {sp2}
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hext : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    by_cases hd : 0 < d (Sum.inr b)
    · let sp : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨Sum.inr b, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
          wireV vp.1 vp.2 = Sum.inr b) ⊆ {sp} := by
        intro ⟨v, q⟩ hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with i | ⟨w, j⟩
        · dsimp [wireV] at hv; simp at hv
        · dsimp [wireV] at hv
          by_cases hq0 : q.1 = 0
          · rw [dif_pos hq0] at hv
            by_cases hj0 : j.1 = 0
            · rw [dif_pos hj0] at hv
              cases w with
              | inl iv => simp at hv
              | inr b' =>
                injection hv with hb; subst hb
                have hj : j = ⟨0, hd⟩ := Fin.ext hj0
                have hsp : (⟨Sum.inr ⟨Sum.inr b', j⟩, q⟩ : Σ v : V, Fin (degV v)) = sp := by
                  refine Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj))) ?_
                  exact (Fin.heq_ext_iff (congrArg (fun u => degV (Sum.inr ⟨Sum.inr b', u⟩)) hj)).mpr hq0
                rw [hsp]
                exact Finset.mem_singleton_self sp
            · rw [dif_neg hj0] at hv; simp at hv
          · by_cases hq1 : q.1 = 1
            · rw [dif_neg hq0, dif_pos hq1] at hv; simp at hv
            · rw [dif_neg hq0, dif_neg hq1] at hv; simp at hv
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hempty : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
          wireV vp.1 vp.2 = Sum.inr b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨v, q⟩ _ hv
        rcases v with i | ⟨w, j⟩
        · dsimp [wireV] at hv; simp at hv
        · dsimp [wireV] at hv
          by_cases hq0 : q.1 = 0
          · rw [dif_pos hq0] at hv
            by_cases hj0 : j.1 = 0
            · rw [dif_pos hj0] at hv
              cases w with
              | inl iv => simp at hv
              | inr b' => injection hv with hb; subst hb; have := j.2; omega
            · rw [dif_neg hj0] at hv; simp at hv
          · by_cases hq1 : q.1 = 1
            · rw [dif_neg hq0, dif_pos hq1] at hv; simp at hv
            · rw [dif_neg hq0, dif_neg hq1] at hv; simp at hv
      rw [hempty]; simp
  let A : AbstractNet K nExt :=
    { V := V, E := E, deg := degV, wire := wireV,
      int_deg_le_two := hint, ext_deg_le_one := hext, table := tableV }
  have htriv : ∀ v : A.V, A.deg v ≤ 3 := by
    rintro (i | ⟨w, j⟩)
    · exact M.triv i
    · dsimp [A, degV]; split_ifs <;> omega
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := A.toTensorNet_exists htriv
  refine ⟨N, hNtriv, ?_, ?_⟩
  · rw [hNeval]; funext x
    simp only [AbstractNet.eval, SimpleModNet.eval, A]
    let eAssign : (E → Bool) ≃
        (IntVar → Bool) × ((Port → Bool) × ((w : Var) → Fin (d w - 1) → Bool)) :=
      { toFun := fun f => (fun iv => f (Sum.inr (Sum.inl iv)),
          (fun ip => f (Sum.inl ip), fun w k => f (Sum.inr (Sum.inr ⟨w, k⟩))))
        invFun := fun ⟨fRoot, fOut, fChain⟩ e => match e with
          | Sum.inl ip => fOut ip
          | Sum.inr (Sum.inl iv) => fRoot iv
          | Sum.inr (Sum.inr ⟨w, k⟩) => fChain w k
        left_inv := fun f => by funext e; rcases e with ip | iv | ⟨w, k⟩ <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← eAssign.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun assignRoot _ => ?_
    let val : Var → Bool := Sum.elim assignRoot x
    have hfact : ∀ p : (Port → Bool) × ((w : Var) → Fin (d w - 1) → Bool),
        (∏ v : V, tableV v (fun q => Sum.elim (eAssign.symm (assignRoot, p)) x (wireV v q))) =
        if p = (fun ip => val (tgt ip), fun w _ => val w) then
          ∏ i : Mod, M.table i (fun q => val (M.wire i q))
        else 0 := by
      intro ⟨assignOut, assignChain⟩
      rw [Fintype.prod_sum_type, Fintype.prod_sigma]
      have hsp : ∀ w : Var,
          (∏ j : Fin (d w), tableV (Sum.inr ⟨w, j⟩)
            (fun q => Sum.elim (eAssign.symm (assignRoot, (assignOut, assignChain))) x
              (wireV (Sum.inr ⟨w, j⟩) q))) =
          if (∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
             (∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0 := by
        intro w
        rw [← spider_chain_prod (K := K) (val w) (fun j => assignOut ((eFiber w).symm j).1) (assignChain w)]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [tableV]
        have harg : ∀ c : Fin (degV (Sum.inr ⟨w, j⟩)),
            Sum.elim (eAssign.symm (assignRoot, (assignOut, assignChain))) x (wireV (Sum.inr ⟨w, j⟩) c) =
            spiderVal (val w) (fun j => assignOut ((eFiber w).symm j).1) (assignChain w) j c := by
          intro c; dsimp only [wireV, spiderVal]
          by_cases h0 : c.1 = 0
          · simp only [h0, ↓reduceDIte]
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte]; cases w <;> rfl
            · simp only [hj0, ↓reduceDIte]; rfl
          · by_cases h1 : c.1 = 1
            · simp only [h1, ↓reduceDIte]; rfl
            · simp only [h0, h1, ↓reduceDIte]; rfl
        simp_rw [harg]; rfl
      simp_rw [hsp, prod_ite_one_zero]
      have hiff : (∀ w : Var, (∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
          (∀ k : Fin (d w - 1), assignChain w k = val w)) ↔
          (assignOut, assignChain) = (fun ip => val (tgt ip), fun w _ => val w) := by
        constructor
        · intro hall
          apply Prod.ext
          · funext ip
            have h1 := (hall (tgt ip)).1 (eFiber (tgt ip) ⟨ip, rfl⟩)
            simpa using h1
          · funext w k; exact (hall w).2 k
        · intro heq; cases heq; intro w
          refine ⟨fun j => ?_, fun _ => rfl⟩
          exact congrArg val ((eFiber w).symm j).2
      rw [if_congr hiff rfl rfl]
      split_ifs with heq
      · cases heq; rw [mul_one]; rfl
      · rw [mul_zero]
    simp_rw [hfact]
    rw [Finset.sum_ite_eq' Finset.univ]
    simp [val]
  · -- Size bound: |V| + |E| + nExt ≤ 10 * |Mod| + |IntVar| + nExt
    have hPort_eq : (∑ w : Var, d w) = Fintype.card Port := by
      have hbij : (Σ w : Var, fiber w) ≃ Port :=
        { toFun := fun ⟨_, ip⟩ => ip.1
          invFun := fun ip => ⟨tgt ip, ⟨ip, rfl⟩⟩
          left_inv := fun ⟨w, ⟨ip, h⟩⟩ => by subst h; rfl
          right_inv := fun _ => rfl }
      simpa [d, Fintype.card_sigma] using Fintype.card_congr hbij
    have hPort_le : Fintype.card Port ≤ 3 * Fintype.card Mod := by
      simp only [Port, Fintype.card_sigma, Fintype.card_fin]
      calc ∑ i : Mod, M.deg i ≤ ∑ _ : Mod, 3 := Finset.sum_le_sum fun i _ => M.triv i
        _ = 3 * Fintype.card Mod := by simp [mul_comm]
    have hChain_le : (∑ w : Var, (d w - 1)) ≤ Fintype.card Port := by
      rw [← hPort_eq]; exact Finset.sum_le_sum fun w _ => Nat.sub_le _ _
    have hV_card : Fintype.card V = Fintype.card Mod + Fintype.card Port := by
      simp [V, Fintype.card_sum, Fintype.card_sigma, hPort_eq]
    have hE_card : Fintype.card E ≤ 2 * Fintype.card Port + Fintype.card IntVar := by
      simp only [E, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      omega
    dsimp only [A] at hNsize
    rw [hNsize, hV_card]
    omega

/-- Deterministic fan-in-`≤ 2` Boolean gate in a `DetCirc`. -/
private inductive Gate : Type
  | const (b : Bool)
  | unary (op : Bool → Bool) (a : ℕ)
  | binary (op : Bool → Bool → Bool) (a b : ℕ)

/-- Degree-`≤ 3` `K`-weight table attached to existing circuit wires. -/
private structure Weight (K : Type) : Type where
  deg : ℕ
  deg_le : deg ≤ 3
  wires : Fin deg → ℕ
  tab : (Fin deg → Bool) → K

private def evalGate (env : ℕ → Bool) : Gate → Bool
  | .const b => b
  | .unary op a => op (env a)
  | .binary op a b => op (env a) (env b)

private def gateValid (bound : ℕ) : Gate → Prop
  | .const _ => True
  | .unary _ a => a < bound
  | .binary _ a b => a < bound ∧ b < bound

private def gatesValid (nExt : ℕ) : List Gate → Prop
  | [] => True
  | g :: gs => gateValid (nExt + gs.length) g ∧ gatesValid nExt gs

/-- Evaluate wire `k : ℕ` of a snoc-list of gates on external input `x : Fin nExt → Bool`. -/
private def evalGates {nExt : ℕ} (x : Fin nExt → Bool) : List Gate → ℕ → Bool
  | [], k => if h : k < nExt then x ⟨k, h⟩ else false
  | g :: gs, k =>
    if k = nExt + gs.length then evalGate (evalGates x gs) g
    else evalGates x gs k

private lemma evalGates_cons_self {nExt : ℕ} (x : Fin nExt → Bool) (g : Gate) (gs : List Gate) :
    evalGates x (g :: gs) (nExt + gs.length) = evalGate (evalGates x gs) g := by
  simp [evalGates]

private lemma evalGates_cons_lt {nExt : ℕ} (x : Fin nExt → Bool) (g : Gate) (gs : List Gate)
    {k : ℕ} (hk : k < nExt + gs.length) :
    evalGates x (g :: gs) k = evalGates x gs k := by
  simp [evalGates, Nat.ne_of_lt hk]

private lemma evalGates_append_lt {nExt : ℕ} (x : Fin nExt → Bool) (pref gs : List Gate)
    {k : ℕ} (hk : k < nExt + gs.length) :
    evalGates x (pref ++ gs) k = evalGates x gs k := by
  induction pref with
  | nil => rfl
  | cons g rest ih =>
    rw [List.cons_append, evalGates_cons_lt _ _ _ (by rw [List.length_append]; omega)]
    exact ih

private lemma evalGates_ext {nExt : ℕ} (x : Fin nExt → Bool) (gs : List Gate)
    {k : ℕ} (hk : k < nExt) :
    evalGates x gs k = x ⟨k, hk⟩ := by
  have h := evalGates_append_lt x gs [] (by simpa using hk)
  simpa [evalGates, dif_pos hk] using h

/-- Access the gate defining internal wire `nExt + i` in a snoc-list `gs`. -/
private def gateAt (gs : List Gate) (i : Fin gs.length) : Gate :=
  gs[gs.length - 1 - i.1]'(by omega)

private lemma gateAt_spec {nExt : ℕ} (x : Fin nExt → Bool) (gs : List Gate)
    (hvalid : gatesValid nExt gs) (i : Fin gs.length) :
    gateValid (nExt + i.1) (gateAt gs i) ∧
    evalGates x gs (nExt + i.1) = evalGate (evalGates x gs) (gateAt gs i) := by
  induction gs with
  | nil => exact Fin.elim0 i
  | cons g rest ih =>
    rcases hvalid with ⟨hg, hrest⟩
    by_cases hi : i.1 = rest.length
    · have hgat : gateAt (g :: rest) i = g := by
        unfold gateAt; simp [hi]
      rw [hgat, hi, evalGates_cons_self]
      refine ⟨hg, ?_⟩
      cases g with
      | const b => rfl
      | unary op a =>
        simp only [evalGate]; congr 1
        exact (evalGates_cons_lt x (.unary op a) rest hg).symm
      | binary op a b =>
        simp only [evalGate]
        rw [evalGates_cons_lt x (.binary op a b) rest hg.1,
          evalGates_cons_lt x (.binary op a b) rest hg.2]
    · have hlt : i.1 < rest.length := by have := i.2; simp at this; omega
      have hgat : gateAt (g :: rest) i = gateAt rest ⟨i.1, hlt⟩ := by
        unfold gateAt
        have hidx : (g :: rest).length - 1 - i.1 = (rest.length - 1 - i.1) + 1 := by simp; omega
        simp only [hidx]
        rfl
      obtain ⟨hv_i, hev_i⟩ := ih hrest ⟨i.1, hlt⟩
      rw [hgat]
      refine ⟨hv_i, ?_⟩
      rw [evalGates_cons_lt x g rest (by omega), hev_i]
      cases hga : gateAt rest ⟨i.1, hlt⟩ with
      | const b => rfl
      | unary op a =>
        rw [hga] at hv_i; dsimp [gateValid] at hv_i; simp only [evalGate]
        rw [evalGates_cons_lt x g rest (by omega)]
      | binary op a b =>
        rw [hga] at hv_i; dsimp [gateValid] at hv_i; simp only [evalGate]
        rw [evalGates_cons_lt x g rest (by omega), evalGates_cons_lt x g rest (by omega)]

/-- A deterministic Boolean circuit with degree-`≤ 3` `K`-weight vertices. -/
private structure DetCirc (K : Type) (nExt : ℕ) : Type where
  gates : List Gate
  hvalid : gatesValid nExt gates
  weights : List (Weight K)
  hwvalid : ∀ w ∈ weights, ∀ p, w.wires p < nExt + gates.length

private def DetCirc.eval {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (x : Fin nExt → Bool) : K :=
  (C.weights.map fun w => w.tab (fun p => evalGates x C.gates (w.wires p))).prod

private def DetCirc.empty (K : Type) (nExt : ℕ) : DetCirc K nExt where
  gates := []
  hvalid := trivial
  weights := []
  hwvalid := fun _ h => absurd h (List.not_mem_nil)

private lemma DetCirc.eval_empty {K : Type} [Field K] (nExt : ℕ) (x : Fin nExt → Bool) :
    (DetCirc.empty K nExt).eval x = 1 := rfl

/-- Compilation of any `DetCirc K nExt` to a trivalent `TensorNet` with linear size bound. -/
private lemma DetCirc.to_netVol_le {K : Type} [Field K] {nExt : ℕ} (C : DetCirc K nExt) :
    netVol K C.eval ≤ 11 * C.gates.length + 10 * C.weights.length + nExt := by
  let m := C.gates.length
  let q := C.weights.length
  let toVar (u : ℕ) (hu : u < nExt + m) : Fin m ⊕ Fin nExt :=
    if h : u < nExt then Sum.inr ⟨u, h⟩ else Sum.inl ⟨u - nExt, by omega⟩
  have hread : ∀ (assign : Fin m → Bool) (x : Fin nExt → Bool) (u : ℕ) (hu : u < nExt + m),
      Sum.elim assign x (toVar u hu) =
      if h : u < nExt then x ⟨u, h⟩ else assign ⟨u - nExt, by omega⟩ := by
    intro assign x u hu; unfold toVar; split_ifs <;> rfl
  let gdegOf : Gate → ℕ
    | .const _ => 1
    | .unary _ _ => 2
    | .binary _ _ _ => 3
  let gwireOf (i : Fin m) : (g : Gate) → gateValid (nExt + i.1) g → Fin (gdegOf g) → Fin m ⊕ Fin nExt
    | .const _, _, _ => Sum.inl i
    | .unary _ a, hv, p =>
        if p.1 = 0 then toVar a (by dsimp [gateValid] at hv; omega) else Sum.inl i
    | .binary _ a b, hv, p =>
        if p.1 = 0 then toVar a (by dsimp [gateValid] at hv; omega)
        else if p.1 = 1 then toVar b (by dsimp [gateValid] at hv; omega)
        else Sum.inl i
  let gtabOf : (g : Gate) → (Fin (gdegOf g) → Bool) → K
    | .const b, v => if v ⟨0, show 0 < 1 by decide⟩ = b then 1 else 0
    | .unary op _, v => if v ⟨1, show 1 < 2 by decide⟩ = op (v ⟨0, show 0 < 2 by decide⟩) then 1 else 0
    | .binary op _ _, v =>
        if v ⟨2, show 2 < 3 by decide⟩ = op (v ⟨0, show 0 < 3 by decide⟩) (v ⟨1, show 1 < 3 by decide⟩) then 1 else 0
  let gdeg (i : Fin m) : ℕ := gdegOf (gateAt C.gates i)
  let gwire (i : Fin m) : Fin (gdeg i) → Fin m ⊕ Fin nExt :=
    gwireOf i (gateAt C.gates i) (gateAt_spec (fun _ => false) C.gates C.hvalid i).1
  let gtab (i : Fin m) : (Fin (gdeg i) → Bool) → K := gtabOf (gateAt C.gates i)
  let modDeg : Fin m ⊕ Fin q → ℕ
    | Sum.inl i => gdeg i
    | Sum.inr j => (C.weights[j.1]'j.2).deg
  let modWire : ∀ mod : Fin m ⊕ Fin q, Fin (modDeg mod) → Fin m ⊕ Fin nExt
    | Sum.inl i => gwire i
    | Sum.inr j => fun p => toVar ((C.weights[j.1]'j.2).wires p)
        (C.hwvalid _ (List.getElem_mem j.2) p)
  let modTab : ∀ mod : Fin m ⊕ Fin q, (Fin (modDeg mod) → Bool) → K
    | Sum.inl i => gtab i
    | Sum.inr j => (C.weights[j.1]'j.2).tab
  let M : SimpleModNet K nExt (Fin m) (Fin m ⊕ Fin q) :=
    { deg := modDeg
      triv := by
        rintro (i | j)
        · dsimp only [modDeg, gdeg]; cases gateAt C.gates i <;> (dsimp [gdegOf]; omega)
        · exact (C.weights[j.1]'j.2).deg_le
      wire := modWire
      table := modTab }
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := M.compile_exists
  have heval_eq : N.eval = C.eval := by
    rw [hNeval]; funext x
    simp only [SimpleModNet.eval]
    let a0 : Fin m → Bool := fun i => evalGates x C.gates (nExt + i.1)
    have hval_a0 : ∀ (u : ℕ) (hu : u < nExt + m),
        Sum.elim a0 x (toVar u hu) = evalGates x C.gates u := by
      intro u hu; rw [hread a0 x u hu]
      split_ifs with h
      · exact (evalGates_ext x C.gates h).symm
      · dsimp only [a0]; congr 1; omega
    have hterm : ∀ assign : Fin m → Bool,
        (∏ mod : Fin m ⊕ Fin q, M.table mod (fun p => Sum.elim assign x (M.wire mod p))) =
        if assign = a0 then C.eval x else 0 := by
      intro assign
      rw [Fintype.prod_sum_type]
      have hgate_prod : (∏ i : Fin m, gtab i (fun p => Sum.elim assign x (gwire i p))) =
          if assign = a0 then (1 : K) else 0 := by
        have hgiOf : ∀ (i : Fin m) (g : Gate) (hv : gateValid (nExt + i.1) g),
            gtabOf g (fun p => Sum.elim assign x (gwireOf i g hv p)) =
            if assign i = evalGate (fun u => if hu : u < nExt + m then Sum.elim assign x (toVar u hu) else false) g
            then 1 else 0 := by
          intro i g hv
          cases g with
          | const b => rfl
          | unary op a =>
            dsimp [gateValid] at hv
            have ha : a < nExt + m := by omega
            simp [gtabOf, gwireOf, gdegOf, evalGate, ha]
          | binary op a b =>
            dsimp [gateValid] at hv
            have ha : a < nExt + m := by omega
            have hb : b < nExt + m := by omega
            simp [gtabOf, gwireOf, gdegOf, evalGate, ha, hb]
        have hgi : ∀ i : Fin m,
            gtab i (fun p => Sum.elim assign x (gwire i p)) =
            if assign i = evalGate (fun u => if hu : u < nExt + m then Sum.elim assign x (toVar u hu) else false)
                (gateAt C.gates i) then 1 else 0 := fun i =>
          hgiOf i (gateAt C.gates i) (gateAt_spec (fun _ => false) C.gates C.hvalid i).1
        simp_rw [hgi, prod_ite_one_zero]
        refine if_congr ?_ rfl rfl
        constructor
        · intro hall
          funext ⟨n, hn⟩
          induction n using Nat.strong_induction_on with
          | h n ih =>
            have hstep := hall ⟨n, hn⟩
            have hspec := gateAt_spec x C.gates C.hvalid ⟨n, hn⟩
            rw [hstep, show a0 ⟨n, hn⟩ = evalGates x C.gates (nExt + n) from rfl, hspec.2]
            have hprev : ∀ u, u < nExt + n →
                (if hu : u < nExt + m then Sum.elim assign x (toVar u hu) else false) =
                evalGates x C.gates u := by
              intro u hu
              rw [dif_pos (show u < nExt + m by omega), hread assign x u (by omega)]
              split_ifs with hlt
              · exact (evalGates_ext x C.gates hlt).symm
              · exact ih (u - nExt) (by omega) (by omega) |> fun h => by
                  rw [h]; dsimp only [a0]; congr 1; omega
            cases hga : gateAt C.gates ⟨n, hn⟩ with
            | const b => rfl
            | unary op a =>
              have hva := hspec.1; rw [hga] at hva; dsimp [gateValid] at hva
              simp only [evalGate, hprev a hva]
            | binary op a b =>
              have hvab := hspec.1; rw [hga] at hvab; dsimp [gateValid] at hvab
              simp only [evalGate, hprev a hvab.1, hprev b hvab.2]
        · rintro rfl i
          have hspec := gateAt_spec x C.gates C.hvalid i
          change evalGates x C.gates (nExt + i.1) = _
          rw [hspec.2]
          cases hga : gateAt C.gates i with
          | const b => rfl
          | unary op a =>
            have hva := hspec.1; rw [hga] at hva; dsimp [gateValid] at hva
            simp only [evalGate, dif_pos (show a < nExt + m by omega), hval_a0]
          | binary op a b =>
            have hvab := hspec.1; rw [hga] at hvab; dsimp [gateValid] at hvab
            simp only [evalGate, dif_pos (show a < nExt + m by omega),
              dif_pos (show b < nExt + m by omega), hval_a0]
      change (∏ i : Fin m, gtab i (fun p => Sum.elim assign x (gwire i p))) *
          (∏ j : Fin q, (C.weights[j.1]'j.2).tab (fun p => Sum.elim assign x
            (toVar ((C.weights[j.1]'j.2).wires p) (C.hwvalid _ (List.getElem_mem j.2) p)))) = _
      rw [hgate_prod]
      split_ifs with heq
      · subst heq; rw [one_mul]
        unfold DetCirc.eval
        have hmap : C.weights.map (fun w => w.tab (fun p => evalGates x C.gates (w.wires p))) =
            List.ofFn (fun j : Fin q => (C.weights[j.1]'j.2).tab
              (fun p => Sum.elim a0 x (toVar ((C.weights[j.1]'j.2).wires p) (C.hwvalid _ (List.getElem_mem j.2) p)))) := by
          apply List.ext_getElem (by simp [q])
          intro idx h1 h2
          simp only [List.getElem_map, List.getElem_ofFn]
          congr 1; funext p
          exact (hval_a0 _ (C.hwvalid _ (List.getElem_mem (by simpa [q] using h2)) p)).symm
        rw [hmap, List.prod_ofFn]
      · rw [zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ]
    simp
  have hle : netVol K C.eval ≤ N.size := Nat.sInf_le ⟨N, hNtriv, heval_eq, rfl⟩
  have hcard : Fintype.card (Fin m ⊕ Fin q) = m + q := by simp
  rw [hcard, Fintype.card_fin] at hNsize
  omega

/-! ### Section 5: `DetCirc` combinators and `O(z^2)` trivalent volume bound for `locTab` -/

private def DetCirc.Extends {K : Type} {nExt : ℕ} (C' C : DetCirc K nExt) : Prop :=
  ∃ pref : List Gate, C'.gates = pref ++ C.gates

private lemma DetCirc.Extends.refl {K : Type} {nExt : ℕ} (C : DetCirc K nExt) :
    C.Extends C := ⟨[], rfl⟩

private lemma DetCirc.Extends.trans {K : Type} {nExt : ℕ} {C0 C1 C2 : DetCirc K nExt}
    (h2 : C2.Extends C1) (h1 : C1.Extends C0) : C2.Extends C0 := by
  rcases h2 with ⟨p2, hp2⟩; rcases h1 with ⟨p1, hp1⟩
  exact ⟨p2 ++ p1, by rw [hp2, hp1, List.append_assoc]⟩

private lemma DetCirc.Extends.len_le {K : Type} {nExt : ℕ} {C' C : DetCirc K nExt}
    (h : C'.Extends C) : C.gates.length ≤ C'.gates.length := by
  rcases h with ⟨p, hp⟩; rw [hp, List.length_append]; omega

private lemma DetCirc.Extends.eval_eq {K : Type} {nExt : ℕ} {C' C : DetCirc K nExt}
    (h : C'.Extends C) (x : Fin nExt → Bool) {w : ℕ} (hw : w < nExt + C.gates.length) :
    evalGates x C'.gates w = evalGates x C.gates w := by
  rcases h with ⟨p, hp⟩; rw [hp]; exact evalGates_append_lt x p C.gates hw

private lemma pushGate_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (g : Gate) (hg : gateValid (nExt + C.gates.length) g) :
    ∃ (C' : DetCirc K nExt) (w : ℕ),
      C'.Extends C ∧
      w < nExt + C'.gates.length ∧
      C'.gates.length = C.gates.length + 1 ∧
      C'.weights.length = C.weights.length ∧
      (∀ x : Fin nExt → Bool, C'.eval x = C.eval x) ∧
      (∀ x : Fin nExt → Bool, evalGates x C'.gates w = evalGate (evalGates x C.gates) g) := by
  let C' : DetCirc K nExt :=
    { gates := g :: C.gates
      hvalid := ⟨hg, C.hvalid⟩
      weights := C.weights
      hwvalid := fun w hw p => Nat.lt_succ_of_lt (C.hwvalid w hw p) }
  refine ⟨C', nExt + C.gates.length, ⟨[g], rfl⟩, by simp [C'], by simp [C'], rfl, ?_, ?_⟩
  · intro x
    unfold DetCirc.eval
    dsimp only [C']
    congr 1
    refine List.map_congr_left fun wt hwt => ?_
    congr 1; funext p
    exact evalGates_cons_lt x g C.gates (C.hwvalid wt hwt p)
  · intro x; exact evalGates_cons_self x g C.gates

private lemma pushWeight_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (wt : Weight K) (hwt : ∀ p, wt.wires p < nExt + C.gates.length) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C ∧
      C'.gates.length = C.gates.length ∧
      C'.weights.length = C.weights.length + 1 ∧
      (∀ x, C'.eval x = wt.tab (fun p => evalGates x C.gates (wt.wires p)) * C.eval x) := by
  let C' : DetCirc K nExt :=
    { gates := C.gates
      hvalid := C.hvalid
      weights := wt :: C.weights
      hwvalid := fun w hw p => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hwt p
        · exact C.hwvalid w hw' p }
  exact ⟨C', ⟨[], rfl⟩, rfl, by simp [C'], fun x => rfl⟩

private lemma pushPin_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (w : ℕ) (hw : w < nExt + C.gates.length) (b : Bool) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C ∧
      C'.gates.length = C.gates.length ∧
      C'.weights.length = C.weights.length + 1 ∧
      (∀ x, C'.eval x = (if evalGates x C.gates w = b then (1 : K) else 0) * C.eval x) := by
  let wt : Weight K :=
    { deg := 1, deg_le := by decide, wires := fun _ => w, tab := fun f => if f 0 = b then 1 else 0 }
  exact pushWeight_exists C wt (fun _ => hw)

private lemma pushEqWeight_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (w1 w2 : ℕ)
    (hw1 : w1 < nExt + C.gates.length) (hw2 : w2 < nExt + C.gates.length) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C ∧
      C'.gates.length = C.gates.length ∧
      C'.weights.length = C.weights.length + 1 ∧
      (∀ x, C'.eval x =
        (if evalGates x C.gates w1 = evalGates x C.gates w2 then (1 : K) else 0) * C.eval x) := by
  let wt : Weight K :=
    { deg := 2, deg_le := by decide
      wires := fun p => if p.1 = 0 then w1 else w2
      tab := fun f => if f 0 = f 1 then 1 else 0 }
  refine pushWeight_exists C wt (fun p => by dsimp [wt]; split_ifs <;> assumption)

private lemma pushNotBothWeight_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (w1 w2 : ℕ)
    (hw1 : w1 < nExt + C.gates.length) (hw2 : w2 < nExt + C.gates.length) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C ∧
      C'.gates.length = C.gates.length ∧
      C'.weights.length = C.weights.length + 1 ∧
      (∀ x, C'.eval x =
        (if evalGates x C.gates w1 = true → evalGates x C.gates w2 = false then (1 : K) else 0) *
          C.eval x) := by
  let wt : Weight K :=
    { deg := 2, deg_le := by decide
      wires := fun p => if p.1 = 0 then w1 else w2
      tab := fun f => if f 0 = true → f 1 = false then 1 else 0 }
  refine pushWeight_exists C wt (fun p => by dsimp [wt]; split_ifs <;> assumption)

private lemma pushSelectWeight_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (w : ℕ) (hw : w < nExt + C.gates.length) (c : K) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C ∧
      C'.gates.length = C.gates.length ∧
      C'.weights.length = C.weights.length + 1 ∧
      (∀ x, C'.eval x = (if evalGates x C.gates w = true then c else 1) * C.eval x) := by
  let wt : Weight K :=
    { deg := 1, deg_le := by decide, wires := fun _ => w, tab := fun f => if f 0 = true then c else 1 }
  exact pushWeight_exists C wt (fun _ => hw)

private lemma pushOrList_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (ws : List ℕ) (hws : ∀ w ∈ ws, w < nExt + C.gates.length) :
    ∃ (C' : DetCirc K nExt) (wOut : ℕ),
      C'.Extends C ∧
      wOut < nExt + C'.gates.length ∧
      C'.gates.length ≤ C.gates.length + ws.length + 1 ∧
      C'.weights.length = C.weights.length ∧
      (∀ x : Fin nExt → Bool, C'.eval x = C.eval x) ∧
      (∀ x : Fin nExt → Bool, evalGates x C'.gates wOut = ws.any (fun w => evalGates x C.gates w)) := by
  induction ws with
  | nil =>
    obtain ⟨C', w, hE, hw, hgl, hwl, hev, hwev⟩ := pushGate_exists C (.const false) trivial
    exact ⟨C', w, hE, hw, by simp [hgl], hwl, hev, fun x => by simpa [evalGate] using hwev x⟩
  | cons a rest ih =>
    have ha : a < nExt + C.gates.length := hws a (List.mem_cons_self ..)
    obtain ⟨C1, w1, hE1, hw1, hgl1, hwl1, hev1, hwev1⟩ :=
      ih (fun w hw => hws w (List.mem_cons_of_mem a hw))
    have ha1 : a < nExt + C1.gates.length := lt_of_lt_of_le ha (Nat.add_le_add_left hE1.len_le _)
    obtain ⟨C2, w2, hE2, hw2, hgl2, hwl2, hev2, hwev2⟩ :=
      pushGate_exists C1 (.binary (· || ·) a w1) ⟨ha1, hw1⟩
    refine ⟨C2, w2, hE2.trans hE1, hw2, by simp [hgl2]; omega, hwl2.trans hwl1,
      fun x => (hev2 x).trans (hev1 x), fun x => ?_⟩
    rw [hwev2 x]; dsimp only [evalGate]
    rw [hE1.eval_eq x ha, hwev1 x]; rfl

private lemma pushOrAndPairs_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (pairs : List (ℕ × ℕ))
    (hp : ∀ p ∈ pairs, p.1 < nExt + C.gates.length ∧ p.2 < nExt + C.gates.length) :
    ∃ (C' : DetCirc K nExt) (wOut : ℕ),
      C'.Extends C ∧
      wOut < nExt + C'.gates.length ∧
      C'.gates.length ≤ C.gates.length + 2 * pairs.length + 1 ∧
      C'.weights.length = C.weights.length ∧
      (∀ x : Fin nExt → Bool, C'.eval x = C.eval x) ∧
      (∀ x : Fin nExt → Bool, evalGates x C'.gates wOut =
        pairs.any (fun p => evalGates x C.gates p.1 && evalGates x C.gates p.2)) := by
  induction pairs with
  | nil =>
    obtain ⟨C', w, hE, hw, hgl, hwl, hev, hwev⟩ := pushGate_exists C (.const false) trivial
    exact ⟨C', w, hE, hw, by simp [hgl], hwl, hev, fun x => by simpa [evalGate] using hwev x⟩
  | cons p rest ih =>
    have hp0 := hp p (List.mem_cons_self ..)
    obtain ⟨C1, w1, hE1, hw1, hgl1, hwl1, hev1, hwev1⟩ :=
      ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    have ha1 : p.1 < nExt + C1.gates.length := lt_of_lt_of_le hp0.1 (Nat.add_le_add_left hE1.len_le _)
    have hb1 : p.2 < nExt + C1.gates.length := lt_of_lt_of_le hp0.2 (Nat.add_le_add_left hE1.len_le _)
    obtain ⟨C2, wAnd, hE2, hwAnd, hgl2, hwl2, hev2, hwev2⟩ :=
      pushGate_exists C1 (.binary (· && ·) p.1 p.2) ⟨ha1, hb1⟩
    have hw1' : w1 < nExt + C2.gates.length := lt_of_lt_of_le hw1 (Nat.add_le_add_left hE2.len_le _)
    obtain ⟨C3, wOut, hE3, hwOut, hgl3, hwl3, hev3, hwev3⟩ :=
      pushGate_exists C2 (.binary (· || ·) wAnd w1) ⟨hwAnd, hw1'⟩
    refine ⟨C3, wOut, hE3.trans (hE2.trans hE1), hwOut, by simp [hgl3, hgl2]; omega,
      hwl3.trans (hwl2.trans hwl1), fun x => (hev3 x).trans ((hev2 x).trans (hev1 x)), fun x => ?_⟩
    rw [hwev3 x]; dsimp only [evalGate]
    rw [hwev2 x, hE2.eval_eq x hw1]; dsimp only [evalGate]
    rw [hE1.eval_eq x hp0.1, hE1.eval_eq x hp0.2, hwev1 x]; rfl

private lemma pushMatchList_exists {K : Type} [Field K] {nExt : ℕ}
    (C : DetCirc K nExt) (pairs : List (ℕ × Bool))
    (hp : ∀ p ∈ pairs, p.1 < nExt + C.gates.length) :
    ∃ (C' : DetCirc K nExt) (wOut : ℕ),
      C'.Extends C ∧
      wOut < nExt + C'.gates.length ∧
      C'.gates.length ≤ C.gates.length + pairs.length + 1 ∧
      C'.weights.length = C.weights.length ∧
      (∀ x : Fin nExt → Bool, C'.eval x = C.eval x) ∧
      (∀ x : Fin nExt → Bool, evalGates x C'.gates wOut =
        pairs.all (fun p => evalGates x C.gates p.1 == p.2)) := by
  induction pairs with
  | nil =>
    obtain ⟨C', w, hE, hw, hgl, hwl, hev, hwev⟩ := pushGate_exists C (.const true) trivial
    exact ⟨C', w, hE, hw, by simp [hgl], hwl, hev, fun x => by simpa [evalGate] using hwev x⟩
  | cons p rest ih =>
    have hp0 : p.1 < nExt + C.gates.length := hp p (List.mem_cons_self ..)
    obtain ⟨C1, w1, hE1, hw1, hgl1, hwl1, hev1, hwev1⟩ :=
      ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    have hp1 : p.1 < nExt + C1.gates.length := lt_of_lt_of_le hp0 (Nat.add_le_add_left hE1.len_le _)
    obtain ⟨C2, w2, hE2, hw2, hgl2, hwl2, hev2, hwev2⟩ :=
      pushGate_exists C1 (.binary (fun u r => (u == p.2) && r) p.1 w1) ⟨hp1, hw1⟩
    refine ⟨C2, w2, hE2.trans hE1, hw2, by simp [hgl2]; omega, hwl2.trans hwl1,
      fun x => (hev2 x).trans (hev1 x), fun x => ?_⟩
    rw [hwev2 x]; dsimp only [evalGate]
    rw [hE1.eval_eq x hp0, hwev1 x]; rfl

private lemma matchOfFn_eq_decide {d : ℕ} (u a : Fin d → Bool) :
    (List.ofFn fun i : Fin d => (i, a i)).all (fun p => u p.1 == p.2) = decide (u = a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro hall; funext i; exact hall (i, a i) ⟨i, rfl⟩
  · rintro rfl _ ⟨i, rfl⟩; rfl

private lemma pushMatchVec_exists {K : Type} [Field K] {nExt d : ℕ}
    (C : DetCirc K nExt) (ws : Fin d → ℕ) (hws : ∀ i, ws i < nExt + C.gates.length)
    (a : Fin d → Bool) :
    ∃ (C' : DetCirc K nExt) (wOut : ℕ),
      C'.Extends C ∧
      wOut < nExt + C'.gates.length ∧
      C'.gates.length ≤ C.gates.length + d + 1 ∧
      C'.weights.length = C.weights.length ∧
      (∀ x : Fin nExt → Bool, C'.eval x = C.eval x) ∧
      (∀ x : Fin nExt → Bool, evalGates x C'.gates wOut =
        decide ((fun i => evalGates x C.gates (ws i)) = a)) := by
  let pairs := List.ofFn fun i : Fin d => (ws i, a i)
  have hp : ∀ p ∈ pairs, p.1 < nExt + C.gates.length := by
    intro p hmem; rcases List.mem_ofFn.mp hmem with ⟨i, rfl⟩; exact hws i
  obtain ⟨C', wOut, hE, hw, hgl, hwl, hev, hwev⟩ := pushMatchList_exists C pairs hp
  refine ⟨C', wOut, hE, hw, by simpa [pairs] using hgl, hwl, hev, fun x => ?_⟩
  rw [hwev x]
  have h1 : pairs.all (fun p => evalGates x C.gates p.1 == p.2) =
      (List.ofFn fun i : Fin d => (i, a i)).all (fun p => evalGates x C.gates (ws p.1) == p.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [pairs, List.all_eq_true, List.mem_ofFn]
    exact ⟨fun h _ ⟨i, hi⟩ => hi ▸ h (ws i, a i) ⟨i, rfl⟩,
           fun h _ ⟨i, hi⟩ => hi ▸ h (i, a i) ⟨i, rfl⟩⟩
  rw [h1]
  exact matchOfFn_eq_decide (fun i => evalGates x C.gates (ws i)) a

private lemma pushTableList_exists {K : Type} [Field K] {nExt d : ℕ}
    (C : DetCirc K nExt) (ws : Fin d → ℕ) (hws : ∀ i, ws i < nExt + C.gates.length)
    (f : (Fin d → Bool) → K) (as : List (Fin d → Bool)) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C ∧
      C'.gates.length ≤ C.gates.length + as.length * (d + 1) ∧
      C'.weights.length ≤ C.weights.length + as.length ∧
      (∀ x, C'.eval x =
        (as.map fun a => if (fun i => evalGates x C.gates (ws i)) = a then f a else (1 : K)).prod *
          C.eval x) := by
  induction as with
  | nil =>
    exact ⟨C, DetCirc.Extends.refl C, by simp, by simp, fun x => by simp⟩
  | cons a rest ih =>
    obtain ⟨C1, hE1, hgl1, hwl1, hev1⟩ := ih
    have hws1 : ∀ i, ws i < nExt + C1.gates.length := fun i =>
      lt_of_lt_of_le (hws i) (Nat.add_le_add_left hE1.len_le _)
    obtain ⟨C2, wM, hE2, hwM, hgl2, hwl2, hev2, hwev2⟩ := pushMatchVec_exists C1 ws hws1 a
    obtain ⟨C3, hE3, hgl3, hwl3, hev3⟩ := pushSelectWeight_exists C2 wM hwM (f a)
    refine ⟨C3, hE3.trans (hE2.trans hE1), ?_, ?_, fun x => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, one_mul]; omega
    · simp only [List.length_cons]; omega
    · rw [hev3 x, hev2 x, hev1 x, hwev2 x]
      have hvec : (fun i => evalGates x C1.gates (ws i)) = (fun i => evalGates x C.gates (ws i)) := by
        funext i; exact hE1.eval_eq x (hws i)
      rw [hvec]; simp only [decide_eq_true_eq, List.map_cons, List.prod_cons, mul_assoc]

private lemma pushTable_exists {K : Type} [Field K] {nExt d : ℕ}
    (C : DetCirc K nExt) (ws : Fin d → ℕ) (hws : ∀ i, ws i < nExt + C.gates.length)
    (f : (Fin d → Bool) → K) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C ∧
      C'.gates.length ≤ C.gates.length + 2 ^ d * (d + 1) ∧
      C'.weights.length ≤ C.weights.length + 2 ^ d ∧
      (∀ x, C'.eval x = f (fun i => evalGates x C.gates (ws i)) * C.eval x) := by
  let as : List (Fin d → Bool) := (Finset.univ : Finset (Fin d → Bool)).toList
  have hlen : as.length = 2 ^ d := by
    simp [as, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨C', hE, hgl, hwl, hev⟩ := pushTableList_exists C ws hws f as
  refine ⟨C', hE, hlen ▸ hgl, hlen ▸ hwl, fun x => ?_⟩
  rw [hev x]
  congr 1
  have hprod : (as.map fun a => if (fun i => evalGates x C.gates (ws i)) = a then f a else (1 : K)).prod =
      ∏ a : Fin d → Bool, (if (fun i => evalGates x C.gates (ws i)) = a then f a else (1 : K)) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hprod, Finset.prod_ite_eq Finset.univ]
  simp

private lemma pushMatchAll_exists {K : Type} [Field K] {nExt d : ℕ}
    (C : DetCirc K nExt) (ws : Fin d → ℕ) (hws : ∀ i, ws i < nExt + C.gates.length)
    (as : List (Fin d → Bool)) :
    ∃ (C' : DetCirc K nExt) (mws : List ℕ),
      C'.Extends C ∧
      mws.length = as.length ∧
      (∀ w ∈ mws, w < nExt + C'.gates.length) ∧
      C'.gates.length ≤ C.gates.length + as.length * (d + 1) ∧
      C'.weights.length = C.weights.length ∧
      (∀ x : Fin nExt → Bool, C'.eval x = C.eval x) ∧
      (∀ x : Fin nExt → Bool, mws.any (fun w => evalGates x C'.gates w) =
        as.any (fun a => decide ((fun i => evalGates x C.gates (ws i)) = a))) := by
  induction as with
  | nil =>
    exact ⟨C, [], DetCirc.Extends.refl C, rfl, fun _ h => absurd h List.not_mem_nil,
      by simp, rfl, fun _ => rfl, fun _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨C1, mws1, hE1, hml1, hmwb1, hgl1, hwl1, hev1, hany1⟩ := ih
    have hws1 : ∀ i, ws i < nExt + C1.gates.length := fun i =>
      lt_of_lt_of_le (hws i) (Nat.add_le_add_left hE1.len_le _)
    obtain ⟨C2, wM, hE2, hwM, hgl2, hwl2, hev2, hwev2⟩ := pushMatchVec_exists C1 ws hws1 a
    refine ⟨C2, wM :: mws1, hE2.trans hE1, by simp [hml1], ?_, ?_, hwl2.trans hwl1,
      fun x => (hev2 x).trans (hev1 x), fun x => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hwM
      · exact lt_of_lt_of_le (hmwb1 w hw') (Nat.add_le_add_left hE2.len_le _)
    · simp only [List.length_cons, Nat.add_mul, one_mul]; omega
    · simp only [List.any_cons]
      have hvec : (fun i => evalGates x C1.gates (ws i)) = (fun i => evalGates x C.gates (ws i)) := by
        funext i; exact hE1.eval_eq x (hws i)
      have hrest : mws1.any (fun w => evalGates x C2.gates w) =
          mws1.any (fun w => evalGates x C1.gates w) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by rwa [← hE2.eval_eq x (hmwb1 w hw)]⟩
        · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by rwa [hE2.eval_eq x (hmwb1 w hw)]⟩
      rw [hwev2 x, hvec, hrest, hany1 x]

private lemma pushBoolFun_exists {K : Type} [Field K] {nExt d : ℕ}
    (C : DetCirc K nExt) (ws : Fin d → ℕ) (hws : ∀ i, ws i < nExt + C.gates.length)
    (f : (Fin d → Bool) → Bool) :
    ∃ (C' : DetCirc K nExt) (wOut : ℕ),
      C'.Extends C ∧
      wOut < nExt + C'.gates.length ∧
      C'.gates.length ≤ C.gates.length + 2 ^ d * (d + 2) + 1 ∧
      C'.weights.length = C.weights.length ∧
      (∀ x : Fin nExt → Bool, C'.eval x = C.eval x) ∧
      (∀ x : Fin nExt → Bool, evalGates x C'.gates wOut = f (fun i => evalGates x C.gates (ws i))) := by
  let as : List (Fin d → Bool) := (Finset.univ : Finset (Fin d → Bool)).toList.filter f
  have hlen : as.length ≤ 2 ^ d := by
    calc as.length ≤ (Finset.univ : Finset (Fin d → Bool)).toList.length := List.length_filter_le _ _
      _ = 2 ^ d := by simp [Fintype.card_bool, Fintype.card_fin]
  obtain ⟨C1, mws, hE1, hml, hmwb, hgl1, hwl1, hev1, hany1⟩ := pushMatchAll_exists C ws hws as
  obtain ⟨C2, wOut, hE2, hwOut, hgl2, hwl2, hev2, hwev2⟩ := pushOrList_exists C1 mws hmwb
  refine ⟨C2, wOut, hE2.trans hE1, hwOut, ?_, hwl2.trans hwl1,
    fun x => (hev2 x).trans (hev1 x), fun x => ?_⟩
  · have hmul : as.length * (d + 1) + as.length ≤ 2 ^ d * (d + 2) := by
      calc as.length * (d + 1) + as.length = as.length * (d + 2) := by ring
        _ ≤ 2 ^ d * (d + 2) := Nat.mul_le_mul_right _ hlen
    omega
  · rw [hwev2 x, hany1 x]
    apply Bool.eq_iff_iff.mpr
    simp only [as, List.any_eq_true, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨a, hfa, rfl⟩; exact hfa
    · intro hfu; exact ⟨fun i => evalGates x C.gates (ws i), hfu, rfl⟩

private lemma addWeightsFin_exists {K : Type} [Field K] {nExt : ℕ}
    (C0 : DetCirc K nExt) (m dG dW : ℕ) (factor : Fin m → (Fin nExt → Bool) → K)
    (step : ∀ (i : Fin m) (C : DetCirc K nExt), C.Extends C0 →
      ∃ C' : DetCirc K nExt,
        C'.Extends C ∧
        C'.gates.length ≤ C.gates.length + dG ∧
        C'.weights.length ≤ C.weights.length + dW ∧
        (∀ x, C'.eval x = factor i x * C.eval x)) :
    ∃ C' : DetCirc K nExt,
      C'.Extends C0 ∧
      C'.gates.length ≤ C0.gates.length + m * dG ∧
      C'.weights.length ≤ C0.weights.length + m * dW ∧
      (∀ x, C'.eval x = (∏ i : Fin m, factor i x) * C0.eval x) := by
  induction m with
  | zero =>
    exact ⟨C0, DetCirc.Extends.refl C0, by simp, by simp, fun x => by simp⟩
  | succ m ih =>
    obtain ⟨C1, hE1, hgl1, hwl1, hev1⟩ :=
      ih (fun i => factor i.castSucc) (fun i C hE => step i.castSucc C hE)
    obtain ⟨C2, hE2, hgl2, hwl2, hev2⟩ := step (Fin.last m) C1 hE1
    refine ⟨C2, hE2.trans hE1, ?_, ?_, fun x => ?_⟩
    · simp only [Nat.succ_mul]; omega
    · simp only [Nat.succ_mul]; omega
    · rw [hev2 x, hev1 x, Fin.prod_univ_castSucc]; ring

private lemma buildArray_exists {K : Type} [Field K] {nExt : ℕ}
    (C0 : DetCirc K nExt) (m dG : ℕ) (target : Fin m → (Fin nExt → Bool) → Bool)
    (step : ∀ (i : Fin m) (C : DetCirc K nExt), C.Extends C0 →
      ∃ (C' : DetCirc K nExt) (w : ℕ),
        C'.Extends C ∧
        w < nExt + C'.gates.length ∧
        C'.gates.length ≤ C.gates.length + dG ∧
        C'.weights.length = C.weights.length ∧
        (∀ x, C'.eval x = C.eval x) ∧
        (∀ x, evalGates x C'.gates w = target i x)) :
    ∃ (C' : DetCirc K nExt) (ws : Fin m → ℕ),
      C'.Extends C0 ∧
      (∀ i, ws i < nExt + C'.gates.length) ∧
      C'.gates.length ≤ C0.gates.length + m * dG ∧
      C'.weights.length = C0.weights.length ∧
      (∀ x, C'.eval x = C0.eval x) ∧
      (∀ x i, evalGates x C'.gates (ws i) = target i x) := by
  induction m with
  | zero =>
    exact ⟨C0, Fin.elim0, DetCirc.Extends.refl C0, fun i => Fin.elim0 i, by simp, rfl,
      fun _ => rfl, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨C1, ws1, hE1, hws1, hgl1, hwl1, hev1, hwev1⟩ :=
      ih (fun i => target i.castSucc) (fun i C hE => step i.castSucc C hE)
    obtain ⟨C2, wLast, hE2, hwLast, hgl2, hwl2, hev2, hwev2⟩ := step (Fin.last m) C1 hE1
    let ws : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then ws1 ⟨i.1, h⟩ else wLast
    refine ⟨C2, ws, hE2.trans hE1, ?_, ?_, hwl2.trans hwl1, fun x => (hev2 x).trans (hev1 x), ?_⟩
    · intro i; dsimp only [ws]; split_ifs with h
      · exact lt_of_lt_of_le (hws1 ⟨i.1, h⟩) (Nat.add_le_add_left hE2.len_le _)
      · exact hwLast
    · simp only [Nat.succ_mul]; omega
    · intro x i; dsimp only [ws]; split_ifs with h
      · rw [hE2.eval_eq x (hws1 ⟨i.1, h⟩), hwev1 x ⟨i.1, h⟩]; rfl
      · have hi : i = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
        rw [hi, hwev2 x]

/-! ### Section 5b: Six-stage `O(z^2)` `DetCirc` construction for `locTab` -/

private lemma filterMap_length_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a <;> simp <;> omega

private lemma wCode_le {k : Type} [Field k] (D : SingleCopyData k) (c : ℕ) (e : Fin 8) :
    wCode D c e ≤ D.W_max := by
  unfold wCode
  split_ifs with hc
  · rw [← D.hw_sum ⟨c, hc⟩]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  · exact Nat.zero_le _

private def myTreeOf {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool) :
    Fin (D.r_tree * z) → Bool :=
  treeBit D z γ v inp (canonTreeEdge v) (canonTreeEdge_isTree v) (canonTreeEdge_inc v)

private def myCodeOf {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool) (t : Fin z) : ℕ :=
  bitsToNat (fun r : Fin D.r_tree => myTreeOf D z γ v inp (finProdFinEquiv (r, t)))

private def prefOffAux {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (n : ℕ) (e : Fin 8) : ℕ :=
  ∑ s : Fin z, if s.1 < n then wCode D (myCodeOf D z γ v inp s) e else 0

private lemma prefOffAux_zero {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8) :
    prefOffAux D z γ v inp 0 e = 0 := by
  simp [prefOffAux]

private lemma prefOffAux_succ {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    {n : ℕ} (hn : n < z) (e : Fin 8) :
    prefOffAux D z γ v inp (n + 1) e =
      prefOffAux D z γ v inp n e + wCode D (myCodeOf D z γ v inp ⟨n, hn⟩) e := by
  unfold prefOffAux
  have hsplit : ∀ s : Fin z,
      (if s.1 < n + 1 then wCode D (myCodeOf D z γ v inp s) e else 0) =
      (if s.1 < n then wCode D (myCodeOf D z γ v inp s) e else 0) +
      (if s = ⟨n, hn⟩ then wCode D (myCodeOf D z γ v inp s) e else 0) := by
    intro s
    by_cases h1 : s.1 < n
    · have h2 : s.1 < n + 1 := by omega
      have h3 : s ≠ ⟨n, hn⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2, h3]
    · by_cases h2 : s = ⟨n, hn⟩
      · subst h2; simp
      · have h3 : ¬ s.1 < n + 1 := by
          intro hlt; apply h2; exact Fin.ext (by dsimp; omega)
        simp [h1, h2, h3]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · exact if_pos rfl
  · intro b _ hne; exact if_neg hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma prefOffAux_z {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8) :
    prefOffAux D z γ v inp z e = ∑ s : Fin z, wCode D (myCodeOf D z γ v inp s) e := by
  unfold prefOffAux
  refine Finset.sum_congr rfl fun s _ => if_pos s.2

private lemma prefOffAux_le {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (n : ℕ) (e : Fin 8) :
    prefOffAux D z γ v inp n e ≤ D.W_max * z := by
  unfold prefOffAux
  calc (∑ s : Fin z, if s.1 < n then wCode D (myCodeOf D z γ v inp s) e else 0)
      ≤ ∑ _s : Fin z, D.W_max := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · exact wCode_le D _ e
        · exact Nat.zero_le _
    _ = D.W_max * z := by simp [mul_comm]

private def extBlockOf {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (t : Fin z) (i : Fin (if v.1 < 4 then D.b_star else 0)) : Bool :=
  if hv : v.1 < 4 then
    unExt D z γ v inp ⟨(finProdFinEquiv (⟨i.1, by simpa [hv] using i.2⟩, t)).1, by
      simp only [extBits, if_pos hv]; exact (finProdFinEquiv _).2⟩
  else false

private def routedPayOf {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (inp : Fin (siteArity D z γ v) → Bool)
    (t : Fin z) (e : Fin 8)
    (j : Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then D.W_max else 0)) : Bool :=
  if he : (ePerm e).1 = v ∨ (ePerm e).2 = v then
    if hlt : prefOffAux D z γ v inp t.1 e + j.1 < (eGad D γ).1 e * z then
      payBit D z γ v inp e he ⟨prefOffAux D z γ v inp t.1 e + j.1, hlt⟩
    else false
  else false

private def payWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) (idx : Fin ((eGad D γ).1 e * z)) : ℕ :=
  edgeStart D z γ v e + idx.1

private lemma payWireIdx_lt {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v)
    (idx : Fin ((eGad D γ).1 e * z)) :
    payWireIdx D z γ v e idx < siteArity D z γ v := by
  have h1 : idx.1 < edgeLen D z γ v e := by
    simp only [edgeLen, if_pos he, gadBundles, Nat.add_mul]
    exact lt_of_lt_of_le idx.2 (Nat.le_add_right _ _)
  exact lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (edgeStart_add_le D z γ v e)

private lemma evalGates_payWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v)
    (idx : Fin ((eGad D γ).1 e * z)) (gs : List Gate) (inp : Fin (siteArity D z γ v) → Bool) :
    evalGates inp gs (payWireIdx D z γ v e idx) = payBit D z γ v inp e he idx := by
  rw [evalGates_ext inp gs (payWireIdx_lt D z γ v e he idx)]
  rfl

private def treeWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) (idx : Fin (D.r_tree * z)) : ℕ :=
  edgeStart D z γ v e + (eGad D γ).1 e * z + idx.1

private lemma treeWireIdx_lt {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8)
    (ht : isTreeEdge e = true) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v)
    (idx : Fin (D.r_tree * z)) :
    treeWireIdx D z γ v e idx < siteArity D z γ v := by
  have h1 : (eGad D γ).1 e * z + idx.1 < edgeLen D z γ v e := by
    simp only [edgeLen, if_pos he, gadBundles, if_pos ht, Nat.add_mul]
    exact Nat.add_lt_add_left idx.2 _
  have h2 := lt_of_lt_of_le (Nat.add_lt_add_left h1 (edgeStart D z γ v e)) (edgeStart_add_le D z γ v e)
  unfold treeWireIdx; omega

private lemma evalGates_treeWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8)
    (ht : isTreeEdge e = true) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v)
    (idx : Fin (D.r_tree * z)) (gs : List Gate) (inp : Fin (siteArity D z γ v) → Bool) :
    evalGates inp gs (treeWireIdx D z γ v e idx) = treeBit D z γ v inp e ht he idx := by
  rw [evalGates_ext inp gs (treeWireIdx_lt D z γ v e ht he idx)]
  unfold treeBit unEdge treeWireIdx
  congr 1; exact Fin.ext (by dsimp; omega)

private def myCodeWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (t : Fin z) (r : Fin D.r_tree) : ℕ :=
  treeWireIdx D z γ v (canonTreeEdge v) (finProdFinEquiv (r, t))

private lemma myCodeWireIdx_lt {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (t : Fin z) (r : Fin D.r_tree) :
    myCodeWireIdx D z γ v t r < siteArity D z γ v :=
  treeWireIdx_lt D z γ v (canonTreeEdge v) (canonTreeEdge_isTree v) (canonTreeEdge_inc v) _

private lemma evalGates_myCodeWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (t : Fin z) (r : Fin D.r_tree)
    (gs : List Gate) (inp : Fin (siteArity D z γ v) → Bool) :
    evalGates inp gs (myCodeWireIdx D z γ v t r) =
      myTreeOf D z γ v inp (finProdFinEquiv (r, t)) :=
  evalGates_treeWireIdx D z γ v (canonTreeEdge v) (canonTreeEdge_isTree v)
    (canonTreeEdge_inc v) (finProdFinEquiv (r, t)) gs inp

private def extBlockWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (t : Fin z) (i : Fin D.b_star) : ℕ :=
  (finProdFinEquiv (i, t)).1

private lemma extBlockWireIdx_lt {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (hv : v.1 < 4) (t : Fin z) (i : Fin D.b_star) :
    extBlockWireIdx D z t i < siteArity D z γ v := by
  have h1 : (finProdFinEquiv (i, t)).1 < extBits D z v := by
    simp only [extBits, if_pos hv]; exact (finProdFinEquiv _).2
  unfold extBlockWireIdx; dsimp [siteArity]; omega

private lemma evalGates_extBlockWireIdx {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (hv : v.1 < 4) (t : Fin z)
    (i : Fin (if v.1 < 4 then D.b_star else 0)) (gs : List Gate)
    (inp : Fin (siteArity D z γ v) → Bool) :
    evalGates inp gs (extBlockWireIdx D z t ⟨i.1, by simpa [hv] using i.2⟩) =
      extBlockOf D z γ v inp t i := by
  rw [evalGates_ext inp gs (extBlockWireIdx_lt D z γ v hv t ⟨i.1, by simpa [hv] using i.2⟩)]
  unfold extBlockOf unExt extBlockWireIdx
  rw [dif_pos hv]

/-- Stage 1: enforce equality of all incident spanning-tree wires with `canonTreeEdge v`. -/
private lemma stage1_treeOk_exists {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (C0 : DetCirc k (siteArity D z γ v)) :
    ∃ C1 : DetCirc k (siteArity D z γ v),
      C1.Extends C0 ∧
      C1.gates.length ≤ C0.gates.length ∧
      C1.weights.length ≤ C0.weights.length + 8 * (D.r_tree * z) ∧
      (∀ inp : Fin (siteArity D z γ v) → Bool,
        C1.eval inp =
          (if ∀ (e : Fin 8) (ht : isTreeEdge e = true) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v),
              treeBit D z γ v inp e ht he = myTreeOf D z γ v inp then (1 : k) else 0) *
            C0.eval inp) := by
  let fac (e : Fin 8) (inp : Fin (siteArity D z γ v) → Bool) : k :=
    if ∀ (ht : isTreeEdge e = true) (he : (ePerm e).1 = v ∨ (ePerm e).2 = v),
      treeBit D z γ v inp e ht he = myTreeOf D z γ v inp then 1 else 0
  obtain ⟨C1, hE1, hgl1, hwl1, hev1⟩ :=
    addWeightsFin_exists C0 8 0 (D.r_tree * z) fac (fun e C _ => by
      by_cases hcond : isTreeEdge e = true ∧ ((ePerm e).1 = v ∨ (ePerm e).2 = v)
      · rcases hcond with ⟨ht, he⟩
        let facIdx (idx : Fin (D.r_tree * z)) (inp : Fin (siteArity D z γ v) → Bool) : k :=
          if treeBit D z γ v inp e ht he idx = myTreeOf D z γ v inp idx then 1 else 0
        obtain ⟨C', hE', hgl', hwl', hev'⟩ :=
          addWeightsFin_exists C (D.r_tree * z) 0 1 facIdx (fun idx Ccur _ => by
            have hw1 : treeWireIdx D z γ v e idx < siteArity D z γ v + Ccur.gates.length :=
              lt_of_lt_of_le (treeWireIdx_lt D z γ v e ht he idx) (Nat.le_add_right _ _)
            have hw2 : treeWireIdx D z γ v (canonTreeEdge v) idx <
                siteArity D z γ v + Ccur.gates.length :=
              lt_of_lt_of_le (treeWireIdx_lt D z γ v (canonTreeEdge v)
                (canonTreeEdge_isTree v) (canonTreeEdge_inc v) idx) (Nat.le_add_right _ _)
            obtain ⟨Cnext, hEn, hgln, hwln, hevn⟩ := pushEqWeight_exists Ccur _ _ hw1 hw2
            refine ⟨Cnext, hEn, by omega, by omega, fun inp => ?_⟩
            rw [hevn inp, evalGates_treeWireIdx D z γ v e ht he idx,
              evalGates_treeWireIdx D z γ v (canonTreeEdge v)
                (canonTreeEdge_isTree v) (canonTreeEdge_inc v) idx]
            rfl)
        refine ⟨C', hE', by simpa using hgl', by simpa using hwl', fun inp => ?_⟩
        rw [hev' inp]; congr 1
        dsimp only [fac, facIdx]
        rw [prod_ite_one_zero]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h _ _ => funext h, fun h idx => congrFun (h ht he) idx⟩
      · refine ⟨C, DetCirc.Extends.refl C, by omega, by omega, fun inp => ?_⟩
        have hf : fac e inp = 1 := if_pos (fun ht he => absurd ⟨ht, he⟩ hcond)
        rw [hf, one_mul])
  refine ⟨C1, hE1, by simpa using hgl1, hwl1, fun inp => ?_⟩
  rw [hev1 inp]; congr 1
  dsimp only [fac]; rw [prod_ite_one_zero]

/-- Stage 2: enforce `myCode t < D.numSig` for every `t : Fin z`. -/
private lemma stage2_codeOk_exists {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (C0 : DetCirc k (siteArity D z γ v)) :
    ∃ C1 : DetCirc k (siteArity D z γ v),
      C1.Extends C0 ∧
      C1.gates.length ≤ C0.gates.length + z * (2 ^ D.r_tree * (D.r_tree + 2) + 1) ∧
      C1.weights.length ≤ C0.weights.length + z ∧
      (∀ inp : Fin (siteArity D z γ v) → Bool,
        C1.eval inp =
          (if ∀ t : Fin z, myCodeOf D z γ v inp t < D.numSig then (1 : k) else 0) *
            C0.eval inp) := by
  let fac (t : Fin z) (inp : Fin (siteArity D z γ v) → Bool) : k :=
    if myCodeOf D z γ v inp t < D.numSig then 1 else 0
  obtain ⟨C1, hE1, hgl1, hwl1, hev1⟩ :=
    addWeightsFin_exists C0 z (2 ^ D.r_tree * (D.r_tree + 2) + 1) 1 fac (fun t C _ => by
      have hws : ∀ r : Fin D.r_tree, myCodeWireIdx D z γ v t r < siteArity D z γ v + C.gates.length :=
        fun r => lt_of_lt_of_le (myCodeWireIdx_lt D z γ v t r) (Nat.le_add_right _ _)
      obtain ⟨C1, wOk, hE1, hwOk, hgl1, hwl1, hev1, hwev1⟩ :=
        pushBoolFun_exists C (myCodeWireIdx D z γ v t) hws
          (fun bits => decide (bitsToNat bits < D.numSig))
      obtain ⟨C2, hE2, hgl2, hwl2, hev2⟩ := pushPin_exists C1 wOk hwOk true
      refine ⟨C2, hE2.trans hE1, by omega, by omega, fun inp => ?_⟩
      rw [hev2 inp, hev1 inp, hwev1 inp]
      congr 1
      have hbits : (fun r : Fin D.r_tree => evalGates inp C.gates (myCodeWireIdx D z γ v t r)) =
          (fun r : Fin D.r_tree => myTreeOf D z γ v inp (finProdFinEquiv (r, t))) := by
        funext r; exact evalGates_myCodeWireIdx D z γ v t r C.gates inp
      rw [hbits]; dsimp only [fac, myCodeOf]
      exact if_congr decide_eq_true_iff rfl rfl)
  refine ⟨C1, hE1, hgl1, by simpa using hwl1, fun inp => ?_⟩
  rw [hev1 inp]; congr 1
  dsimp only [fac]; rw [prod_ite_one_zero]

/-- Stage 3 (single edge): build one-hot prefix-sum wires `state t k = decide (prefOffAux t e = k)`. -/
private lemma stage3_edge_state_exists {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (e : Fin 8) (C0 : DetCirc k (siteArity D z γ v)) :
    ∃ (C1 : DetCirc k (siteArity D z γ v))
      (state : Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ),
      C1.Extends C0 ∧
      (∀ t k, state t k < siteArity D z γ v + C1.gates.length) ∧
      C1.gates.length ≤ C0.gates.length +
        z * ((D.W_max + 1) * (2 ^ D.r_tree * (D.r_tree + 2) + 1)) +
        (D.W_max * z + 1) + z * ((D.W_max * z + 1) * (2 * (D.W_max + 1) + 1)) ∧
      C1.weights.length = C0.weights.length ∧
      (∀ inp : Fin (siteArity D z γ v) → Bool, C1.eval inp = C0.eval inp) ∧
      (∀ (inp : Fin (siteArity D z γ v) → Bool) (t : Fin (z + 1)) (k : Fin (D.W_max * z + 1)),
        evalGates inp C1.gates (state t k) = decide (prefOffAux D z γ v inp t.1 e = k.1)) := by
  let M := D.W_max * z
  let Bbool := 2 ^ D.r_tree * (D.r_tree + 2) + 1
  -- Step 3a: build `isW : Fin (z * (D.W_max + 1)) → ℕ`
  obtain ⟨CisW, isWFlat, hEisW, hisWb, hglisW, hwlisW, hevisW, hevalisW⟩ :=
    buildArray_exists C0 (z * (D.W_max + 1)) Bbool
      (fun p inp =>
        let td := finProdFinEquiv.symm p
        decide (wCode D (myCodeOf D z γ v inp td.1) e = td.2.1))
      (fun p C _ => by
        let td := finProdFinEquiv.symm p
        have hws : ∀ r : Fin D.r_tree,
            myCodeWireIdx D z γ v td.1 r < siteArity D z γ v + C.gates.length :=
          fun r => lt_of_lt_of_le (myCodeWireIdx_lt D z γ v td.1 r) (Nat.le_add_right _ _)
        obtain ⟨C', w, hE, hw, hgl, hwl, hev, hwev⟩ :=
          pushBoolFun_exists C (myCodeWireIdx D z γ v td.1) hws
            (fun bits => decide (wCode D (bitsToNat bits) e = td.2.1))
        refine ⟨C', w, hE, hw, hgl, hwl, hev, fun inp => ?_⟩
        rw [hwev inp]
        have hbits : (fun r : Fin D.r_tree => evalGates inp C.gates (myCodeWireIdx D z γ v td.1 r)) =
            (fun r : Fin D.r_tree => myTreeOf D z γ v inp (finProdFinEquiv (r, td.1))) := by
          funext r; exact evalGates_myCodeWireIdx D z γ v td.1 r C.gates inp
        rw [hbits]; rfl)
  let isW (t : Fin z) (d : Fin (D.W_max + 1)) : ℕ := isWFlat (finProdFinEquiv (t, d))
  have hisW_lt : ∀ t d, isW t d < siteArity D z γ v + CisW.gates.length := fun t d => hisWb _
  have hisW_eval : ∀ (inp : Fin (siteArity D z γ v) → Bool) (t : Fin z) (d : Fin (D.W_max + 1)),
      evalGates inp CisW.gates (isW t d) = decide (wCode D (myCodeOf D z γ v inp t) e = d.1) := by
    intro inp t d
    simpa [isW] using hevalisW inp (finProdFinEquiv (t, d))
  -- Step 3b: build `state` layers `0 .. n` by induction on `n ≤ z`
  have hbuild : ∀ (n : ℕ), n ≤ z →
      ∃ (Cn : DetCirc k (siteArity D z γ v)) (st : Fin (n + 1) → Fin (M + 1) → ℕ),
        Cn.Extends CisW ∧
        (∀ t k, st t k < siteArity D z γ v + Cn.gates.length) ∧
        Cn.gates.length ≤ CisW.gates.length + (M + 1) + n * ((M + 1) * (2 * (D.W_max + 1) + 1)) ∧
        Cn.weights.length = CisW.weights.length ∧
        (∀ inp : Fin (siteArity D z γ v) → Bool, Cn.eval inp = CisW.eval inp) ∧
        (∀ (inp : Fin (siteArity D z γ v) → Bool) (t : Fin (n + 1)) (k : Fin (M + 1)),
          evalGates inp Cn.gates (st t k) = decide (prefOffAux D z γ v inp t.1 e = k.1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨Cbase, row0, hEb, hrow0b, hglb, hwlb, hevb, hrow0ev⟩ :=
        buildArray_exists CisW (M + 1) 1 (fun k _ => decide (0 = k.1)) (fun k C _ => by
          obtain ⟨C', w, hE, hw, hgl, hwl, hev, hwev⟩ :=
            pushGate_exists C (.const (decide (0 = k.1))) trivial
          exact ⟨C', w, hE, hw, by omega, hwl, hev, fun inp => by simpa [evalGate] using hwev inp⟩)
      refine ⟨Cbase, fun _ k => row0 k, hEb, fun _ k => hrow0b k, by simpa using hglb, hwlb, hevb,
        fun inp t k => ?_⟩
      have ht0 : t.1 = 0 := by omega
      rw [ht0, prefOffAux_zero, hrow0ev inp k]
    | succ n ih =>
      intro hn
      obtain ⟨Cn, stn, hEn, hstnb, hgln, hwln, hevn, hstnev⟩ := ih (by omega)
      have hnlt : n < z := by omega
      obtain ⟨Cnext, rowNext, hEnext, hrowb, hglnext, hwlnext, hevnext, hrowev⟩ :=
        buildArray_exists Cn (M + 1) (2 * (D.W_max + 1) + 1)
          (fun k inp => decide (prefOffAux D z γ v inp (n + 1) e = k.1))
          (fun k C hEC => by
            let pairs : List (ℕ × ℕ) := (List.finRange (D.W_max + 1)).filterMap fun d =>
              if hd : d.1 ≤ k.1 then
                some (isW ⟨n, hnlt⟩ d, stn (Fin.last n) ⟨k.1 - d.1, by omega⟩)
              else none
            have hp : ∀ p ∈ pairs,
                p.1 < siteArity D z γ v + C.gates.length ∧
                p.2 < siteArity D z γ v + C.gates.length := by
              intro p hmem
              rcases List.mem_filterMap.mp hmem with ⟨d, _, hsome⟩
              split_ifs at hsome with hd
              · injection hsome with hpeq; subst hpeq
                exact ⟨lt_of_lt_of_le (hisW_lt ⟨n, hnlt⟩ d)
                    (Nat.add_le_add_left (hEC.trans hEn).len_le _),
                  lt_of_lt_of_le (hstnb (Fin.last n) ⟨k.1 - d.1, by omega⟩)
                    (Nat.add_le_add_left hEC.len_le _)⟩
            obtain ⟨C', wOut, hE', hwOut, hgl', hwl', hev', hwev'⟩ := pushOrAndPairs_exists C pairs hp
            have hplen : pairs.length ≤ D.W_max + 1 := by
              simpa [List.length_finRange] using filterMap_length_le _ (List.finRange (D.W_max + 1))
            refine ⟨C', wOut, hE', hwOut, by omega, hwl', hev', fun inp => ?_⟩
            rw [hwev' inp]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            rw [prefOffAux_succ D z γ v inp hnlt e]
            constructor
            · rintro ⟨p, hmem, hp1, hp2⟩
              rcases List.mem_filterMap.mp hmem with ⟨d, _, hsome⟩
              split_ifs at hsome with hd
              · injection hsome with hpeq; subst hpeq
                rw [(hEC.trans hEn).eval_eq inp (hisW_lt ⟨n, hnlt⟩ d), hisW_eval inp ⟨n, hnlt⟩ d,
                  decide_eq_true_eq] at hp1
                rw [hEC.eval_eq inp (hstnb (Fin.last n) ⟨k.1 - d.1, by omega⟩),
                  hstnev inp (Fin.last n) ⟨k.1 - d.1, by omega⟩, decide_eq_true_eq] at hp2
                dsimp [Fin.last] at hp2; omega
            · intro hsum
              let d0 : Fin (D.W_max + 1) :=
                ⟨wCode D (myCodeOf D z γ v inp ⟨n, hnlt⟩) e,
                  Nat.lt_succ_of_le (wCode_le D _ e)⟩
              have hd0 : d0.1 ≤ k.1 := by dsimp [d0]; omega
              refine ⟨(isW ⟨n, hnlt⟩ d0, stn (Fin.last n) ⟨k.1 - d0.1, by omega⟩), ?_, ?_, ?_⟩
              · exact List.mem_filterMap.mpr ⟨d0, List.mem_finRange d0, by rw [dif_pos hd0]⟩
              · rw [(hEC.trans hEn).eval_eq inp (hisW_lt ⟨n, hnlt⟩ d0), hisW_eval inp ⟨n, hnlt⟩ d0]
                simp [d0]
              · rw [hEC.eval_eq inp (hstnb (Fin.last n) ⟨k.1 - d0.1, by omega⟩),
                  hstnev inp (Fin.last n) ⟨k.1 - d0.1, by omega⟩]
                simp only [Fin.last, decide_eq_true_eq]; dsimp [d0]; omega)
      let st : Fin (n + 2) → Fin (M + 1) → ℕ :=
        fun t k => if h : t.1 < n + 1 then stn ⟨t.1, h⟩ k else rowNext k
      refine ⟨Cnext, st, hEnext.trans hEn, ?_, ?_, hwlnext.trans hwln,
        fun inp => (hevnext inp).trans (hevn inp), ?_⟩
      · intro t k; dsimp only [st]; split_ifs with h
        · exact lt_of_lt_of_le (hstnb ⟨t.1, h⟩ k) (Nat.add_le_add_left hEnext.len_le _)
        · exact hrowb k
      · have hmul_step : (n + 1) * ((M + 1) * (2 * (D.W_max + 1) + 1)) =
            n * ((M + 1) * (2 * (D.W_max + 1) + 1)) + (M + 1) * (2 * (D.W_max + 1) + 1) := by ring
        omega
      · intro inp t k; dsimp only [st]; split_ifs with h
        · rw [hEnext.eval_eq inp (hstnb ⟨t.1, h⟩ k), hstnev inp ⟨t.1, h⟩ k]
        · have ht : t.1 = n + 1 := by omega
          rw [ht, hrowev inp k]
  obtain ⟨Cz, stz, hEz, hstzb, hglz, hwlz, hevz, hstzev⟩ := hbuild z le_rfl
  refine ⟨Cz, stz, hEz.trans hEisW, hstzb, ?_, hwlz.trans hwlisW,
    fun inp => (hevz inp).trans (hevisW inp), hstzev⟩
  have hmul : z * (D.W_max + 1) * Bbool = z * ((D.W_max + 1) * Bbool) := by ring
  dsimp only [M, Bbool] at *
  omega

/-- Stage 3 (all 8 edges): build `state : Fin 8 → Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ`. -/
private lemma stage3_all_states_exists {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (C0 : DetCirc k (siteArity D z γ v)) :
    ∃ (C1 : DetCirc k (siteArity D z γ v))
      (state : Fin 8 → Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ),
      C1.Extends C0 ∧
      (∀ e t k, state e t k < siteArity D z γ v + C1.gates.length) ∧
      C1.gates.length ≤ C0.gates.length +
        8 * (z * ((D.W_max + 1) * (2 ^ D.r_tree * (D.r_tree + 2) + 1)) +
          (D.W_max * z + 1) + z * ((D.W_max * z + 1) * (2 * (D.W_max + 1) + 1))) ∧
      C1.weights.length = C0.weights.length ∧
      (∀ inp : Fin (siteArity D z γ v) → Bool, C1.eval inp = C0.eval inp) ∧
      (∀ (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8)
          (t : Fin (z + 1)) (k : Fin (D.W_max * z + 1)),
        evalGates inp C1.gates (state e t k) = decide (prefOffAux D z γ v inp t.1 e = k.1)) := by
  let dG := z * ((D.W_max + 1) * (2 ^ D.r_tree * (D.r_tree + 2) + 1)) +
    (D.W_max * z + 1) + z * ((D.W_max * z + 1) * (2 * (D.W_max + 1) + 1))
  have hloop : ∀ (m : ℕ) (hm : m ≤ 8),
      ∃ (Cm : DetCirc k (siteArity D z γ v))
        (st : (e : Fin m) → Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ),
        Cm.Extends C0 ∧
        (∀ e t k, st e t k < siteArity D z γ v + Cm.gates.length) ∧
        Cm.gates.length ≤ C0.gates.length + m * dG ∧
        Cm.weights.length = C0.weights.length ∧
        (∀ inp : Fin (siteArity D z γ v) → Bool, Cm.eval inp = C0.eval inp) ∧
        (∀ (inp : Fin (siteArity D z γ v) → Bool) (e : Fin m)
            (t : Fin (z + 1)) (k : Fin (D.W_max * z + 1)),
          evalGates inp Cm.gates (st e t k) =
            decide (prefOffAux D z γ v inp t.1 ⟨e.1, lt_of_lt_of_le e.2 hm⟩ = k.1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨C0, fun e => Fin.elim0 e, DetCirc.Extends.refl C0, fun e => Fin.elim0 e,
        by simp, rfl, fun _ => rfl, fun _ e => Fin.elim0 e⟩
    | succ m ih =>
      intro hm
      obtain ⟨Cm, stm, hEm, hstmb, hglm, hwlm, hevm, hstmev⟩ := ih (by omega)
      obtain ⟨Cnext, stNew, hEnext, hstNewb, hglnext, hwlnext, hevnext, hstNewev⟩ :=
        stage3_edge_state_exists D z γ v ⟨m, by omega⟩ Cm
      let st : Fin (m + 1) → Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ :=
        fun e t k => if h : e.1 < m then stm ⟨e.1, h⟩ t k else stNew t k
      refine ⟨Cnext, st, hEnext.trans hEm, ?_, ?_, hwlnext.trans hwlm,
        fun inp => (hevnext inp).trans (hevm inp), ?_⟩
      · intro e t k; dsimp only [st]; split_ifs with h
        · exact lt_of_lt_of_le (hstmb ⟨e.1, h⟩ t k) (Nat.add_le_add_left hEnext.len_le _)
        · exact hstNewb t k
      · simp only [Nat.succ_mul]; omega
      · intro inp e t k; dsimp only [st]; split_ifs with h
        · rw [hEnext.eval_eq inp (hstmb ⟨e.1, h⟩ t k), hstmev inp ⟨e.1, h⟩ t k]
        · have he : (⟨e.1, by omega⟩ : Fin 8) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [he, hstNewev inp t k]
  exact hloop 8 le_rfl

/-- Stage 4: at `v = 5`, enforce `ceilDiv (totUse e) z = g e` for all `e : Fin 8`. -/
private lemma stage4_meanOk_exists {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (C0 : DetCirc k (siteArity D z γ v))
    (state : Fin 8 → Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ)
    (hstate_lt : ∀ e t k, state e t k < siteArity D z γ v + C0.gates.length)
    (hstate_ev : ∀ (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8)
      (t : Fin (z + 1)) (k : Fin (D.W_max * z + 1)),
      evalGates inp C0.gates (state e t k) = decide (prefOffAux D z γ v inp t.1 e = k.1)) :
    ∃ C1 : DetCirc k (siteArity D z γ v),
      C1.Extends C0 ∧
      C1.gates.length ≤ C0.gates.length + 8 * (D.W_max * z + 2) ∧
      C1.weights.length ≤ C0.weights.length + 8 ∧
      (∀ inp : Fin (siteArity D z γ v) → Bool,
        C1.eval inp =
          (if v = 5 → ∀ e : Fin 8, ceilDiv (prefOffAux D z γ v inp z e) z = (eGad D γ).1 e
            then (1 : k) else 0) * C0.eval inp) := by
  by_cases hv5 : v = 5
  · let M := D.W_max * z
    let fac (e : Fin 8) (inp : Fin (siteArity D z γ v) → Bool) : k :=
      if ceilDiv (prefOffAux D z γ v inp z e) z = (eGad D γ).1 e then 1 else 0
    obtain ⟨C1, hE1, hgl1, hwl1, hev1⟩ :=
      addWeightsFin_exists C0 8 (M + 2) 1 fac (fun e C hEC => by
        let ks := (List.finRange (M + 1)).filter (fun k => decide (ceilDiv k.1 z = (eGad D γ).1 e))
        let ws := ks.map (fun k => state e (Fin.last z) k)
        have hws : ∀ w ∈ ws, w < siteArity D z γ v + C.gates.length := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
          exact lt_of_lt_of_le (hstate_lt e (Fin.last z) k) (Nat.add_le_add_left hEC.len_le _)
        obtain ⟨C', wOk, hE', hwOk, hgl', hwl', hev', hwev'⟩ := pushOrList_exists C ws hws
        obtain ⟨C'', hE'', hgl'', hwl'', hev''⟩ := pushPin_exists C' wOk hwOk true
        have hwslen : ws.length ≤ M + 1 := by
          calc ws.length = ks.length := List.length_map _
            _ ≤ (List.finRange (M + 1)).length := List.length_filter_le _ _
            _ = M + 1 := List.length_finRange
        refine ⟨C'', hE''.trans hE', by omega, by omega, fun inp => ?_⟩
        rw [hev'' inp, hev' inp, hwev' inp]
        congr 1
        dsimp only [fac]
        refine if_congr ?_ rfl rfl
        simp only [ws, ks, List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange,
          true_and, Function.comp_apply, decide_eq_true_eq]
        constructor
        · rintro ⟨k, hceil, hst⟩
          rw [hEC.eval_eq inp (hstate_lt e (Fin.last z) k), hstate_ev inp e (Fin.last z) k,
            decide_eq_true_eq] at hst
          dsimp [Fin.last] at hst; rw [hst]; exact hceil
        · intro hceil
          let k0 : Fin (M + 1) :=
            ⟨prefOffAux D z γ v inp z e, Nat.lt_succ_of_le (prefOffAux_le D z γ v inp z e)⟩
          refine ⟨k0, hceil, ?_⟩
          rw [hEC.eval_eq inp (hstate_lt e (Fin.last z) k0), hstate_ev inp e (Fin.last z) k0]
          simp [Fin.last, k0])
    refine ⟨C1, hE1, hgl1, by simpa using hwl1, fun inp => ?_⟩
    rw [hev1 inp]; congr 1
    dsimp only [fac]; rw [prod_ite_one_zero]
    refine if_congr ⟨fun h _ => h, fun h => h hv5⟩ rfl rfl
  · refine ⟨C0, DetCirc.Extends.refl C0, by omega, by omega, fun inp => ?_⟩
    rw [if_pos (fun h => absurd h hv5), one_mul]

/-- Prefix-OR over a one-hot array `st : Fin (M + 1) → ℕ`: computes `decide (tot ≤ k)` in `M` gates. -/
private lemma buildPrefOr_exists {K : Type} [Field K] {nExt M : ℕ}
    (C0 : DetCirc K nExt) (st : Fin (M + 1) → ℕ)
    (hst_lt : ∀ k, st k < nExt + C0.gates.length)
    (tot : (Fin nExt → Bool) → ℕ)
    (hst_ev : ∀ (x : Fin nExt → Bool) (k : Fin (M + 1)),
      evalGates x C0.gates (st k) = decide (tot x = k.1)) :
    ∃ (C1 : DetCirc K nExt) (po : Fin (M + 1) → ℕ),
      C1.Extends C0 ∧
      (∀ k, po k < nExt + C1.gates.length) ∧
      C1.gates.length ≤ C0.gates.length + M ∧
      C1.weights.length = C0.weights.length ∧
      (∀ x : Fin nExt → Bool, C1.eval x = C0.eval x) ∧
      (∀ (x : Fin nExt → Bool) (k : Fin (M + 1)),
        evalGates x C1.gates (po k) = decide (tot x ≤ k.1)) := by
  have hrec : ∀ (n : ℕ), n ≤ M →
      ∃ (Cn : DetCirc K nExt) (po : Fin (n + 1) → ℕ),
        Cn.Extends C0 ∧
        (∀ k, po k < nExt + Cn.gates.length) ∧
        Cn.gates.length ≤ C0.gates.length + n ∧
        Cn.weights.length = C0.weights.length ∧
        (∀ x : Fin nExt → Bool, Cn.eval x = C0.eval x) ∧
        (∀ (x : Fin nExt → Bool) (k : Fin (n + 1)),
          evalGates x Cn.gates (po k) = decide (tot x ≤ k.1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨C0, fun _ => st ⟨0, Nat.zero_lt_succ M⟩, DetCirc.Extends.refl C0,
        fun _ => hst_lt _, by simp, rfl, fun _ => rfl, fun x k => ?_⟩
      have hk0 : k.1 = 0 := by omega
      rw [hk0, hst_ev x ⟨0, Nat.zero_lt_succ M⟩]
      apply Bool.eq_iff_iff.mpr; simp
    | succ n ih =>
      intro hn
      obtain ⟨Cn, pon, hEn, hponb, hgln, hwln, hevn, hponev⟩ := ih (by omega)
      have hst1 : st ⟨n + 1, Nat.lt_succ_of_le hn⟩ < nExt + Cn.gates.length :=
        lt_of_lt_of_le (hst_lt _) (Nat.add_le_add_left hEn.len_le _)
      obtain ⟨Cnext, wNew, hEnext, hwNew, hglnext, hwlnext, hevnext, hwevnext⟩ :=
        pushGate_exists Cn (.binary (· || ·) (pon (Fin.last n)) (st ⟨n + 1, Nat.lt_succ_of_le hn⟩))
          ⟨hponb (Fin.last n), hst1⟩
      let po : Fin (n + 2) → ℕ := fun k => if h : k.1 < n + 1 then pon ⟨k.1, h⟩ else wNew
      refine ⟨Cnext, po, hEnext.trans hEn, ?_, by omega, hwlnext.trans hwln,
        fun x => (hevnext x).trans (hevn x), ?_⟩
      · intro k; dsimp only [po]; split_ifs with h
        · exact lt_of_lt_of_le (hponb ⟨k.1, h⟩) (Nat.add_le_add_left hEnext.len_le _)
        · exact hwNew
      · intro x k; dsimp only [po]; split_ifs with h
        · rw [hEnext.eval_eq x (hponb ⟨k.1, h⟩), hponev x ⟨k.1, h⟩]
        · have hk : k.1 = n + 1 := by omega
          rw [hk, hwevnext x]; dsimp only [evalGate]
          rw [hponev x (Fin.last n), hEn.eval_eq x (hst_lt _), hst_ev x _]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.last]
          omega
  exact hrec M le_rfl

/-- Stage 5: pin unused payload bits `totUse e ≤ idx` to `false` at endpoint `(ePerm e).1 = v`. -/
private lemma stage5_pinOk_exists {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (C0 : DetCirc k (siteArity D z γ v))
    (state : Fin 8 → Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ)
    (hstate_lt : ∀ e t k, state e t k < siteArity D z γ v + C0.gates.length)
    (hstate_ev : ∀ (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8)
      (t : Fin (z + 1)) (k : Fin (D.W_max * z + 1)),
      evalGates inp C0.gates (state e t k) = decide (prefOffAux D z γ v inp t.1 e = k.1)) :
    ∃ C1 : DetCirc k (siteArity D z γ v),
      C1.Extends C0 ∧
      C1.gates.length ≤ C0.gates.length + 1 + 8 * (D.W_max * z) ∧
      C1.weights.length ≤ C0.weights.length + 8 * ((D.W_max + 8) * z) ∧
      (∀ inp : Fin (siteArity D z γ v) → Bool,
        C1.eval inp =
          (if ∀ (e : Fin 8) (he : (ePerm e).1 = v) (idx : Fin ((eGad D γ).1 e * z)),
              prefOffAux D z γ v inp z e ≤ idx.1 →
              payBit D z γ v inp e (Or.inl he) idx = false then (1 : k) else 0) *
            C0.eval inp) := by
  let M := D.W_max * z
  obtain ⟨Ct, wTrue, hEt, hwTrue, hglt, hwlt, hevt, hwevt⟩ :=
    pushGate_exists C0 (.const true) trivial
  let fac (e : Fin 8) (inp : Fin (siteArity D z γ v) → Bool) : k :=
    if ∀ (he : (ePerm e).1 = v) (idx : Fin ((eGad D γ).1 e * z)),
      prefOffAux D z γ v inp z e ≤ idx.1 →
      payBit D z γ v inp e (Or.inl he) idx = false then 1 else 0
  obtain ⟨C1, hE1, hgl1, hwl1, hev1⟩ :=
    addWeightsFin_exists Ct 8 M ((D.W_max + 8) * z) fac (fun e C hEC => by
      by_cases he : (ePerm e).1 = v
      · have hst_ltC : ∀ m : Fin (M + 1),
            state e (Fin.last z) m < siteArity D z γ v + C.gates.length := fun m =>
          lt_of_lt_of_le (hstate_lt e (Fin.last z) m)
            (Nat.add_le_add_left (hEC.trans hEt).len_le _)
        have hst_evC : ∀ (inp : Fin (siteArity D z γ v) → Bool) (m : Fin (M + 1)),
            evalGates inp C.gates (state e (Fin.last z) m) =
              decide (prefOffAux D z γ v inp z e = m.1) := by
          intro inp m
          rw [(hEC.trans hEt).eval_eq inp (hstate_lt e (Fin.last z) m),
            hstate_ev inp e (Fin.last z) m]
          rfl
        obtain ⟨Cpo, po, hEpo, hpob, hglpo, hwlpo, hevpo, hpoev⟩ :=
          buildPrefOr_exists C (fun m => state e (Fin.last z) m) hst_ltC
            (fun inp => prefOffAux D z γ v inp z e) hst_evC
        let facIdx (idx : Fin ((eGad D γ).1 e * z)) (inp : Fin (siteArity D z γ v) → Bool) : k :=
          if prefOffAux D z γ v inp z e ≤ idx.1 →
            payBit D z γ v inp e (Or.inl he) idx = false then 1 else 0
        obtain ⟨C', hE', hgl', hwl', hev'⟩ :=
          addWeightsFin_exists Cpo ((eGad D γ).1 e * z) 0 1 facIdx (fun idx Ccur hEcur => by
            let wGe : ℕ := if hle : idx.1 ≤ M then po ⟨idx.1, Nat.lt_succ_of_le hle⟩ else wTrue
            have hwGe : wGe < siteArity D z γ v + Ccur.gates.length := by
              dsimp only [wGe]; split_ifs with hle
              · exact lt_of_lt_of_le (hpob _) (Nat.add_le_add_left hEcur.len_le _)
              · exact lt_of_lt_of_le hwTrue
                  (Nat.add_le_add_left (hEcur.trans (hEpo.trans hEC)).len_le _)
            have hwPay : payWireIdx D z γ v e idx < siteArity D z γ v + Ccur.gates.length :=
              lt_of_lt_of_le (payWireIdx_lt D z γ v e (Or.inl he) idx) (Nat.le_add_right _ _)
            obtain ⟨Cnext, hEn, hgln, hwln, hevn⟩ :=
              pushNotBothWeight_exists Ccur wGe (payWireIdx D z γ v e idx) hwGe hwPay
            refine ⟨Cnext, hEn, by omega, by omega, fun inp => ?_⟩
            rw [hevn inp, evalGates_payWireIdx D z γ v e (Or.inl he) idx]
            congr 1; dsimp only [facIdx]
            refine if_congr (imp_congr_left ?_) rfl rfl
            dsimp only [wGe]; split_ifs with hle
            · rw [hEcur.eval_eq inp (hpob _), hpoev inp _]; simp
            · rw [(hEcur.trans (hEpo.trans hEC)).eval_eq inp hwTrue, hwevt inp]
              have htot : prefOffAux D z γ v inp z e ≤ M := prefOffAux_le D z γ v inp z e
              simp only [evalGate, true_iff]; omega)
        have hge_le : (eGad D γ).1 e ≤ D.W_max + 8 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans (eGad D γ).2
        have hmul_le : (eGad D γ).1 e * z ≤ (D.W_max + 8) * z := Nat.mul_le_mul_right z hge_le
        refine ⟨C', hE'.trans hEpo, by simp at hgl'; omega, by simp at hwl'; omega, fun inp => ?_⟩
        rw [hev' inp, hevpo inp]; congr 1
        dsimp only [fac, facIdx]; rw [prod_ite_one_zero]
        exact if_congr ⟨fun h _ => h, fun h => h he⟩ rfl rfl
      · refine ⟨C, DetCirc.Extends.refl C, by omega, by omega, fun inp => ?_⟩
        have hf : fac e inp = 1 := if_pos (fun h => absurd h he)
        rw [hf, one_mul])
  refine ⟨C1, hE1.trans hEt, by omega, by omega, fun inp => ?_⟩
  rw [hev1 inp, hevt inp]; congr 1
  dsimp only [fac]; rw [prod_ite_one_zero]

/-- Fixed-arity local table `siteAtomFun` feeding `singleAPad` from `D_site` packed bits. -/
private def siteAtomFun {k : Type} [Field k] (D : SingleCopyData k) (v : Fin 6)
    (u : Fin (D.r_tree + D.b_star + 8 * D.W_max) → Bool) : k :=
  let c : ℕ := bitsToNat (fun r : Fin D.r_tree => u ⟨r.1, by omega⟩)
  let x : Fin (if v.1 < 4 then D.b_star else 0) → Bool := fun i =>
    u ⟨D.r_tree + i.1, by have := i.2; split_ifs at this <;> omega⟩
  let wpad : (e : Fin 8) → Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then D.W_max else 0) → Bool :=
    fun e j =>
      u ⟨D.r_tree + D.b_star + e.1 * D.W_max + j.1, by
        have hj := j.2; have he := e.2
        split_ifs at hj
        · have h1 : e.1 * D.W_max + j.1 < (e.1 + 1) * D.W_max := by rw [Nat.add_mul, one_mul]; omega
          have h2 : (e.1 + 1) * D.W_max ≤ 8 * D.W_max := Nat.mul_le_mul_right _ (by omega)
          omega
        · omega⟩
  singleAPad D c v x wpad

/-- Stage 6: route payload bits and multiply all `z` copies of `singleAPad`. -/
private lemma stage6_body_exists {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) (C0 : DetCirc k (siteArity D z γ v))
    (state : Fin 8 → Fin (z + 1) → Fin (D.W_max * z + 1) → ℕ)
    (hstate_lt : ∀ e t k, state e t k < siteArity D z γ v + C0.gates.length)
    (hstate_ev : ∀ (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8)
      (t : Fin (z + 1)) (k : Fin (D.W_max * z + 1)),
      evalGates inp C0.gates (state e t k) = decide (prefOffAux D z γ v inp t.1 e = k.1)) :
    let D_site := D.r_tree + D.b_star + 8 * D.W_max
    ∃ C1 : DetCirc k (siteArity D z γ v),
      C1.Extends C0 ∧
      C1.gates.length ≤ C0.gates.length + 1 +
        z * ((8 * D.W_max) * (2 * (D.W_max * z + 1) + 1) + 2 ^ D_site * (D_site + 1)) ∧
      C1.weights.length ≤ C0.weights.length + z * 2 ^ D_site ∧
      (∀ inp : Fin (siteArity D z γ v) → Bool,
        C1.eval inp =
          (∏ t : Fin z,
            singleAPad D (myCodeOf D z γ v inp t) v
              (extBlockOf D z γ v inp t) (routedPayOf D z γ v inp t)) *
            C0.eval inp) := by
  intro D_site
  let M := D.W_max * z
  obtain ⟨Cf, wFalse, hEf, hwFalse, hglf, hwlf, hevf, hwevf⟩ :=
    pushGate_exists C0 (.const false) trivial
  let fac (t : Fin z) (inp : Fin (siteArity D z γ v) → Bool) : k :=
    singleAPad D (myCodeOf D z γ v inp t) v (extBlockOf D z γ v inp t) (routedPayOf D z γ v inp t)
  let dG_copy := (8 * D.W_max) * (2 * (M + 1) + 1) + 2 ^ D_site * (D_site + 1)
  obtain ⟨C1, hE1, hgl1, hwl1, hev1⟩ :=
    addWeightsFin_exists Cf z dG_copy (2 ^ D_site) fac (fun t C hEC => by
      -- Build `routedFlat : Fin (8 * D.W_max) → ℕ` for copy `t`
      obtain ⟨Crt, routedFlat, hErt, hrtb, hglrt, hwlrt, hevrt, hrtev⟩ :=
        buildArray_exists C (8 * D.W_max) (2 * (M + 1) + 1)
          (fun p inp =>
            let ej := finProdFinEquiv.symm p
            if he : (ePerm ej.1).1 = v ∨ (ePerm ej.1).2 = v then
              if hlt : prefOffAux D z γ v inp t.1 ej.1 + ej.2.1 < (eGad D γ).1 ej.1 * z then
                payBit D z γ v inp ej.1 he ⟨prefOffAux D z γ v inp t.1 ej.1 + ej.2.1, hlt⟩
              else false
            else false)
          (fun p Ccur hEcur => by
            let ej := finProdFinEquiv.symm p
            let e := ej.1
            let j := ej.2
            by_cases he : (ePerm e).1 = v ∨ (ePerm e).2 = v
            · let pairs : List (ℕ × ℕ) := (List.finRange (M + 1)).filterMap fun m =>
                if hlt : m.1 + j.1 < (eGad D γ).1 e * z then
                  some (state e ⟨t.1, Nat.lt_succ_of_lt t.2⟩ m, payWireIdx D z γ v e ⟨m.1 + j.1, hlt⟩)
                else none
              have hp : ∀ pr ∈ pairs,
                  pr.1 < siteArity D z γ v + Ccur.gates.length ∧
                  pr.2 < siteArity D z γ v + Ccur.gates.length := by
                intro pr hmem
                rcases List.mem_filterMap.mp hmem with ⟨m, _, hsome⟩
                split_ifs at hsome with hlt
                · injection hsome with hpeq; subst hpeq
                  exact ⟨lt_of_lt_of_le (hstate_lt e ⟨t.1, Nat.lt_succ_of_lt t.2⟩ m)
                      (Nat.add_le_add_left (hEcur.trans (hEC.trans hEf)).len_le _),
                    lt_of_lt_of_le (payWireIdx_lt D z γ v e he ⟨m.1 + j.1, hlt⟩)
                      (Nat.le_add_right _ _)⟩
              obtain ⟨C', wOut, hE', hwOut, hgl', hwl', hev', hwev'⟩ :=
                pushOrAndPairs_exists Ccur pairs hp
              have hplen : pairs.length ≤ M + 1 := by
                simpa [List.length_finRange] using filterMap_length_le _ (List.finRange (M + 1))
              refine ⟨C', wOut, hE', hwOut, by omega, hwl', hev', fun inp => ?_⟩
              rw [hwev' inp, dif_pos he]
              apply Bool.eq_iff_iff.mpr
              simp only [List.any_eq_true, Bool.and_eq_true]
              constructor
              · rintro ⟨pr, hmem, h1, h2⟩
                rcases List.mem_filterMap.mp hmem with ⟨m, _, hsome⟩
                split_ifs at hsome with hlt
                · injection hsome with hpeq; subst hpeq
                  rw [(hEcur.trans (hEC.trans hEf)).eval_eq inp (hstate_lt e _ m),
                    hstate_ev inp e _ m, decide_eq_true_eq] at h1
                  rw [evalGates_payWireIdx D z γ v e he ⟨m.1 + j.1, hlt⟩] at h2
                  dsimp only at h1
                  have hlt' : prefOffAux D z γ v inp t.1 e + j.1 < (eGad D γ).1 e * z := by
                    rw [h1]; exact hlt
                  rw [dif_pos hlt']
                  have heqIdx : (⟨prefOffAux D z γ v inp t.1 e + j.1, hlt'⟩ : Fin ((eGad D γ).1 e * z)) =
                      ⟨m.1 + j.1, hlt⟩ := Fin.ext (by dsimp; omega)
                  rw [heqIdx]; exact h2
              · intro hrhs
                split_ifs at hrhs with hlt
                · let m0 : Fin (M + 1) :=
                    ⟨prefOffAux D z γ v inp t.1 e,
                      Nat.lt_succ_of_le (prefOffAux_le D z γ v inp t.1 e)⟩
                  have hlt0 : m0.1 + j.1 < (eGad D γ).1 e * z := hlt
                  refine ⟨(state e ⟨t.1, Nat.lt_succ_of_lt t.2⟩ m0,
                    payWireIdx D z γ v e ⟨m0.1 + j.1, hlt0⟩), ?_, ?_, ?_⟩
                  · exact List.mem_filterMap.mpr ⟨m0, List.mem_finRange m0, by rw [dif_pos hlt0]⟩
                  · rw [(hEcur.trans (hEC.trans hEf)).eval_eq inp (hstate_lt e _ m0),
                      hstate_ev inp e _ m0]
                    simp [m0]
                  · rw [evalGates_payWireIdx D z γ v e he ⟨m0.1 + j.1, hlt0⟩]; exact hrhs
            · refine ⟨Ccur, wFalse, DetCirc.Extends.refl Ccur,
                lt_of_lt_of_le hwFalse (Nat.add_le_add_left (hEcur.trans hEC).len_le _),
                by omega, rfl, fun _ => rfl, fun inp => ?_⟩
              rw [(hEcur.trans hEC).eval_eq inp hwFalse, hwevf inp, dif_neg he]; rfl)
      let atomWires (p : Fin D_site) : ℕ :=
        if h1 : p.1 < D.r_tree then myCodeWireIdx D z γ v t ⟨p.1, h1⟩
        else if h2 : p.1 < D.r_tree + D.b_star then
          if hv : v.1 < 4 then extBlockWireIdx D z t ⟨p.1 - D.r_tree, by omega⟩
          else wFalse
        else
          if hw0 : 0 < D.W_max then
            let q := p.1 - (D.r_tree + D.b_star)
            have hq : q < 8 * D.W_max := by omega
            let e : Fin 8 := ⟨q / D.W_max, (Nat.div_lt_iff_lt_mul hw0).mpr hq⟩
            let j : Fin D.W_max := ⟨q % D.W_max, Nat.mod_lt q hw0⟩
            routedFlat (finProdFinEquiv (e, j))
          else wFalse
      have hatom_lt : ∀ p : Fin D_site, atomWires p < siteArity D z γ v + Crt.gates.length := by
        intro p; dsimp only [atomWires]
        split_ifs with h1 h2 hv hw0
        · exact lt_of_lt_of_le (myCodeWireIdx_lt D z γ v t _) (Nat.le_add_right _ _)
        · exact lt_of_lt_of_le (extBlockWireIdx_lt D z γ v hv t _) (Nat.le_add_right _ _)
        · exact lt_of_lt_of_le hwFalse (Nat.add_le_add_left (hErt.trans hEC).len_le _)
        · exact hrtb _
        · exact lt_of_lt_of_le hwFalse (Nat.add_le_add_left (hErt.trans hEC).len_le _)
      obtain ⟨Ctab, hEtab, hgltab, hwltab, hevtab⟩ :=
        pushTable_exists Crt atomWires hatom_lt (siteAtomFun D v)
      refine ⟨Ctab, hEtab.trans hErt, by omega, by omega, fun inp => ?_⟩
      rw [hevtab inp, hevrt inp]; congr 1
      unfold siteAtomFun fac
      have hc : bitsToNat (fun r : Fin D.r_tree => evalGates inp Crt.gates (atomWires ⟨r.1, by omega⟩)) =
          myCodeOf D z γ v inp t := by
        unfold myCodeOf; congr 1; funext r
        dsimp only [atomWires]; rw [dif_pos r.2]
        exact evalGates_myCodeWireIdx D z γ v t r Crt.gates inp
      have hx : (fun i : Fin (if v.1 < 4 then D.b_star else 0) =>
            evalGates inp Crt.gates (atomWires ⟨D.r_tree + i.1, by have := i.2; split_ifs at this <;> omega⟩)) =
          extBlockOf D z γ v inp t := by
        funext i
        have hi := i.2
        by_cases hv : v.1 < 4
        · simp only [if_pos hv] at hi
          dsimp only [atomWires]
          rw [dif_neg (by omega), dif_pos (by omega), dif_pos hv]
          have hsub : (⟨D.r_tree + i.1 - D.r_tree, by omega⟩ : Fin D.b_star) = ⟨i.1, hi⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hsub]
          exact evalGates_extBlockWireIdx D z γ v hv t i Crt.gates inp
        · simp only [if_neg hv] at hi; omega
      have hwpad : (fun (e : Fin 8) (j : Fin (if (ePerm e).1 = v ∨ (ePerm e).2 = v then D.W_max else 0)) =>
            evalGates inp Crt.gates (atomWires ⟨D.r_tree + D.b_star + e.1 * D.W_max + j.1, by
              have hj := j.2; have he := e.2
              split_ifs at hj
              · have h1 : e.1 * D.W_max + j.1 < (e.1 + 1) * D.W_max := by rw [Nat.add_mul, one_mul]; omega
                have h2 : (e.1 + 1) * D.W_max ≤ 8 * D.W_max := Nat.mul_le_mul_right _ (by omega)
                omega
              · omega⟩)) =
          routedPayOf D z γ v inp t := by
        funext e j
        have hj := j.2
        by_cases he : (ePerm e).1 = v ∨ (ePerm e).2 = v
        · simp only [if_pos he] at hj
          have hw0 : 0 < D.W_max := by omega
          dsimp only [atomWires]
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos hw0]
          have hqeq : D.r_tree + D.b_star + e.1 * D.W_max + j.1 - (D.r_tree + D.b_star) =
              j.1 + e.1 * D.W_max := by omega
          have hdiv : (D.r_tree + D.b_star + e.1 * D.W_max + j.1 - (D.r_tree + D.b_star)) / D.W_max = e.1 := by
            rw [hqeq, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt hj, zero_add]
          have hmod : (D.r_tree + D.b_star + e.1 * D.W_max + j.1 - (D.r_tree + D.b_star)) % D.W_max = j.1 := by
            rw [hqeq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
          have hqlt : D.r_tree + D.b_star + e.1 * D.W_max + j.1 - (D.r_tree + D.b_star) < 8 * D.W_max := by
            rw [hqeq]
            have h1 : j.1 + e.1 * D.W_max < (e.1 + 1) * D.W_max := by rw [Nat.add_mul, one_mul]; omega
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ e.2)
          have heEq : (⟨(D.r_tree + D.b_star + e.1 * D.W_max + j.1 - (D.r_tree + D.b_star)) / D.W_max,
              (Nat.div_lt_iff_lt_mul hw0).mpr hqlt⟩ : Fin 8) = e :=
            Fin.ext hdiv
          have hjEq : (⟨(D.r_tree + D.b_star + e.1 * D.W_max + j.1 - (D.r_tree + D.b_star)) % D.W_max,
              Nat.mod_lt _ hw0⟩ : Fin D.W_max) = ⟨j.1, hj⟩ := Fin.ext hmod
          have hrt := hrtev inp (finProdFinEquiv (e, ⟨j.1, hj⟩))
          dsimp only at hrt
          rw [Equiv.symm_apply_apply] at hrt
          rw [heEq, hjEq, hrt, dif_pos he]
          unfold routedPayOf
          rw [dif_pos he]
        · simp only [if_neg he] at hj; omega
      rw [hc, hx, hwpad])
  refine ⟨C1, hE1.trans hEf, ?_, by omega, fun inp => ?_⟩
  · dsimp only [dG_copy, M] at *; omega
  · rw [hev1 inp, hevf inp]

/-- Upper bound on `siteArity D z γ v` linear in `z`. -/
private lemma siteArity_le {k : Type} [Field k] (D : SingleCopyData k) (z : ℕ)
    (γ : Fin (numGad D)) (v : Fin 6) :
    siteArity D z γ v ≤ (D.b_star + D.W_max + 8 + 5 * D.r_tree) * z := by
  have hext : extBits D z v ≤ D.b_star * z := by
    dsimp [extBits]; split_ifs <;> omega
  have hedge : ∀ e : Fin 8, edgeLen D z γ v e ≤ gadBundles D γ e * z := by
    intro e; dsimp [edgeLen]; split_ifs <;> omega
  have hsum_gad : ∑ e : Fin 8, gadBundles D γ e ≤ D.W_max + 8 + 5 * D.r_tree := by
    dsimp only [gadBundles]
    rw [Finset.sum_add_distrib]
    have htree : ∑ e : Fin 8, (if isTreeEdge e = true then D.r_tree else 0) = 5 * D.r_tree := by
      rw [Fin.sum_univ_eight]; simp [isTreeEdge]; ring
    rw [htree]
    exact Nat.add_le_add_right (eGad D γ).2 _
  have hsum8 : edgeLen D z γ v 0 + (edgeLen D z γ v 1 + (edgeLen D z γ v 2 + (edgeLen D z γ v 3 +
      (edgeLen D z γ v 4 + (edgeLen D z γ v 5 + (edgeLen D z γ v 6 + edgeLen D z γ v 7)))))) ≤
      (D.W_max + 8 + 5 * D.r_tree) * z := by
    calc edgeLen D z γ v 0 + (edgeLen D z γ v 1 + (edgeLen D z γ v 2 + (edgeLen D z γ v 3 +
          (edgeLen D z γ v 4 + (edgeLen D z γ v 5 + (edgeLen D z γ v 6 + edgeLen D z γ v 7))))))
        ≤ gadBundles D γ 0 * z + (gadBundles D γ 1 * z + (gadBundles D γ 2 * z +
          (gadBundles D γ 3 * z + (gadBundles D γ 4 * z + (gadBundles D γ 5 * z +
          (gadBundles D γ 6 * z + gadBundles D γ 7 * z)))))) := by
          have := hedge 0; have := hedge 1; have := hedge 2; have := hedge 3
          have := hedge 4; have := hedge 5; have := hedge 6; have := hedge 7
          omega
      _ = (∑ e : Fin 8, gadBundles D γ e) * z := by
          rw [Fin.sum_univ_eight]; ring
      _ ≤ (D.W_max + 8 + 5 * D.r_tree) * z := Nat.mul_le_mul_right z hsum_gad
  dsimp only [siteArity]
  calc extBits D z v + (edgeLen D z γ v 0 + (edgeLen D z γ v 1 + (edgeLen D z γ v 2 +
        (edgeLen D z γ v 3 + (edgeLen D z γ v 4 + (edgeLen D z γ v 5 +
        (edgeLen D z γ v 6 + edgeLen D z γ v 7)))))))
      ≤ D.b_star * z + (D.W_max + 8 + 5 * D.r_tree) * z := Nat.add_le_add hext hsum8
    _ = (D.b_star + D.W_max + 8 + 5 * D.r_tree) * z := by ring

/-- Pure arithmetic lemma combining the 6 stage gate/weight/arity bounds into `C_loc * z ^ 2`. -/
private lemma locTab_size_arith (b_star W_max r_tree z g6 w6 arity : ℕ) (hz : 1 ≤ z)
    (hG : g6 ≤ z * (2 ^ r_tree * (r_tree + 2) + 1) +
        8 * (z * ((W_max + 1) * (2 ^ r_tree * (r_tree + 2) + 1)) + (W_max * z + 1) +
          z * ((W_max * z + 1) * (2 * (W_max + 1) + 1))) +
        8 * (W_max * z + 2) + (1 + 8 * (W_max * z)) +
        (1 + z * ((8 * W_max) * (2 * (W_max * z + 1) + 1) +
          2 ^ (r_tree + b_star + 8 * W_max) * (r_tree + b_star + 8 * W_max + 1))))
    (hW : w6 ≤ 8 * (r_tree * z) + z + 8 + 8 * ((W_max + 8) * z) +
        z * 2 ^ (r_tree + b_star + 8 * W_max))
    (hA : arity ≤ (b_star + W_max + 8 + 5 * r_tree) * z) :
    let Bbool := 2 ^ r_tree * (r_tree + 2) + 1
    let D_site := r_tree + b_star + 8 * W_max
    let Btab := 2 ^ D_site * (D_site + 1)
    let cG := Bbool +
      8 * ((W_max + 1) * Bbool + (W_max + 1) + (W_max + 1) * (2 * (W_max + 1) + 1)) +
      8 * (W_max + 2) + (1 + 8 * W_max) +
      (1 + (8 * W_max) * (2 * (W_max + 1) + 1) + Btab)
    let cW := 8 * r_tree + 1 + 8 + 8 * (W_max + 8) + 2 ^ D_site
    let cA := b_star + W_max + 8 + 5 * r_tree
    11 * g6 + 10 * w6 + arity ≤ (11 * cG + 10 * cW + cA) * z ^ 2 := by
  intro Bbool D_site Btab cG cW cA
  have hz1 : 1 ≤ z ^ 2 := by
    calc 1 = 1 * 1 := by rfl
      _ ≤ z * z := Nat.mul_le_mul hz hz
      _ = z ^ 2 := (sq z).symm
  have hzz : z ≤ z ^ 2 := by
    calc z = z * 1 := (mul_one z).symm
      _ ≤ z * z := Nat.mul_le_mul_left z hz
      _ = z ^ 2 := (sq z).symm
  have hM1 : W_max * z + 1 ≤ (W_max + 1) * z := by rw [Nat.add_mul, one_mul]; omega
  have hM2 : W_max * z + 2 ≤ (W_max + 2) * z := by
    rw [Nat.add_mul]; have : 2 ≤ 2 * z := by omega
    omega
  have hG2 : z * Bbool ≤ Bbool * z ^ 2 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hzz
  have hG3 : 8 * (z * ((W_max + 1) * Bbool) + (W_max * z + 1) +
      z * ((W_max * z + 1) * (2 * (W_max + 1) + 1))) ≤
      8 * ((W_max + 1) * Bbool + (W_max + 1) + (W_max + 1) * (2 * (W_max + 1) + 1)) * z ^ 2 := by
    have h1 : z * ((W_max + 1) * Bbool) ≤ ((W_max + 1) * Bbool) * z ^ 2 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hzz
    have h2 : W_max * z + 1 ≤ (W_max + 1) * z ^ 2 :=
      hM1.trans (Nat.mul_le_mul_left _ hzz)
    have h3 : z * ((W_max * z + 1) * (2 * (W_max + 1) + 1)) ≤
        ((W_max + 1) * (2 * (W_max + 1) + 1)) * z ^ 2 := by
      calc z * ((W_max * z + 1) * (2 * (W_max + 1) + 1))
          ≤ z * (((W_max + 1) * z) * (2 * (W_max + 1) + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hM1)
        _ = ((W_max + 1) * (2 * (W_max + 1) + 1)) * z ^ 2 := by ring
    calc 8 * (z * ((W_max + 1) * Bbool) + (W_max * z + 1) +
          z * ((W_max * z + 1) * (2 * (W_max + 1) + 1)))
        ≤ 8 * (((W_max + 1) * Bbool) * z ^ 2 + (W_max + 1) * z ^ 2 +
          ((W_max + 1) * (2 * (W_max + 1) + 1)) * z ^ 2) := by omega
      _ = 8 * ((W_max + 1) * Bbool + (W_max + 1) +
          (W_max + 1) * (2 * (W_max + 1) + 1)) * z ^ 2 := by ring
  have hG4 : 8 * (W_max * z + 2) ≤ 8 * (W_max + 2) * z ^ 2 := by
    calc 8 * (W_max * z + 2) ≤ 8 * ((W_max + 2) * z) := Nat.mul_le_mul_left _ hM2
      _ = 8 * (W_max + 2) * z := by ring
      _ ≤ 8 * (W_max + 2) * z ^ 2 := Nat.mul_le_mul_left _ hzz
  have hG5 : 1 + 8 * (W_max * z) ≤ (1 + 8 * W_max) * z ^ 2 := by
    have h1 : 8 * (W_max * z) ≤ 8 * W_max * z ^ 2 := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hzz
    calc 1 + 8 * (W_max * z) ≤ 1 * z ^ 2 + 8 * W_max * z ^ 2 := by omega
      _ = (1 + 8 * W_max) * z ^ 2 := by ring
  have hG6 : 1 + z * ((8 * W_max) * (2 * (W_max * z + 1) + 1) + Btab) ≤
      (1 + (8 * W_max) * (2 * (W_max + 1) + 1) + Btab) * z ^ 2 := by
    have h1 : 2 * (W_max * z + 1) + 1 ≤ (2 * (W_max + 1) + 1) * z := by
      have : 2 * (W_max * z + 1) + 1 = 2 * W_max * z + 3 := by ring
      have : (2 * (W_max + 1) + 1) * z = 2 * W_max * z + 3 * z := by ring
      omega
    have h2 : z * ((8 * W_max) * (2 * (W_max * z + 1) + 1)) ≤
        ((8 * W_max) * (2 * (W_max + 1) + 1)) * z ^ 2 := by
      calc z * ((8 * W_max) * (2 * (W_max * z + 1) + 1))
          ≤ z * ((8 * W_max) * ((2 * (W_max + 1) + 1) * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = ((8 * W_max) * (2 * (W_max + 1) + 1)) * z ^ 2 := by ring
    have h3 : z * Btab ≤ Btab * z ^ 2 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hzz
    calc 1 + z * ((8 * W_max) * (2 * (W_max * z + 1) + 1) + Btab)
        = 1 + (z * ((8 * W_max) * (2 * (W_max * z + 1) + 1)) + z * Btab) := by ring
      _ ≤ 1 * z ^ 2 + (((8 * W_max) * (2 * (W_max + 1) + 1)) * z ^ 2 + Btab * z ^ 2) := by omega
      _ = (1 + (8 * W_max) * (2 * (W_max + 1) + 1) + Btab) * z ^ 2 := by ring
  have hG_tot : g6 ≤ cG * z ^ 2 := by
    have hsum : g6 ≤ Bbool * z ^ 2 +
        8 * ((W_max + 1) * Bbool + (W_max + 1) + (W_max + 1) * (2 * (W_max + 1) + 1)) * z ^ 2 +
        8 * (W_max + 2) * z ^ 2 + (1 + 8 * W_max) * z ^ 2 +
        (1 + (8 * W_max) * (2 * (W_max + 1) + 1) + Btab) * z ^ 2 := by
      dsimp only [Bbool, Btab, D_site] at hG2 hG3 hG4 hG5 hG6 ⊢
      omega
    exact hsum.trans (le_of_eq (by dsimp only [cG]; ring))
  have hW1 : 8 * (r_tree * z) ≤ 8 * r_tree * z ^ 2 := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hzz
  have hW4 : 8 ≤ 8 * z ^ 2 := by
    calc 8 = 8 * 1 := (mul_one 8).symm
      _ ≤ 8 * z ^ 2 := Nat.mul_le_mul_left 8 hz1
  have hW5 : 8 * ((W_max + 8) * z) ≤ 8 * (W_max + 8) * z ^ 2 := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hzz
  have hW6 : z * 2 ^ D_site ≤ 2 ^ D_site * z ^ 2 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hzz
  have hW_tot : w6 ≤ cW * z ^ 2 := by
    have hsum : w6 ≤ 8 * r_tree * z ^ 2 + 1 * z ^ 2 + 8 * z ^ 2 +
        8 * (W_max + 8) * z ^ 2 + 2 ^ D_site * z ^ 2 := by
      dsimp only [D_site] at hW6 ⊢
      omega
    exact hsum.trans (le_of_eq (by dsimp only [cW]; ring))
  have hA_tot : arity ≤ cA * z ^ 2 := hA.trans (Nat.mul_le_mul_left _ hzz)
  calc 11 * g6 + 10 * w6 + arity
      ≤ 11 * (cG * z ^ 2) + 10 * (cW * z ^ 2) + cA * z ^ 2 := by omega
    _ = (11 * cG + 10 * cW + cA) * z ^ 2 := by ring

/-- Uniform `O(z^2)` trivalent network volume bound for every local table `locTab D z γ v`. -/
private lemma locTab_netVol_le {k : Type} [Field k] (D : SingleCopyData k) :
    ∃ C_loc : ℕ, ∀ (z : ℕ), 1 ≤ z → ∀ (γ : Fin (numGad D)) (v : Fin 6),
      netVol k (locTab D z γ v) ≤ C_loc * z ^ 2 := by
  let Bbool := 2 ^ D.r_tree * (D.r_tree + 2) + 1
  let D_site := D.r_tree + D.b_star + 8 * D.W_max
  let Btab := 2 ^ D_site * (D_site + 1)
  let cG := Bbool +
    8 * ((D.W_max + 1) * Bbool + (D.W_max + 1) + (D.W_max + 1) * (2 * (D.W_max + 1) + 1)) +
    8 * (D.W_max + 2) + (1 + 8 * D.W_max) +
    (1 + (8 * D.W_max) * (2 * (D.W_max + 1) + 1) + Btab)
  let cW := 8 * D.r_tree + 1 + 8 + 8 * (D.W_max + 8) + 2 ^ D_site
  let cA := D.b_star + D.W_max + 8 + 5 * D.r_tree
  refine ⟨11 * cG + 10 * cW + cA, fun z hz γ v => ?_⟩
  let C0 := DetCirc.empty k (siteArity D z γ v)
  obtain ⟨C1, _, hgl1, hwl1, hev1⟩ := stage1_treeOk_exists D z γ v C0
  obtain ⟨C2, _, hgl2, hwl2, hev2⟩ := stage2_codeOk_exists D z γ v C1
  obtain ⟨C3, st, _, hst_lt, hgl3, hwl3, hev3, hst_ev⟩ := stage3_all_states_exists D z γ v C2
  obtain ⟨C4, hE4, hgl4, hwl4, hev4⟩ := stage4_meanOk_exists D z γ v C3 st hst_lt hst_ev
  have hst_lt4 : ∀ e t m, st e t m < siteArity D z γ v + C4.gates.length := fun e t m =>
    lt_of_lt_of_le (hst_lt e t m) (Nat.add_le_add_left hE4.len_le _)
  have hst_ev4 : ∀ (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8)
      (t : Fin (z + 1)) (m : Fin (D.W_max * z + 1)),
      evalGates inp C4.gates (st e t m) = decide (prefOffAux D z γ v inp t.1 e = m.1) := by
    intro inp e t m; rw [hE4.eval_eq inp (hst_lt e t m), hst_ev inp e t m]
  obtain ⟨C5, hE5, hgl5, hwl5, hev5⟩ := stage5_pinOk_exists D z γ v C4 st hst_lt4 hst_ev4
  have hst_lt5 : ∀ e t m, st e t m < siteArity D z γ v + C5.gates.length := fun e t m =>
    lt_of_lt_of_le (hst_lt4 e t m) (Nat.add_le_add_left hE5.len_le _)
  have hst_ev5 : ∀ (inp : Fin (siteArity D z γ v) → Bool) (e : Fin 8)
      (t : Fin (z + 1)) (m : Fin (D.W_max * z + 1)),
      evalGates inp C5.gates (st e t m) = decide (prefOffAux D z γ v inp t.1 e = m.1) := by
    intro inp e t m; rw [hE5.eval_eq inp (hst_lt4 e t m), hst_ev4 inp e t m]
  obtain ⟨C6, _, hgl6, hwl6, hev6⟩ := stage6_body_exists D z γ v C5 st hst_lt5 hst_ev5
  have heval_eq : C6.eval = locTab D z γ v := by
    funext inp
    rw [hev6 inp, hev5 inp, hev4 inp, hev3 inp, hev2 inp, hev1 inp, DetCirc.eval_empty]
    simp only [prefOffAux_z]
    have hmul : ∀ (a b c d e : k), e * (d * (c * (b * (a * 1)))) = a * b * c * d * e := by
      intros; ring
    rw [hmul]
    rfl
  have hvol := DetCirc.to_netVol_le C6
  rw [heval_eq] at hvol
  have hC0g : C0.gates.length = 0 := rfl
  have hC0w : C0.weights.length = 0 := rfl
  have hG : C6.gates.length ≤ z * (2 ^ D.r_tree * (D.r_tree + 2) + 1) +
      8 * (z * ((D.W_max + 1) * (2 ^ D.r_tree * (D.r_tree + 2) + 1)) + (D.W_max * z + 1) +
        z * ((D.W_max * z + 1) * (2 * (D.W_max + 1) + 1))) +
      8 * (D.W_max * z + 2) + (1 + 8 * (D.W_max * z)) +
      (1 + z * ((8 * D.W_max) * (2 * (D.W_max * z + 1) + 1) +
        2 ^ (D.r_tree + D.b_star + 8 * D.W_max) * (D.r_tree + D.b_star + 8 * D.W_max + 1))) := by
    omega
  have hW : C6.weights.length ≤ 8 * (D.r_tree * z) + z + 8 + 8 * ((D.W_max + 8) * z) +
      z * 2 ^ (D.r_tree + D.b_star + 8 * D.W_max) := by
    omega
  exact hvol.trans (locTab_size_arith D.b_star D.W_max D.r_tree z
    C6.gates.length C6.weights.length (siteArity D z γ v) hz hG hW (siteArity_le D z γ v))

end SimpleOmega94.SixSitesGadget

/-! ## Section 6: Final theorem `solution` matching `SimpleOmega94.six_sites_gadget` -/

theorem solution (k : Type) [Field k]
    (hUniqueMid : ∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : SimpleOmega94.Price K d hd)
      (a b z z' : Fin d),
      0 < P.dist a b →
      P.dist a z = (1 / 2) * P.dist a b →
      P.dist z b = (1 / 2) * P.dist a b →
      P.dist a z' = (1 / 2) * P.dist a b →
      P.dist z' b = (1 / 2) * P.dist a b →
      P.dist z z' = 0) :
    ∃ (b_star : ℕ) (lam : ℝ) (numGad : ℕ)
      (bundles : Fin numGad → Fin 8 → ℕ) (C_loc : ℕ),
      0 < b_star ∧
      0 < lam ∧ lam < 2 ∧
      0 < numGad ∧
      (∀ γ : Fin numGad,
        (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_star : ℝ)) ∧
      (∀ γ : Fin numGad,
        (∑ i : Fin 4, (bundles γ (Fin.castAdd 4 i) : ℝ)) ≤ lam * (b_star : ℝ) ∨
        (∑ i : Fin 4, (bundles γ (Fin.natAdd 4 i) : ℝ)) ≤ lam * (b_star : ℝ)) ∧
      ∀ (z : ℕ), 1 ≤ z →
        let E_perm : Fin 8 → Fin 6 × Fin 6 :=
          ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
        let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_star * z else 0
        let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
          if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
        let siteArity (γ : Fin numGad) (v : Fin 6) : ℕ :=
          extBits v +
            (edgeLen γ v 0 + (edgeLen γ v 1 + (edgeLen γ v 2 + (edgeLen γ v 3 +
              (edgeLen γ v 4 + (edgeLen γ v 5 + (edgeLen γ v 6 + edgeLen γ v 7)))))))
        ∃ locTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArity γ v) → Bool) → k,
          (∀ (xA xB xC xD : Fin (b_star * z) → Bool),
            (∑ γ : Fin numGad,
              ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
                ∏ v : Fin 6,
                  let extVec : Fin (extBits v) → Bool := fun j =>
                    if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
                    else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
                    else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
                    else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
                    else false
                  let slice (e : Fin 8) : Fin (edgeLen γ v e) → Bool :=
                    if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                      fun j => wireBits e (j.cast (if_pos h))
                    else
                      fun _ => false
                  locTab γ v
                    (Fin.append extVec
                      (Fin.append (slice 0)
                        (Fin.append (slice 1)
                          (Fin.append (slice 2)
                            (Fin.append (slice 3)
                              (Fin.append (slice 4)
                                (Fin.append (slice 5)
                                  (Fin.append (slice 6)
                                    (slice 7)))))))))) =
              if xA = xB ∧ xC = xD then (1 : k) else 0) ∧
          (∀ (γ : Fin numGad) (v : Fin 6),
            SimpleOmega94.netVol k (locTab γ v) ≤ C_loc * z ^ 2) := by
  obtain ⟨b_star, lam, numSig, r_tree, W_max, w, singleA,
    hb_pos, hlam_pos, hlam_lt, hnumSig_pos, hnumSig_le, hw_sum, hwidth_bound,
    hA_indep, hA_id⟩ := SimpleOmega94.SixSitesGadget.exists_single_copy_decomp k hUniqueMid
  let D : SimpleOmega94.SixSitesGadget.SingleCopyData k :=
    { b_star := b_star, lam := lam, numSig := numSig, r_tree := r_tree, W_max := W_max
      w := w, singleA := singleA
      hb_star_pos := hb_pos, hlam_pos := hlam_pos, hlam_lt := hlam_lt
      hnumSig_pos := hnumSig_pos, hnumSig_le := hnumSig_le
      hw_sum := hw_sum, hwidth_bound := hwidth_bound
      hA_indep := hA_indep, hA_id := hA_id }
  obtain ⟨C_loc, hC_loc⟩ := SimpleOmega94.SixSitesGadget.locTab_netVol_le D
  refine ⟨D.b_star, D.lam, SimpleOmega94.SixSitesGadget.numGad D,
    SimpleOmega94.SixSitesGadget.gadBundles D, C_loc,
    D.hb_star_pos, D.hlam_pos, D.hlam_lt, SimpleOmega94.SixSitesGadget.numGad_pos D,
    SimpleOmega94.SixSitesGadget.gadBundles_sum_le D,
    SimpleOmega94.SixSitesGadget.gadBundles_half_le D, ?_⟩
  intro z hz
  refine ⟨SimpleOmega94.SixSitesGadget.locTab D z, ?_, ?_⟩
  · intro xA xB xC xD
    exact SimpleOmega94.SixSitesGadget.locTab_contract_eq D z hz xA xB xC xD
  · intro γ v
    exact hC_loc z hz γ v

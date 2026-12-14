-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_20
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:19:11.836541+00:00
-- url     : https://prove2.me/submissions/e6432311-50c3-4609-b041-8ca004ee9bfa

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical Kronecker

namespace ChainMapHierarchy

private theorem tensor_bd (A B : F2Complex) :
    (tensor A B).bd =
      A.bd ⊗ₖ (1 : Matrix B.ι B.ι (ZMod 2)) +
        (1 : Matrix A.ι A.ι (ZMod 2)) ⊗ₖ B.bd := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : b = d <;> by_cases h' : a = c <;>
    simp [tensor, h, h']

private theorem tensor_chain {A B : F2Complex} (hA : A.IsChainComplex)
    (hB : B.IsChainComplex) : (tensor A B).IsChainComplex := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ hn
    change (if b = d then A.bd a c else 0) +
      (if a = c then B.bd b d else 0) ≠ 0 at hn
    change A.deg a + B.deg b + 1 = A.deg c + B.deg d
    by_cases h : b = d ∧ A.bd a c ≠ 0
    · have hh := hA.1 a c h.2
      rw [h.1]
      omega
    · have hz : (if b = d then A.bd a c else 0) = 0 := by
        split_ifs with hb
        · by_contra ha
          exact h ⟨hb, ha⟩
        · rfl
      rw [hz, zero_add] at hn
      split_ifs at hn with ha
      · have hh := hB.1 b d hn
        rw [ha]
        omega
      · exact (hn rfl).elim
  · change (tensor A B).bd * (tensor A B).bd = 0
    let D : Matrix (A.ι × B.ι) (A.ι × B.ι) (ZMod 2) := (tensor A B).bd
    change D * D = 0
    have hD : D = _ := tensor_bd A B
    rw [hD, add_mul, mul_add, mul_add]
    simp only [← Matrix.mul_kronecker_mul, hA.2, hB.2, one_mul, mul_one,
      Matrix.zero_kronecker, Matrix.kronecker_zero, zero_add, add_zero]
    ext i j
    change ((A.bd ⊗ₖ B.bd) i j) + ((A.bd ⊗ₖ B.bd) i j) = 0
    rw [← two_mul]
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, zero_mul]

private theorem row_tensor {A B : F2Complex} {u v : ℕ}
    (hA : ∀ a, (Finset.univ.filter fun c => A.bd a c ≠ 0).card ≤ u)
    (hB : ∀ b, (Finset.univ.filter fun d => B.bd b d ≠ 0).card ≤ v)
    (p : A.ι × B.ι) :
    (Finset.univ.filter fun q => (tensor A B).bd p q ≠ 0).card ≤ u + v := by
  let f : A.ι → A.ι × B.ι := fun a => (a, p.2)
  let g : B.ι → A.ι × B.ι := fun b => (p.1, b)
  let s := Finset.univ.filter fun a => A.bd p.1 a ≠ 0
  let t := Finset.univ.filter fun b => B.bd p.2 b ≠ 0
  have hsub : (Finset.univ.filter fun q => (tensor A B).bd p q ≠ 0) ⊆
      s.image f ∪ t.image g := by
    intro q hq
    have hn := (Finset.mem_filter.mp hq).2
    change (if p.2 = q.2 then A.bd p.1 q.1 else 0) +
      (if p.1 = q.1 then B.bd p.2 q.2 else 0) ≠ 0 at hn
    by_cases ha : p.2 = q.2 ∧ A.bd p.1 q.1 ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, Prod.ext rfl ha.1⟩)
    · have hz : (if p.2 = q.2 then A.bd p.1 q.1 else 0) = 0 := by
        split_ifs with he
        · by_contra hc
          exact ha ⟨he, hc⟩
        · rfl
      rw [hz, zero_add] at hn
      split_ifs at hn with hb
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, Prod.ext hb rfl⟩)
      · exact (hn rfl).elim
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (hA p.1))
      (Finset.card_image_le.trans (hB p.2))))

private theorem tensor_sparse {A B : F2Complex} {u v : ℕ}
    (hA : A.IsSparse u) (hB : B.IsSparse v) : (tensor A B).IsSparse (u + v) := by
  have pointwise {α : Type} [Fintype α] (P Q : α → Prop)
      (dP : DecidablePred P) (dQ : DecidablePred Q)
      (h : ∀ x, P x ↔ Q x) :
      (@Finset.filter α P dP Finset.univ).card = (@Finset.filter α Q dQ Finset.univ).card :=
    congrArg Finset.card (@Finset.filter_congr α P Q dP dQ _ fun x _ => h x)
  constructor
  · intro p
    have h := row_tensor (A := A) (B := B) (u := u) (v := v) ?_ ?_ p
    · convert h using 1
      exact @pointwise _ _ _ _ _ _ fun _ => Iff.rfl
    · intro a
      convert hA.1 a using 1
      exact @pointwise _ _ _ _ _ _ fun _ => Iff.rfl
    · intro b
      convert hB.1 b using 1
      exact @pointwise _ _ _ _ _ _ fun _ => Iff.rfl
  · intro q
    have hbd (p : A.ι × B.ι) : (tensor A.dual B.dual).bd q p = (tensor A B).bd p q := by
      simp [tensor, BasedComplex.dual, eq_comm]
    have h := row_tensor (A := A.dual) (B := B.dual) (u := u) (v := v) ?_ ?_ q
    · convert h using 1
      exact @pointwise _ _ _ _ _ _ fun p => Iff.of_eq (congrArg (· ≠ 0) (hbd p).symm)
    · intro a
      convert hA.2 a using 1
      exact @pointwise _ _ _ _ _ _ fun _ => Iff.rfl
    · intro b
      convert hB.2 b using 1
      exact @pointwise _ _ _ _ _ _ fun _ => Iff.rfl

private theorem ihom_dual_bd (A B : F2Complex) (p q : A.ι × B.ι) :
    (ihom A.dual B).bd p q = (tensor B A).bd (p.2, p.1) (q.2, q.1) := by
  let E : Matrix B.ι A.ι (ZMod 2) := elemMap A.dual B q
  change (B.bd * E + E * A.bdᵀ) p.2 p.1 = _
  have he (b : B.ι) (a : A.ι) : E b a = if a = q.1 ∧ b = q.2 then 1 else 0 := rfl
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;>
    simp [he, tensor, Matrix.mul_apply, h₁, h₂]

private def basisEquiv (n : ℕ) :
    (C : Fin (n + 1) → F2Complex) → (iterHom n C).ι ≃ (iterTensor n C).ι :=
  match n with
  | 0 => fun _ => Equiv.refl _
  | n + 1 => fun C =>
    (Equiv.prodComm _ _).trans ((basisEquiv n fun j => C j.castSucc).prodCongr (Equiv.refl _))

private theorem basis_deg (n : ℕ) (C : Fin (n + 1) → F2Complex) (p : (iterHom n C).ι) :
    (iterTensor n C).deg (basisEquiv n C p) = (iterHom n C).deg p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (iterTensor n (fun j => C j.castSucc)).deg
      (basisEquiv n (fun j => C j.castSucc) p.2) + (C (Fin.last (n + 1))).deg p.1 =
      (iterHom n (fun j => C j.castSucc)).deg p.2 - -(C (Fin.last (n + 1))).deg p.1
    rw [ih, sub_neg_eq_add]

private theorem basis_bd (n : ℕ) (C : Fin (n + 1) → F2Complex) (p q : (iterHom n C).ι) :
    (iterTensor n C).bd (basisEquiv n C p) (basisEquiv n C q) = (iterHom n C).bd p q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let C' := fun j : Fin (n + 1) => C j.castSucc
    change (tensor (iterTensor n C') (C (Fin.last (n + 1)))).bd
      (basisEquiv n C' p.2, p.1) (basisEquiv n C' q.2, q.1) =
      (ihom _ _).bd p q
    have h := ihom_dual_bd (C (Fin.last (n + 1))) (iterHom n C') p q
    refine Eq.trans ?_ h.symm
    simp only [tensor, ih, Equiv.apply_eq_iff_eq]
    congr 1; congr

private theorem reindex_card {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (dP : DecidablePred P) (dQ : DecidablePred Q)
    (h : ∀ a, P a ↔ Q (e a)) :
    (@Finset.filter α P dP Finset.univ).card = (@Finset.filter β Q dQ Finset.univ).card := by
  rw [← Finset.card_map (f := e.toEmbedding)]
  congr 1
  ext b
  simp [h]

private theorem iter_chain (n : ℕ) (C : Fin (n + 1) → F2Complex)
    (hC : ∀ j, (C j).IsChainComplex) : (iterTensor n C).IsChainComplex := by
  induction n with
  | zero => exact hC 0
  | succ n ih => exact tensor_chain (ih _ fun j => hC j.castSucc) (hC (Fin.last _))

private theorem iter_sparse (n : ℕ) (C : Fin (n + 1) → F2Complex) (w : ℕ)
    (hw : ∀ j, (C j).IsSparse w) : (iterTensor n C).IsSparse ((n + 1) * w) := by
  induction n with
  | zero => simpa [iterTensor] using hw 0
  | succ n ih =>
    rw [iterTensor]
    simpa only [Nat.add_mul, Nat.one_mul] using
      tensor_sparse (ih _ fun j => hw j.castSucc) (hw (Fin.last _))

theorem _root_.solution (n : ℕ) (C : Fin (n + 1) → F2Complex)
    (hC : ∀ j, (C j).IsChainComplex) :
    (iterHom n C).IsChainComplex ∧
    (∀ w : ℕ, (∀ j, (C j).IsSparse w) → (iterHom n C).IsSparse ((n + 1) * w)) ∧
    Nonempty (ChainIso (iterHom n C) (iterTensor n C)) := by
  let e := basisEquiv n C
  have hd (p : (iterHom n C).ι) : (iterTensor n C).deg (e p) = (iterHom n C).deg p :=
    basis_deg n C p
  have hb (p q : (iterHom n C).ι) :
      (iterTensor n C).bd (e p) (e q) = (iterHom n C).bd p q := basis_bd n C p q
  have ht := iter_chain n C hC
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p q hpq
    simpa only [hd] using ht.1 (e p) (e q) (by simpa only [hb] using hpq)
  · ext p q
    have h := congr_fun (congr_fun ht.2 (e p)) (e q)
    rw [Matrix.mul_apply, Matrix.zero_apply, ← e.sum_comp] at h
    simpa only [Matrix.mul_apply, Matrix.zero_apply, hb] using h
  · intro w hw
    have hs := iter_sparse n C w hw
    constructor
    · intro p
      convert hs.1 (e p) using 1
      exact @reindex_card _ _ _ _ e _ _ _ _ fun q => by rw [hb]
    · intro q
      convert hs.2 (e q) using 1
      exact @reindex_card _ _ _ _ e _ _ _ _ fun p => by rw [hb]
  · let E : ((iterHom n C).ι → ZMod 2) ≃ₗ[ZMod 2] ((iterTensor n C).ι → ZMod 2) :=
      LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2) e
    refine ⟨⟨E, ?_, ?_⟩⟩
    · intro j v
      constructor
      · intro hv p hp
        change v (e.symm p) = 0
        apply hv
        rw [← hd (e.symm p)]
        simpa only [e.apply_symm_apply] using hp
      · intro hv p hp
        have h := hv (e p) (by simpa only [hd] using hp)
        change v (e.symm (e p)) = 0 at h
        simpa using h
    · intro v
      funext p
      change ∑ q, (iterHom n C).bd (e.symm p) q * v q =
        ∑ q, (iterTensor n C).bd p q * v (e.symm q)
      conv_rhs => rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro q _
      rw [e.symm_apply_apply]
      congr 1
      simpa only [e.apply_symm_apply] using (hb (e.symm p) q).symm

end ChainMapHierarchy

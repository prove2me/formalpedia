-- Prove2me | solution 1 for CoupledLayerProduct.tensor_terms_form_product_code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T09:59:03.499758+00:00
-- url     : https://prove2.me/submissions/5e4d602e-dfe8-46fd-ac59-f376cd78e8f3

import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
import Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor
namespace CoupledLayerProduct

open scoped BigOperators

private theorem coupled_Xsum {T Ω : Type*} [Fintype T] (f : T → Ω → ZMod 2) :
    Xop (∑ i, f i) = ∑ i, Xop (f i) :=
  map_sum (AddMonoidHom.inl (Ω → ZMod 2) (Ω → ZMod 2)) f _

private theorem coupled_Zsum {T Ω : Type*} [Fintype T] (f : T → Ω → ZMod 2) :
    Zop (∑ i, f i) = ∑ i, Zop (f i) :=
  map_sum (AddMonoidHom.inr (Ω → ZMod 2) (Ω → ZMod 2)) f _

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private theorem coupled_alpha_check (q : Q1) (a : A2) :
    alpha C1 C2 q a = Xop (tensorXCheck C1 C2 (Sum.inr (q,a))) := by
  apply Prod.ext
  rotate_left
  · rfl
  funext u
  rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
  all_goals simp [alpha, Xop, tensorXCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
    Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_beta_check (q : Q1) (b : B2) :
    beta C1 C2 q b = Zop (tensorZCheck C1 C2 (Sum.inr (q,b))) := by
  apply Prod.ext
  · rfl
  funext u
  rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
  all_goals simp [beta, Zop, tensorZCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
    Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_xi_check (a : A1) (q : Q2) :
    xi C1 C2 a q = Xop (tensorXCheck C1 C2 (Sum.inl (a,q))) := by
  apply Prod.ext
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
    all_goals simp [xi, layerX, Xop, tensorXCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
      Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)
  · simp [xi, layerX, Xop]

private theorem coupled_zeta_check (b : B1) (q : Q2) :
    zeta C1 C2 b q = Zop (tensorZCheck C1 C2 (Sum.inl (b,q))) := by
  apply Prod.ext
  · simp [zeta, layerZ, Zop]
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
    all_goals simp [zeta, layerZ, Zop, tensorZCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
      Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_x_z_comm (x : XChecks A1 Q1 A2 Q2) (z : ZChecks Q1 B1 Q2 B2) :
    symp (Xop (tensorXCheck C1 C2 x)) (Zop (tensorZCheck C1 C2 z)) = 0 := by
  rcases x with ⟨a,q⟩ | ⟨q,a⟩ <;> rcases z with ⟨b,s⟩ | ⟨s,b⟩
  all_goals
    simp [symp, Xop, Zop, tensorXCheck, Fintype.sum_sum_type, Fintype.sum_prod_type, C1.comm,
      C2.comm, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel]
    simp [tensorZCheck, ite_mul, mul_ite, Finset.sum_ite_irrel, C1.comm, C2.comm,
      Finset.sum_ite_eq', Finset.sum_ite_eq, mul_comm]
    all_goals exact CharTwo.add_self_eq_zero _
  
end CoupledLayerProduct

set_option maxHeartbeats 1200000

namespace CoupledLayerProduct

/-- **The coupled-layer terms form exactly the tensor product code**
(arXiv:2603.08711v2, main text pp. 2–3, PDF 2–3).

For any two finite CSS codes `CSS1`, `CSS2`:
1. the measured operators `α(q1, a2)`, `β(q1, b2)` pairwise commute;
2. every `ξ(a1, q2)` and every `ζ(b1, q2)` lies in the stacked group `S0` and commutes with every
   `α` and every `β`;
3. `α(q1, a2) = δ^{-1}_{C⊗D}(q1 ⊗ a2)`, `ξ(a1, q2) = δ^{-1}_{C⊗D}(a1 ⊗ q2)` as X-operators and
   `β(q1, b2) = (δ^0_{C⊗D})ᵀ(q1 ⊗ b2)`, `ζ(b1, q2) = (δ^0_{C⊗D})ᵀ(b1 ⊗ q2)` as Z-operators, so
   `span{α, ξ}` is the X-stabilizer space and `span{β, ζ}` the Z-stabilizer space of
   `CSS1 ⊗ CSS2`. -/
theorem _root_.solution
    {A1 Q1 B1 A2 Q2 B2 : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
    [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
    (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) :
    -- (i) the code-switching terms commute
    (∀ P ∈ couplingSet C1 C2, ∀ P' ∈ couplingSet C1 C2, symp P P' = 0) ∧
    -- (ii) ξ and ζ belong to S0 and commute with every α and β
    (∀ P ∈ Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2) ∪
        Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2),
      P ∈ S0 C1 C2 ∧ ∀ P' ∈ couplingSet C1 C2, symp P P' = 0) ∧
    -- (iii) generator-wise identification with the checks of CSS1 ⊗ CSS2
    (∀ q1 a2, alpha C1 C2 q1 a2 = Xop (tensorXCheck C1 C2 (Sum.inr (q1, a2)))) ∧
    (∀ a1 q2, xi C1 C2 a1 q2 = Xop (tensorXCheck C1 C2 (Sum.inl (a1, q2)))) ∧
    (∀ q1 b2, beta C1 C2 q1 b2 = Zop (tensorZCheck C1 C2 (Sum.inr (q1, b2)))) ∧
    (∀ b1 q2, zeta C1 C2 b1 q2 = Zop (tensorZCheck C1 C2 (Sum.inl (b1, q2)))) ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
         Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2)) = tensorXStab C1 C2 ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2) ∪
         Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2)) = tensorZStab C1 C2 := by
  have hxx (x y : XChecks A1 Q1 A2 Q2) :
      symp (Xop (tensorXCheck C1 C2 x)) (Xop (tensorXCheck C1 C2 y)) = 0 := by
    simp [symp, Xop]
  have hzz (x y : ZChecks Q1 B1 Q2 B2) :
      symp (Zop (tensorZCheck C1 C2 x)) (Zop (tensorZCheck C1 C2 y)) = 0 := by
    simp [symp, Zop]
  have hzx (z : ZChecks Q1 B1 Q2 B2) (x : XChecks A1 Q1 A2 Q2) :
      symp (Zop (tensorZCheck C1 C2 z)) (Xop (tensorXCheck C1 C2 x)) = 0 := by
    simpa [symp, Xop, Zop, mul_comm] using coupled_x_z_comm C1 C2 x z
  have hXsmul (c : ZMod 2) (v : Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2) :
      Xop (c • v) = c • Xop v := by simp [Xop]
  have hZsmul (c : ZMod 2) (v : Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2) :
      Zop (c • v) = c • Zop v := by simp [Zop]
  have hxi (a : A1) (q : Q2) : xi C1 C2 a q ∈ S0 C1 C2 := by
    rw [xi, coupled_Xsum]
    refine (S0 C1 C2).add_mem (Submodule.subset_span ?_) ((S0 C1 C2).sum_mem ?_)
    · exact Or.inl (Or.inl (Or.inl ⟨(a,q),rfl⟩))
    · intro b hb
      rw [hXsmul]
      exact (S0 C1 C2).smul_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨(a,b),rfl⟩)))
  have hzeta (b : B1) (q : Q2) : zeta C1 C2 b q ∈ S0 C1 C2 := by
    rw [zeta, coupled_Zsum]
    refine (S0 C1 C2).add_mem (Submodule.subset_span ?_) ((S0 C1 C2).sum_mem ?_)
    · exact Or.inl (Or.inl (Or.inr ⟨(b,q),rfl⟩))
    · intro a ha
      rw [hZsmul]
      exact (S0 C1 C2).smul_mem _ (Submodule.subset_span (Or.inr ⟨(b,a),rfl⟩))
  have ha := coupled_alpha_check C1 C2
  have hb := coupled_beta_check C1 C2
  have hx := coupled_xi_check C1 C2
  have hz := coupled_zeta_check C1 C2
  refine ⟨?_, ?_, ha, hx, hb, hz, ?_, ?_⟩
  · intro P hp P' hp'
    change P ∈ Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
      Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2) at hp
    change P' ∈ Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
      Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2) at hp'
    rcases hp with ⟨⟨q,a⟩,rfl⟩ | ⟨⟨q,b⟩,rfl⟩ <;>
      rcases hp' with ⟨⟨s,a'⟩,rfl⟩ | ⟨⟨s,b'⟩,rfl⟩
    · dsimp only
      rw [ha q a, ha s a']
      exact hxx (Sum.inr (q,a)) (Sum.inr (s,a'))
    · dsimp only
      rw [ha q a, hb s b']
      exact coupled_x_z_comm C1 C2 (Sum.inr (q,a)) (Sum.inr (s,b'))
    · dsimp only
      rw [hb q b, ha s a']
      exact hzx (Sum.inr (q,b)) (Sum.inr (s,a'))
    · dsimp only
      rw [hb q b, hb s b']
      exact hzz (Sum.inr (q,b)) (Sum.inr (s,b'))
  · intro P hp
    rcases hp with ⟨⟨a,q⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩
    · refine ⟨hxi a q, ?_⟩
      intro P hp
      rcases hp with ⟨⟨s,a'⟩,rfl⟩ | ⟨⟨s,b'⟩,rfl⟩
      · dsimp only
        rw [hx a q, ha s a']
        exact hxx (Sum.inl (a,q)) (Sum.inr (s,a'))
      · dsimp only
        rw [hx a q, hb s b']
        exact coupled_x_z_comm C1 C2 (Sum.inl (a,q)) (Sum.inr (s,b'))
    · refine ⟨hzeta b q, ?_⟩
      intro P hp
      rcases hp with ⟨⟨s,a'⟩,rfl⟩ | ⟨⟨s,b'⟩,rfl⟩
      · dsimp only
        rw [hz b q, ha s a']
        exact hzx (Sum.inl (b,q)) (Sum.inr (s,a'))
      · dsimp only
        rw [hz b q, hb s b']
        exact hzz (Sum.inl (b,q)) (Sum.inr (s,b'))
  · apply congrArg (Submodule.span (ZMod 2))
    ext P
    change (P ∈ Set.range _ ∪ Set.range _) ↔ ∃ a, Xop (tensorXCheck C1 C2 a) = P
    constructor
    · rintro (⟨⟨q,a⟩,rfl⟩ | ⟨⟨a,q⟩,rfl⟩)
      · exact ⟨Sum.inr (q,a), (ha q a).symm⟩
      · exact ⟨Sum.inl (a,q), (hx a q).symm⟩
    · rintro ⟨⟨a,q⟩ | ⟨q,a⟩, rfl⟩
      · exact Or.inr ⟨(a,q), hx a q⟩
      · exact Or.inl ⟨(q,a), ha q a⟩
  · apply congrArg (Submodule.span (ZMod 2))
    ext P
    change (P ∈ Set.range _ ∪ Set.range _) ↔ ∃ b, Zop (tensorZCheck C1 C2 b) = P
    constructor
    · rintro (⟨⟨q,b⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩)
      · exact ⟨Sum.inr (q,b), (hb q b).symm⟩
      · exact ⟨Sum.inl (b,q), (hz b q).symm⟩
    · rintro ⟨⟨b,q⟩ | ⟨q,b⟩, rfl⟩
      · exact Or.inr ⟨(b,q), hz b q⟩
      · exact Or.inl ⟨(q,b), hb q b⟩


end CoupledLayerProduct

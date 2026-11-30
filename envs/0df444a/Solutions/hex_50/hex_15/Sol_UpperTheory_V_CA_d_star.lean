-- Prove2me | solution 1 for UpperTheory.V.CA.d_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:07:23.196533+00:00
-- url     : https://prove2.me/submissions/66fb68e3-d873-4be3-9712-d4d16160b40d

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_d0.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DExtPoly
import Definitions.hex_00.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UnopMemCH
import Definitions.hex_a7.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DPull
import Definitions.hex_03.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DStar
import Theorems.hex_82.hex_c1.Thm_UpperTheory_V_CA_d_ext
import Theorems.hex_5b.hex_0a.Thm_UpperTheory_V_CA_d_op
import Theorems.hex_af.hex_df.Thm_UpperTheory_V_CA_d_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
namespace UpperTheory.V.CA
theorem _root_.solution :
    ∀ {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E) (σ : E →ₐ[A] Eᵐᵒᵖ) (M : Submonoid E), Submodule.span A (M : Set E) = ⊤ → (∀ x ∈ M, ∀ i, 1 ≤ i → i ≤ n → D.lam i (σ x).unop = D.lam i x) → D.op.pull σ = D ∧ (∀ x ∈ D.CH, (σ x).unop ∈ D.CH) ∧ (Function.Surjective σ → ∀ x ∈ D.ker, (σ x).unop ∈ D.ker) := by
  intro n A E _ _ _ D σ M hM h
  obtain ⟨o1, o2, o3⟩ := UpperTheory.V.CA.d_op D
  obtain ⟨p1, -, p3, p4⟩ := UpperTheory.V.CA.d_pull D.op σ
  have key : D.op.pull σ = D := by
    refine UpperTheory.V.CA.d_ext _ _ M hM fun x hx i h1 h2 => ?_
    rw [← h x hx i h1 h2]
    unfold Det.lam
    rw [p1 x, ← o1, MulOpposite.op_unop]
  refine ⟨key, fun x hx => ?_, fun hs x hx => ?_⟩
  · rw [← o3, MulOpposite.op_unop]
    exact p3 x (by rw [key]; exact hx)
  · rw [← o2, MulOpposite.op_unop]
    exact (p4 hs).1 x (by rw [key]; exact hx)
end UpperTheory.V.CA

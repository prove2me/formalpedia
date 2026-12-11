-- Prove2me | solution 1 for Formalism.L2.Col.hs_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:01.813233+00:00
-- url     : https://prove2.me/submissions/779d4e9a-a34c-4fec-8e60-2a465ac1616c

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
import Theorems.hex_a6.hex_23.Thm_Formalism_L2_Col_hs_extUH_pad
import Theorems.hex_e8.hex_38.Thm_Formalism_L2_Col_hs_extUH_last
import Theorems.hex_47.hex_5b.Thm_Formalism_L2_Col_hs_conj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution {V V' : Type} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V'] {N n : ℕ} (hN : N = n + 1) [NeZero N]
    (e : V ≃ₗ[E] (Fin N → E)) (e' : V' ≃ₗ[E] (Fin n → E)) (ι : V' →ₗ[E] V) (hι : ∀ x, e (ι x) = padL E n N (e' x))
    (γ M : V ≃ₗ[E] V) (S : V' ≃ₗ[E] V') (g₀ : UF E N) (s : UF E n)
    (hγ : ∀ x, e (γ x) = g₀.1 (e x)) (hM : ∀ x, e (M x) = (g₀⁻¹ * extUH hN s * g₀⁻¹⁻¹).1 (e x)) (hSs : ∀ x, e' (S x) = s.1 (e' x))
    (z : V) (p : E) (hz : e z = Pi.single (lastIdx N) p) :
    (∀ x, γ (M (γ.symm (ι x))) = ι (S x)) ∧ γ (M (γ.symm z)) = z := by
  have hγs : ∀ y, e (γ.symm y) = g₀.1.symm (e y) := fun y => by
    rw [LinearEquiv.eq_symm_apply, ← hγ, LinearEquiv.apply_symm_apply]
  constructor
  · intro x
    apply e.injective
    rw [hγ, hM, hγs, hs_conj, hι, hs_extUH_pad, hι, hSs]
  · apply e.injective
    rw [hγ, hM, hγs, hs_conj, hz, hs_extUH_last]
end Formalism.L2.Col

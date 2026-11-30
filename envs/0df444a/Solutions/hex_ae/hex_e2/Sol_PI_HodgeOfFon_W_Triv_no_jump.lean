-- Prove2me | solution 1 for PI.HodgeOfFon.W.Triv.no_jump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:12.883255+00:00
-- url     : https://prove2.me/submissions/37192fbd-b4ff-4622-ac2d-031e4bc8fe2c

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Theorems.hex_c6.hex_3d.Thm_PI_HodgeOfFon_W_Triv_DdR_le_filV
import Theorems.hex_7b.hex_2c.Thm_PI_HodgeOfFon_W_Triv_DdR_filV_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HodgeOfFon PI.HodgeOfFon.W PI.HodgeOfFon.W.Triv
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace PI.HodgeOfFon.W.Triv
theorem _root_.solution (ρ : Representation LL G V) (hρ : ∀ g x, ρ g x = x) (τ : K →ₐ[Qp] LL) (a : ℤ)
    (h : IsJumpV PD ρ τ a) : a = 0 := by
  classical
  by_contra ha0
  apply h
  rcases lt_or_gt_of_ne ha0 with hlt | hgt
  · have e : ∀ b : ℤ, b ≤ 0 → FildR PD ρ τ b = DdRE PD ρ τ := fun b hb =>
      inf_eq_left.2 fun x hx => DdR_le_filV PD ρ hρ hb hx.1
    rw [e (a + 1) (by omega), e a (by omega)]
  · have e : ∀ b : ℤ, 1 ≤ b → FildR PD ρ τ b = ⊥ := fun b hb =>
      eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 (DdR_filV_eq_zero PD ρ hρ hb hx.1.1 hx.2)
    rw [e (a + 1) (by omega), e a (by omega)]
end PI.HodgeOfFon.W.Triv

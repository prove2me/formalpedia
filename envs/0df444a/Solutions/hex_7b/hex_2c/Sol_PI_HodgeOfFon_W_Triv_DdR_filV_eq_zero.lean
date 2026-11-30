-- Prove2me | solution 1 for PI.HodgeOfFon.W.Triv.DdR_filV_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:48:06.916158+00:00
-- url     : https://prove2.me/submissions/f319535c-ba2e-4039-be3d-b0d6099d2ed3

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Theorems.hex_3c.hex_7d.Thm_PI_HodgeOfFon_W_Triv_fil_antitone
import Theorems.hex_e4.hex_9c.Thm_PI_HodgeOfFon_W_Triv_one_not_mem_fil_one
import Theorems.hex_0e.hex_20.Thm_PI_HodgeOfFon_W_Triv_coordE_mem_fil
import Theorems.hex_ea.hex_1f.Thm_PI_HodgeOfFon_W_Triv_coordE_fixed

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
variable [DecidableEq (Basis.ofVectorSpaceIndex Qp V)]
namespace PI.HodgeOfFon.W.Triv
theorem _root_.solution (ρ : Representation LL G V) (hρ : ∀ g x, ρ g x = x) {a : ℤ} (ha : 1 ≤ a)
    {x : V ⊗[Qp] BdR} (hx : x ∈ DdR PD ρ) (hxF : x ∈ FilV PD (LL := LL) (V := V) a) : x = 0 := by
  have hc : ∀ i, coordE V x i = 0 := by
    intro i
    obtain ⟨c, hc⟩ := coordE_fixed PD ρ hρ hx i
    have hm : coordE V x i ∈ PD.Fil 1 := fil_antitone PD ha (coordE_mem_fil PD hxF i)
    by_contra hne
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hne
      rw [← hc, map_zero]
    apply one_not_mem_fil_one PD
    have h1 : c⁻¹ • coordE V x i ∈ PD.Fil 1 := (PD.Fil 1).smul_mem _ hm
    rwa [← hc, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc0, map_one] at h1
  have h0 : coordE (BdR := BdR) V x = 0 := Finsupp.ext hc
  exact (coordE (BdR := BdR) V).map_eq_zero_iff.1 h0
end PI.HodgeOfFon.W.Triv

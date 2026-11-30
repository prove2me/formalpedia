-- Prove2me | solution 1 for PI.VolStabS.sAf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:07:48.805451+00:00
-- url     : https://prove2.me/submissions/554d64ac-9e20-4c86-8557-d3be1268b36b

import Mathlib
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_b2.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_FiniteNeighbourhoodSecond
import Definitions.hex_f2.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSA
import Theorems.hex_f3.hex_1a.Thm_PIW_AdelClassFin_DictRing_af_approx
import Theorems.hex_24.hex_cd.Thm_PIW_AdelClassFin_DictRing_af_denom
import Theorems.hex_14.hex_a3.Thm_PI_InvTopW_finite_neighbourhood_second


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : SAf := by
  intro F _ _ U hU x
  obtain ⟨N, hN1, hNU⟩ := PI.InvTopW.finite_neighbourhood_second F (U : Set (FiniteAdeleRing (𝓞 F) F))
    (hU.mem_nhds U.zero_mem)
  obtain ⟨m, hm, hmx⟩ := PIW.AdelClassFin.DictRing.af_denom x
  obtain ⟨β, y, hy, hxy⟩ := PIW.AdelClassFin.DictRing.af_approx _ hmx (N * m) (by positivity)
  refine ⟨(β : F) / m, ?_⟩
  have hmF : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  have e1 : algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) β =
      algebraMap F (FiniteAdeleRing (𝓞 F) F) (β : F) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F (FiniteAdeleRing (𝓞 F) F)]
  have h3 : algebraMap F (FiniteAdeleRing (𝓞 F) F) (m : F) = (m : FiniteAdeleRing (𝓞 F) F) :=
    map_natCast _ m
  have h2 : (m : FiniteAdeleRing (𝓞 F) F) * algebraMap F (FiniteAdeleRing (𝓞 F) F) ((β : F) / m) =
      algebraMap F (FiniteAdeleRing (𝓞 F) F) (β : F) := by
    rw [← h3, ← map_mul, mul_div_cancel₀ _ hmF]
  have hu : IsUnit (m : FiniteAdeleRing (𝓞 F) F) := by
    rw [← h3]
    exact (IsUnit.mk0 _ hmF).map _
  have key : x - algebraMap F (FiniteAdeleRing (𝓞 F) F) ((β : F) / m) =
      (N : FiniteAdeleRing (𝓞 F) F) * y := by
    apply hu.mul_left_cancel
    rw [mul_sub, h2, hxy, e1]
    push_cast
    ring
  rw [key]
  exact hNU y hy
end PI.VolStabS

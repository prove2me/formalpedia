-- Prove2me | solution 1 for PI.VolStabS.um_D_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:41:20.807625+00:00
-- url     : https://prove2.me/submissions/5e9a3d77-a75a-48ec-be4d-b5ab7f6188e9

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_98.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Unimod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Measure Topology Set Function
open scoped Pointwise ENNReal NNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
namespace PI.VolStabS
theorem _root_.solution (Γ H : Subgroup G) (x : G) (γ : Γ) : γ • umD Γ H x = umD Γ H x := by
  ext y
  constructor
  · rintro ⟨z, ⟨γ', hγ', h, hh, rfl⟩, rfl⟩
    exact ⟨γ * γ', Γ.mul_mem γ.2 hγ', h, hh, by show (γ : G) * (γ' * x * h) = _; group⟩
  · rintro ⟨γ', hγ', h, hh, rfl⟩
    refine ⟨(γ : G)⁻¹ * γ' * x * h, ⟨(γ : G)⁻¹ * γ', Γ.mul_mem (Γ.inv_mem γ.2) hγ', h, hh, rfl⟩, ?_⟩
    show (γ : G) * ((γ : G)⁻¹ * γ' * x * h) = _
    group
end PI.VolStabS

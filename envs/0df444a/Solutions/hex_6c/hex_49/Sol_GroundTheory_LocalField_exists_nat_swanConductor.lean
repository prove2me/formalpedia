-- Prove2me | solution 1 for GroundTheory.LocalField.exists_nat_swanConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:31:41.668352+00:00
-- url     : https://prove2.me/submissions/fde6602d-5741-4e80-8a02-c739e3a73d48

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_a5.hex_c8.Thm_GroundTheory_LocalField_exists_nat_artinConductor
import Theorems.hex_32.hex_3b.Thm_GroundTheory_LocalField_exists_nat_swanConductor_eq_of_artinConductor_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) : ∃ k : ℕ, swanConductor ρ = k :=
  let ⟨_, hn⟩ := exists_nat_artinConductor ρ
  exists_nat_swanConductor_eq_of_artinConductor_eq ρ hn
end GroundTheory.LocalField

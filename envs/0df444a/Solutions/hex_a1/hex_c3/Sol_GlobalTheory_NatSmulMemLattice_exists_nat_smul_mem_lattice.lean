-- Prove2me | solution 1 for GlobalTheory.NatSmulMemLattice.exists_nat_smul_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:05:41.280661+00:00
-- url     : https://prove2.me/submissions/082e4a5f-715a-4bd2-8e02-866626709e34

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_6a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatSmulMemLattice
import Theorems.hex_26.hex_2d.Thm_GlobalTheory_NatSmulMemLattice_exists_nat_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatSmulMemLattice
open NumberField
theorem solution {D : Formalism.BasicNotions.D7} (V : Formalism.BasicNotions.TH.HSp D) (v : Formalism.BasicNotions.HSpace.V V) :
    ∃ d : ℕ, 0 < d ∧ (d : 𝓞 (Formalism.BasicNotions.D7.host D).E) • v ∈ Formalism.BasicNotions.HSpace.L0 V := by
  exact exists_nat_smul_mem _ V.standardTuple_isLattice.span_eq_top v

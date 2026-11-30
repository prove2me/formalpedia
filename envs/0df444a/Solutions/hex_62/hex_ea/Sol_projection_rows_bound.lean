-- Prove2me | solution 1 for projection_rows_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:35.714511+00:00
-- url     : https://prove2.me/submissions/08934636-96fd-4e09-8d58-37e860a6754d

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_57.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_AsmDual
import Definitions.hex_36.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Adapted
import Definitions.hex_38.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_MulVecInjectiveOfKer
import Definitions.hex_4c.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_LatticeFinitelyGenerated
import Definitions.hex_dd.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_LocalPairingPerfect
import Definitions.hex_bd.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjRows
import Theorems.hex_eb.hex_7c.Thm_PI_DvRows_adapted_bases_exist
import Theorems.hex_d4.hex_e4.Thm_PI_DvRows_archimedean_identity
import Theorems.hex_8f.hex_ab.Thm_PI_DvRows_conjugate_prime
import Theorems.hex_7c.hex_dd.Thm_PI_DvRows_dvProjRows_of_pieces
import Theorems.hex_88.hex_3d.Thm_PI_DvRows_gram_cauchy_schwarz
import Theorems.hex_56.hex_1e.Thm_PI_DvRows_lattice_finitely_generated
import Theorems.hex_4b.hex_82.Thm_PI_DvRows_localGamma_of_gramCS
import Theorems.hex_71.hex_8f.Thm_PI_DvRows_local_pairing_perfect
import Theorems.hex_cb.hex_5e.Thm_PI_DvRows_norm_finite_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.Dv.division_rows_base_level :=
  PI.DvRows.dvProjRows_of_pieces PI.DvRows.lattice_finitely_generated PI.DvRows.adapted_bases_exist PI.DvRows.gram_cauchy_schwarz
    PI.DvRows.archimedean_identity (PI.DvRows.localGamma_of_gramCS PI.DvRows.gram_cauchy_schwarz)
    PI.DvRows.local_pairing_perfect PI.DvRows.conjugate_prime PI.DvRows.norm_finite_sum

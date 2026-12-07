-- Prove2me | solution 2 for Formalism.L2.SG.Pf.AllRowsTr.tau_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:09:54.891707+00:00
-- url     : https://prove2.me/submissions/9861f42e-80d4-4d0b-b8b4-5fcf74f8f511

import Mathlib
import Definitions.hex_4f.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsGA
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsTr
open Formalism.L2.SG.Pf.AllRowsGA
variable {G : Type} [Group G] [Fintype G]
theorem solution (P : G) (a : MonoidAlgebra ℂ G) :
    (MonoidAlgebra.single P 1 * a * MonoidAlgebra.single P⁻¹ 1).coeff 1 = a.coeff 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

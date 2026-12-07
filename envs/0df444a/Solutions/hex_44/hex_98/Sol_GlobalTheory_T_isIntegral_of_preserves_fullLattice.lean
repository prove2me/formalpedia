-- Prove2me | solution 1 for GlobalTheory.T.isIntegral_of_preserves_fullLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:52.966979+00:00
-- url     : https://prove2.me/submissions/e197a5a1-7f4f-4b40-a0b1-02d6b3c3a5d2

import Mathlib
import Definitions.hex_4c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfPreservesFullLattice
import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfPreservesFullLatticeStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_UnitLemma_isIntegral_of_lat_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K) (u : B.A) (L : Submodule K.O B.A), GlobalTheory.UnitLemma.IsLat K.O K.E L → (∀ z ∈ L, u * z ∈ L) → IsIntegral K.O u := by
  first | exact @GlobalTheory.UnitLemma.isIntegral_of_lat_stable | exact GlobalTheory.UnitLemma.isIntegral_of_lat_stable | (intros; apply GlobalTheory.UnitLemma.isIntegral_of_lat_stable <;> assumption)
end _root_.GlobalTheory.T

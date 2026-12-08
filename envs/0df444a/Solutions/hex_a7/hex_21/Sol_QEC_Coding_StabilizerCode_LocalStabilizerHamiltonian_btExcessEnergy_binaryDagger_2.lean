-- Prove2me | solution 2 for QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_binaryDagger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:54:57.087799+00:00
-- url     : https://prove2.me/submissions/b5e13bfe-0069-47c5-8d6e-4cd55d0aeb64

import Definitions.hex_6e.hex_d5.Def_QEC_Coding_Stabilizer_Energy
import Definitions.hex_b9.hex_d8.Def_QEC_Locality_CorrectableRegions_CorrectableRegionClosure
import Definitions.hex_25.hex_08.Def_QEC_Coding_Stabilizer_PathEnergy
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open PauliSymplectic
open scoped Classical
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ]
open QEC.Coding.StabilizerCode QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian
theorem solution
    (H : LocalStabilizerHamiltonian (ι := ι) (κ := κ))
    (E : Binary ι) :
    H.btExcessEnergy (binaryDagger E) = H.btExcessEnergy E := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

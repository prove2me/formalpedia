-- Prove2me | solution 1 for QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.sum_syndromeProjector_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T10:14:05.901941+00:00
-- url     : https://prove2.me/submissions/2773db2a-790a-4a07-8b66-f45eb999d05e

import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_cc.hex_d4.Def_QEC_Coding_Stabilizer_LocalHamiltonian
import Definitions.hex_a5.hex_0c.Def_QEC_Coding_Stabilizer_DecoderDressedLogical
import Theorems.hex_e8.hex_95.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generators_commute


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open QEC.Coding.StabilizerCode
open PauliSymplectic
open Semantics
open scoped BigOperators
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ] [DecidableEq κ]
open QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian
namespace QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian
theorem _root_.solution
    (H : LocalStabilizerHamiltonian (ι := ι) (κ := κ)) :
    ∑ syndrome : DecoderSyndrome κ, H.syndromeProjector syndrome = 1 :=
  sum_jointStabilizerProjector_eq_one H.generators H.generators_commute
end QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian

-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Model.mem_vGs_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:17:35.88361+00:00
-- url     : https://prove2.me/submissions/cdae0e1b-82c9-419d-b90e-6399a7fc1fb3

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Model
variable {B : Base} {px : PreX B.toPre} (I : ColIn B px)
namespace GlobalTheory.Mem.R3.Model
theorem _root_.solution (h : I.Ok) (P : HeightOneSpectrum (𝓞 B.fields.E)) : P ∈ (B.primes px).vGs ↔ ∃ k, I.C.P.Div k P := by
  classical
  unfold Formalism.L2.Col.Primes.vGs
  rw [Finset.mem_union, h.pibar, h.pibar, Fin.exists_fin_two]
end GlobalTheory.Mem.R3.Model

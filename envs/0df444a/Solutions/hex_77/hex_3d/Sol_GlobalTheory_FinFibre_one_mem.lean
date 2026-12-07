-- Prove2me | solution 1 for GlobalTheory.FinFibre.one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:26:23.721655+00:00
-- url     : https://prove2.me/submissions/a766e7a5-0660-4b0b-bfc5-dce3c777b9e0

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ba.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlaceStatement
import Definitions.hex_d3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCommutingOperatorIndependentOfArchimedeanFiber
import Theorems.hex_11.hex_31.Thm_GlobalTheory_FinFibre_chi_zero
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_fd.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_chi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.FinFibre
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.FinFibre
theorem _root_.solution (ψ : AddChar (AF F) ℂ) : (1 : (κ → Af F) → ℂ) ∈ alg κ ψ :=
  chi_zero (κ := κ) ψ ▸ Submodule.subset_span ⟨0, rfl⟩
end GlobalTheory.FinFibre

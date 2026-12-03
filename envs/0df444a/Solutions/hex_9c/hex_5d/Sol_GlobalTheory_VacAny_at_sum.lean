-- Prove2me | solution 1 for GlobalTheory.VacAny.at_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:07:51.597398+00:00
-- url     : https://prove2.me/submissions/fb369966-41f8-4804-b8c8-ca5c7e704c31

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Theorems.hex_c8.hex_55.Thm_GlobalTheory_VacAny_at_add
import Theorems.hex_5a.hex_c3.Thm_GlobalTheory_VacAny_at_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.VacAny
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "ev" => GlobalTheory.AdelicU.evFin F v
namespace GlobalTheory.VacAny
theorem _root_.solution {ι : Type} (s : Finset ι) {f : ι → AF F} (h : ∀ i ∈ s, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev (f i)) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact at_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact at_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end GlobalTheory.VacAny

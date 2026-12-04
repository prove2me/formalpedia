-- Prove2me | solution 1 for GlobalTheory.SympChangeGen.leviM_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:12:11.549647+00:00
-- url     : https://prove2.me/submissions/87901102-80d5-4e45-a9fb-b7038695c18c

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedByElementary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympChangeGen
open Matrix GlobalTheory.SympChange
variable {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.SympChangeGen
theorem _root_.solution (A : Matrix κ κ K) (h : IsUnit A.det) :
    leviM A ∈ Submonoid.closure (gens (F := K) (κ := κ)) :=
  Submonoid.subset_closure (Or.inl (Or.inl ⟨A, h, rfl⟩))
end GlobalTheory.SympChangeGen

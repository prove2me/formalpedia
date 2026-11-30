-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedSourceCountExecutionFactory.Seed.finish
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T12:26:57.074891+00:00
-- url     : https://prove2.me/submissions/6bcf1962-ed0f-4616-bf78-9e6f70e5a0c0

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_a9.hex_34.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_SourceCountExecutionFactory
import Definitions.hex_35.hex_d1.Def_Submission_ThreeSum_TernarySourceWeightSeed
import Definitions.hex_1c.hex_67.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernarySourceCountWeightSeed
import Theorems.hex_39.hex_3d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedSourceCountExecutionFactory_Seed_transport
import Theorems.hex_26.hex_a4.Thm_ThreeSum_LightTernaryBankAssembly_layout
import Theorems.hex_f5.hex_56.Thm_ThreeSum_TernarySourceExecutionFactory_Ready_transport
import Theorems.hex_b0.hex_01.Thm_ThreeSum_TernarySourceExecutionFactory_Seed_finish
import Theorems.hex_90.hex_d1.Thm_ThreeSum_TernarySourceExecutionFactory_Seed_transport
import Theorems.hex_31.hex_91.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankAssembly_layout
import Theorems.hex_c8.hex_4c.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedCountExecutionFactory_Ready_transport


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedSourceCountExecutionFactory
open Light TernaryJointType
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedSourceCountExecutionFactory
namespace Seed
theorem _root_.solution {N : ℕ} {S : Setup N} {lim : Limits} {d boundary : ℕ}
    {μ ν : ℕ→ℤ} {leftWeight rightWeight : ℕ→ℤ}
    (H : Seed S lim d boundary μ leftWeight rightWeight) (hkeep : Kept μ ν boundary)
    (hleftRead : ∀ i<S.left.NL, ν (S.left.weightBase+i)=leftWeight i)
    (hrightRead : ∀ i<S.right.NL, ν (S.right.weightBase+i)=rightWeight i) :
    Ready S lim d ν leftWeight rightWeight where
  layout := H.layout
  left := (H.left.transport hkeep H.leftInputBefore H.leftCodesBefore H.leftPowersBefore).finish hleftRead
  right := (H.right.transport hkeep H.rightInputBefore H.rightCodesBefore H.rightPowersBefore).finish hrightRead
  front := H.front.transport hkeep H.frontCodesBefore H.frontRecordsBefore
  depth := H.depth
end Seed
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedSourceCountExecutionFactory

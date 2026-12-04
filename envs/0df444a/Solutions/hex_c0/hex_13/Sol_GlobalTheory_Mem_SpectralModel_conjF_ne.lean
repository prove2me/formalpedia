-- Prove2me | solution 1 for GlobalTheory.Mem.SpectralModel.conjF_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:09:16.042746+00:00
-- url     : https://prove2.me/submissions/a3bd3dec-bb93-43fe-b1f9-fb76bbb88a50

import Mathlib
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SpectralModel
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Loc NumberField IsDedekindDomain
namespace GlobalTheory.Mem.SpectralModel
theorem _root_.solution (B : Pre) : B.conjF ≠ AlgHom.id B.host.F B.host.E := by
  letI := B.host.cmStar
  intro h
  have hs : Function.Surjective (algebraMap B.host.F B.host.E) := fun a =>
    (B.sp.cm.fixed a).1 (AlgHom.congr_fun h a)
  have h2 := B.sp.cm.deg2
  have h1 : Module.finrank B.host.F B.host.E = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap B.host.F B.host.E)
      ⟨(algebraMap B.host.F B.host.E).injective, hs⟩).finrank_eq, Module.finrank_self]
  omega
end GlobalTheory.Mem.SpectralModel

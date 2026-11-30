-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.MemConj.denseRange_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:15.188276+00:00
-- url     : https://prove2.me/submissions/0da620ef-82fe-449b-9b89-45047d04a8ca

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
import Theorems.hex_aa.hex_11.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_denseRange_algebraMap_Kp
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.MemConj
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.MemConj
theorem _root_.solution (w : Pl F) : DenseRange (rat : Q d β F → Q d β (Kp w)) := by
  have D := denseRange_algebraMap_Kp (F := F) w
  have h := D.prodMap (D.prodMap (D.prodMap D))
  have h2 := ((qHomeo (d := d) (β := β) (R := Kp w)).symm.surjective.denseRange).comp h
    (qHomeo (d := d) (β := β) (R := Kp w)).symm.continuous
  refine Dense.mono ?_ h2
  rintro _ ⟨⟨a, b, c, e⟩, rfl⟩
  exact ⟨⟨a, b, c, e⟩, rfl⟩
end GlobalTheory.CompanionTheory.PlaneSA.MemConj

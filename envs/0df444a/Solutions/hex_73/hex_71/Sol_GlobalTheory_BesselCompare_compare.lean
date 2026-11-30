-- Prove2me | solution 1 for GlobalTheory.BesselCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:26:47.91604+00:00
-- url     : https://prove2.me/submissions/41562278-8d05-407d-a1fb-69b7b867443a

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_07.hex_59.Thm_GlobalTheory_BesselCompare_same_toBes
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_BesselCompare_clause_iff
import Theorems.hex_75.hex_7c.Thm_GlobalTheory_BesselCompare_exists_same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselCompare
theorem _root_.solution {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (hι : HSpace.IsIsomEmb A B ι) :
    (∀ d : BesselDatum A B ι, ∃ b : BesDat A B ι, (b.y : GA D B) = 1 ∧ (∀ i, b.c i = d.θ) ∧ Same b d) ∧
    (∀ (b : BesDat A B ι) (θ : D.host.E), θ ≠ 0 → ∃ d : BesselDatum A B ι, d.θ = θ ∧ Same b d) ∧
    ∀ (b : BesDat A B ι) (d : BesselDatum A B ι), Same b d → (b.y : GA D B) = 1 → ∀ ψ μ 𝓕 s φ F C a,
      ClauseFlag ψ b μ 𝓕 s φ F C a ↔ ClauseDual ψ d μ 𝓕 s φ F C a :=
  ⟨fun d => ⟨toBes d, rfl, fun _ => rfl, same_toBes d⟩, exists_same hι, fun _ _ h hy => clause_iff h hy⟩
end GlobalTheory.BesselCompare

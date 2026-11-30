-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.MemConj.conj_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:58:22.318149+00:00
-- url     : https://prove2.me/submissions/80a7ece4-22bf-4217-a787-e3440611ff30

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_conj_mem_SAQ
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (s : Pl F) {δ δ' : Q d β F} (h1 : δ * δ' = 1) (h2 : δ' * δ = 1)
    {x : Q d β (AF F)} (hx : x ∈ closure (SAQ d β s)) :
    (rat δ : Q d β (AF F)) * x * rat δ' ∈ closure (SAQ d β s) := by
  have hc : Continuous fun y : Q d β (AF F) => (rat δ : Q d β (AF F)) * y * rat δ' :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hsub : closure (SAQ d β s) ⊆
      (fun y : Q d β (AF F) => (rat δ : Q d β (AF F)) * y * rat δ') ⁻¹' closure (SAQ d β s) := by
    refine closure_minimal (fun y hy => subset_closure ?_) (isClosed_closure.preimage hc)
    exact conj_mem_SAQ s h1 h2 hy
  exact hsub hx
end GlobalTheory.CompanionTheory.PlaneSA.MemConj

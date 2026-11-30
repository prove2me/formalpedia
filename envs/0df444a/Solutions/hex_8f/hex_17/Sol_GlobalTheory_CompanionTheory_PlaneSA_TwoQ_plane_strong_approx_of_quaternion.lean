-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.plane_strong_approx_of_quaternion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:41:38.597781+00:00
-- url     : https://prove2.me/submissions/cf48c25c-9dd2-4827-8648-05b87c5216f8

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_e3.hex_31.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_idem_proj
import Theorems.hex_30.hex_66.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_exists_supp
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_exists_basis
import Theorems.hex_4e.hex_bd.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_exists_split_place
import Theorems.hex_35.hex_36.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_toHA_mem_closure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.TwoQ
namespace GlobalTheory.CompanionTheory.PlaneSA.TwoQ
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ β : F, β ≠ 0 → ∀ d : F, (∀ r : F, r ^ 2 ≠ d) → ∀ ξ : E, ξ ^ 2 = algebraMap F E d → σ ξ = -ξ →
    (∀ s : Pl F, (∃ x : Q d β (Kp s), x ≠ 0 ∧ qn x = 0) → QSA d β s) → HermitianPlaneStrongApprox σ β := by
  intro F E _ _ _ _ _ σ hcm β _ d hd ξ hξ hσ hQ S₁ S₂ ε hε hnc T₁ T₂ δ hδ g hg
  obtain ⟨b, hb0, hb1⟩ := exists_basis hcm.2.2.1 hd hξ
  have hδ0 : ∀ u, u ∉ ((T₁.disjSum T₂ : Finset (Pl F)) : Set (Pl F)) → proj u δ = 0 := fun u hu =>
    (idem_proj hδ u).2 (fun h => hu (Finset.mem_coe.2 h))
  obtain ⟨s, hsS, hiso⟩ := exists_split_place hb0 hb1 σ hξ hσ hε hnc
  obtain ⟨x, hx, hT, rfl⟩ := exists_supp hb0 hb1 σ hξ hσ hδ0 hg
  exact toHA_mem_closure σ hξ hσ hε hsS hx (hQ s hiso (T₁.disjSum T₂) hT)
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ

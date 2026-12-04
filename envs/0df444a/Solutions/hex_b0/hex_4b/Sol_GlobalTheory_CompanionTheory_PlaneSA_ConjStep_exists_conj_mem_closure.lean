-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ConjStep.exists_conj_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:51:57.985612+00:00
-- url     : https://prove2.me/submissions/5a3c88ee-e7ee-4680-acee-0b549375d636

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_0d.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionConjugateApproximationStatement
import Definitions.hex_80.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFiniteStatement
import Definitions.hex_be.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosure
import Theorems.hex_1f.hex_74.Thm_GlobalTheory_CompanionTheory_PlaneSA_ConjStep_conj_mem_SAQ
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_50.hex_84.Thm_GlobalTheory_T_quaternion_class_number_finite
import Theorems.hex_49.hex_d8.Thm_GlobalTheory_T_quaternion_conjugate_approximation
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_e3.hex_2c.Thm_GroundTheory_Automorphic_SqNorm_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ConjStep
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ConjStep
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F), (∀ x : Q d β F, qn x = 0 → x = 0) →
  ∀ s w : Pl F, (∃ x : Q d β (Kp s), x ≠ 0 ∧ qn x = 0) → w ≠ s →
  ∀ a ∈ SuppAt d β {w}, (qmap (proj w) a).re ^ 2 ≠ 1 →
    ∃ c : (Q d β (AF F))ˣ, ((c⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) * a * (c : Q d β (AF F)) ∈ closure (SAQ d β s) := by
  intro F _ _ d β hdiv s w hs hws a ha hre
  obtain ⟨C, hC, hcov⟩ := GlobalTheory.T.quaternion_class_number_finite d β hdiv
  by_contra hne
  push_neg at hne
  let f : (Q d β (AF F))ˣ × Q d β (AF F) → Q d β (AF F) := fun p =>
    ((p.1⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) * p.2 * (p.1 : Q d β (AF F))
  have hf : Continuous f :=
    ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).mul continuous_snd).mul
      (Units.continuous_val.comp continuous_fst)
  have hopen : IsOpen (f ⁻¹' (closure (SAQ d β s))ᶜ) := isClosed_closure.isOpen_compl.preimage hf
  have hsub : C ×ˢ ({a} : Set (Q d β (AF F))) ⊆ f ⁻¹' (closure (SAQ d β s))ᶜ := by
    rintro ⟨c, b⟩ ⟨-, hb⟩
    obtain rfl : b = a := hb
    exact hne c
  obtain ⟨u, v, -, hv, hCu, hav, huv⟩ := generalized_tube_lemma hC isCompact_singleton hopen hsub
  obtain ⟨b, hb, y, x, hx, h, hh, e⟩ :=
    GlobalTheory.T.quaternion_conjugate_approximation d β hdiv s w hs hws a ha hre v (hv.mem_nhds (hav rfl))
  obtain ⟨c, hc, δ, z, hy⟩ := hcov y
  exact huv (Set.mk_mem_prod (hCu hc) hb) (subset_closure (conj_mem_SAQ hx hh hy e))
end GlobalTheory.CompanionTheory.PlaneSA.ConjStep

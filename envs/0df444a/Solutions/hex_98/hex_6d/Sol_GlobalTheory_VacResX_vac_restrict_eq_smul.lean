-- Prove2me | solution 1 for GlobalTheory.VacResX.vac_restrict_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:30.862089+00:00
-- url     : https://prove2.me/submissions/345329eb-982e-41db-8275-3333560448e5

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_13.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenLatticeImageStatement
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeImageOpenStatement
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantVectorLocalSupportStatement
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumVectorIffLatticeEigenStatement
import Definitions.hex_41.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenvalueIndependentOfThetaStatement
import Definitions.hex_39.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlaneStatement
import Definitions.hex_8c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdaptedStatement
import Definitions.hex_1c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionDarbouxStatement
import Definitions.hex_4a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisHermitianUnique
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_cb.hex_d7.Thm_GlobalTheory_PsiNontriv_psiAt_ne_one
import Theorems.hex_97.hex_b4.Thm_GlobalTheory_T_compact_open_lattice_image
import Theorems.hex_82.hex_87.Thm_GlobalTheory_T_lattice_coordinate_injection_adapted
import Theorems.hex_77.hex_70.Thm_GlobalTheory_T_lattice_coordinate_injection_darboux
import Theorems.hex_cc.hex_43.Thm_GlobalTheory_T_lattice_element_decomposition_along_plane
import Theorems.hex_5b.hex_4a.Thm_GlobalTheory_T_lattice_invariant_vector_local_support
import Theorems.hex_83.hex_20.Thm_GlobalTheory_T_local_lattice_image_open
import Theorems.hex_b1.hex_0e.Thm_GlobalTheory_T_vacuum_eigenvalue_independent_of_theta
import Theorems.hex_32.hex_19.Thm_GlobalTheory_T_vacuum_vector_iff_lattice_eigen
import Theorems.hex_16.hex_1d.Thm_GlobalTheory_VacAny_continuous_psiV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.VacResX
namespace GlobalTheory.VacResX
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (r s r' s' : ℕ), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    ∀ (n₁ : ℕ) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ) (M₁ : Model σ X₁ W) (r₁ s₁ : ℕ), X₁.IsHerm σ B r₁ s₁ →
      H.IsAdapted σ B X X₁ j₀ j₁ → M₁.IsGood B.ψ →
      ∀ (j : Fin n₁ × Fin d → Fin n × Fin d) (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J)) (Fin n × Fin d)),
        Function.Injective j →
        (∀ z, co.e (incM F H.ι * z) = (Function.extend j (M₁.co.e z).1 0, Function.extend j (M₁.co.e z).2 0)) →
        (∀ z, (co.e (Matrix.vecMulVec (incV F H.x) z)).1 = 0 ∧ ∀ k, (co.e (Matrix.vecMulVec (incV F H.x) z)).2 (j k) = 0) →
        (∀ z, (co.e (Matrix.vecMulVec (incV F H.y) z)).2 = 0 ∧ ∀ k, (co.e (Matrix.vecMulVec (incV F H.y) z)).1 (j k) = 0) →
        ∀ (v : Pl F) (φ : (Fin n × Fin d → Fv F v) → ℂ), (⟨co, fun _ => 0, 0, ∅⟩ : Model σ X W).IsVac B.ψ v φ →
          ∃ c : ℂ, c ≠ 0 ∧ (fun y => φ (Function.extend j y 0)) = c • M₁.vac v := by
  intro F E _ _ _ _ _ σ B n d X W r s r' s' hB hX hW n₁ X₁ H j₀ j₁ M₁ r₁ s₁ hX₁ hH hM₁ j co hj ha hb hc v φ hφ
  obtain ⟨-, hφ0, θ, hθ, hφe⟩ := (GlobalTheory.T.vacuum_vector_iff_lattice_eigen _ B.ψ v φ).1 hφ
  have hf0 : (fun y => φ (Function.extend j y 0)) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hφ0
    have := GlobalTheory.T.lattice_coordinate_injection_adapted F E σ B n d n₁ X W X₁ H j₀ j₁ M₁ hH j co hj ha hb hc v (GlobalTheory.T.lattice_element_decomposition_along_plane F E σ B n d n₁ X W X₁ H j₀ j₁ hH v)
      (fun w hw => GlobalTheory.T.lattice_invariant_vector_local_support F E σ B n d X W r s r' s' hB hX hW co v w hw) φ θ hφe x hx
    exact fun h => this (congrFun h (x ∘ j))
  have hfe := GlobalTheory.T.lattice_coordinate_injection_darboux F E σ B n d n₁ X W X₁ H j₀ j₁ M₁ hH j co hj ha v φ θ hφe
  obtain ⟨-, hv0, θ₁, hθ₁, hve⟩ := (GlobalTheory.T.vacuum_vector_iff_lattice_eigen M₁ B.ψ v (M₁.vac v)).1 (hM₁.vac v)
  obtain ⟨oc, ooc⟩ := GlobalTheory.T.local_lattice_image_open σ B X₁ W r₁ s₁ r' s' hX₁ hW M₁.co v
  obtain ⟨c, hc'⟩ := GlobalTheory.T.compact_open_lattice_image v (GlobalTheory.LatVac.psiAt B.ψ v) (GlobalTheory.VacAny.continuous_psiV hB.std.1 v)
    (GlobalTheory.PsiNontriv.psiAt_ne_one B.ψ hB.std v) (GlobalTheory.LatVac.locCo M₁.co v) (latAtV X₁ W v) oc ooc
    (fun w hw => GlobalTheory.T.lattice_invariant_vector_local_support F E σ B n₁ d X₁ W r₁ s₁ r' s' hB hX₁ hW M₁.co v w hw)
    (fun γ => B.ψ (⅟(2 : AF F) * symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ₁ : E)) (incM F X₁.J) (incM F W.J) γ γ))
    (M₁.vac v) (fun y => φ (Function.extend j y 0)) hv0 hve
    (fun γ hγ => by rw [hfe γ hγ, GlobalTheory.T.vacuum_eigenvalue_independent_of_theta F E σ B n₁ d X₁ W r₁ s₁ r' s' hB hX₁ hW v θ θ₁ hθ hθ₁ γ hγ])
  refine ⟨c, ?_, hc'⟩
  rintro rfl
  exact hf0 (by rw [hc', zero_smul])
end GlobalTheory.VacResX

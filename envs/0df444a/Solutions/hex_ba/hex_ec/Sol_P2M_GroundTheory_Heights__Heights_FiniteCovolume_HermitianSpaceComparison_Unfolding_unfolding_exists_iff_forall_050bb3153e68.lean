-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_unfolding_exists_iff_forall_050bb3153e68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:10:07.493503+00:00
-- url     : https://prove2.me/submissions/c8dfefbf-bc84-47c2-bc23-4daa363f72fd

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Theorems.hex_1a.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_exists_iff_forall_isFundamentalDomain_0bf96b487955
import Theorems.hex_77.hex_05.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_below_invariant_8c2c8d547116
import Theorems.hex_4f.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_vecStabGroup_discrete_89355c18dc96
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_04.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchLatticeDiscrete_proof_fb679be34432
import Theorems.hex_c9.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DiscreteFundamentalDomain_proof_acd672081314
import Theorems.hex_8c.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DualIndexFinite_proof_70422a17ab2f
import Theorems.hex_f9.hex_95.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ScalingLaw_proof_08e97b3dc7f3
import Theorems.hex_67.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingIntegral_proof_b9fae41b4f39
import Theorems.hex_a8.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VecAtNeZero_proof_8dea7b49204d
import Theorems.hex_2f.hex_25.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_measurableSet_below_0126053ea997


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
attribute [local instance] archMulAction
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) (M : Majorant h v)
    (μ : Measure (archUnitary h v)) [μ.IsHaarMeasure] (D : ℕ) (La : AddSubgroup W) (x₀ : W)
    (hLa : IsDIntegral h D La) :
    (∃ FD : Set (archUnitary h v), IsFundamentalDomain (vecStabGroup h v La x₀) FD μ ∧
      ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ t : ℝ, 0 < t →
        μ (FD ∩ {g | M.len (invApply g (vecAt v x₀)) < t}) =
          C * ENNReal.ofReal (t ^ (2 * finrank ℚ F * (finrank E W - 1)))) ↔
    (∀ s : Set (archUnitary h v), IsFundamentalDomain (vecStabGroup h v La x₀) s μ →
      μ (s ∩ {g | M.len (invApply g (vecAt v x₀)) < 1}) < ⊤ ∧
      ∀ t : ℝ, 0 < t → μ (s ∩ {g | M.len (invApply g (vecAt v x₀)) < t}) =
        ENNReal.ofReal t ^ (2 * finrank ℚ F * (finrank E W - 1)) *
          μ (s ∩ {g | M.len (invApply g (vecAt v x₀)) < 1})) := by
  have hdisc := vecStabGroup_discrete h v La hLa.isLattice x₀
  have : Countable (vecStabGroup h v La x₀) :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨FD, -, hFD⟩ := DiscreteFundamentalDomain.proof (archUnitary h v) μ _ hdisc
  exact exists_iff_forall_isFundamentalDomain (2 * finrank ℚ F * (finrank E W - 1))
    (fun t => {g : archUnitary h v | M.len (invApply g (vecAt v x₀)) < t})
    (fun t => measurableSet_below M (vecAt v x₀) t) (below_invariant h v M La x₀)
    (fun g => by
      obtain ⟨n, hn⟩ := exists_nat_gt (M.len (invApply g (vecAt v x₀)))
      exact ⟨n, hn.trans (lt_add_one _)⟩) ⟨FD, hFD⟩
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding

-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.sample_not_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:03:31.137037+00:00
-- url     : https://prove2.me/submissions/9106fd03-25e8-400a-9fbc-ef027dc903d8

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_f3.hex_c5.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_tie_recordOf
import Theorems.hex_61.hex_25.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_not_equiv
import Theorems.hex_31.hex_cc.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_testMap_proj
import Theorems.hex_56.hex_33.Thm_P2M_Formalism_L2_Indef_Examples__conjAt_6819ae325d9e
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.Proof.DualMatrixMetricMeans
theorem _root_.solution (v0 : InfinitePlace Examples₂.K3) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (v₀ : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (w : HeightOneSpectrum (𝓞 Examples₂.K3)) :
    ∃ (hW : (Examples₂.two.df Examples₂.K3 v0).WF) (S : IndefRows (Examples₂.two.df Examples₂.K3 v0))
      (O : FunData Examples₂.K3 (Examples₂.two.df Examples₂.K3 v0)) (XM : _) (vm : _) (e : _) (C x ε : ℝ),
      LinTie O XM vm ∧ NumTie O E {v₀} e C (numB x ε) ∧ TestMap _ XM vm ∧ 1 ≤ x ∧
        LeafIP S.toIndefData O C (numB x ε) ∧ ¬ MeanBounds C hW S XM vm E {v₀} e O.k O.tt x ε := by
  let S : IndefRows (Examples₂.two.df Examples₂.K3 v0) := Examples₂.two.what₂ (a := 3) (kap := fun _ => 2) (l := fun _ => 5)
    (Examples₂.pairSet_conj w) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  have wf := Examples₂.two.wf Examples₂.K3 v0 (Examples₂.conjAt v0)
  have hT := testMap_proj (Examples₂.two.df Examples₂.K3 v0)
  have ht := fun C b => tie_recordOf (Examples₂.two.df Examples₂.K3 v0) (fun _ => 1)
    (Matrix.toLin (Pi.basisFun Examples₂.K3 _) (Pi.basisFun Examples₂.K3 _).dualBasis
      ((Examples₂.two.df Examples₂.K3 v0).Pq (Examples₂.two.base Examples₂.K3 v0).μ0)) E {v₀} v₀ 6 1 5 7 11 13 C b
  obtain ⟨C, x, ε, -, hx, h1, h2⟩ := not_equiv wf S _ _ _ E (ht 0 0).1 rfl rfl
    (Fintype.card_pos_iff.2 ⟨()⟩) hT
  exact ⟨wf, S, _, _, _, _, C, x, ε, (ht 0 0).1, (ht C (numB x ε)).2, hT, hx, h1, h2 _ _⟩
end GlobalTheory.Proof.DualMatrixMetricMeans

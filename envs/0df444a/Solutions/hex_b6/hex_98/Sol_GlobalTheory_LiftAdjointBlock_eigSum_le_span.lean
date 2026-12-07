-- Prove2me | solution 1 for GlobalTheory.LiftAdjointBlock.eigSum_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:20:55.000641+00:00
-- url     : https://prove2.me/submissions/68aba188-c71a-42f0-918d-6b5f3e4d3d8e

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_a4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamilySplitOperatorsEqLabelOperatorsModels
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrimeStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_28.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeAdjointThetaLiftLeBlockEigenspaceSpan
import Theorems.hex_2b.hex_6f.Thm_GlobalTheory_LiftAdjointBlock_span_eigSum_le
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.LiftAdjointBlock
open Formalism.L2.Col
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W] {σ : K →+* ℂ}
namespace GlobalTheory.LiftAdjointBlock
theorem _root_.solution [FiniteDimensional K V] [FiniteDimensional ℂ W] (j : V →ₛₗ[σ] W) {op : I → Module.End K V}
    {opC : I → Module.End ℂ W} (hj : ∀ i x, j (op i x) = opC i (j x)) (hsp : Submodule.span ℂ (Set.range j) = ⊤)
    (hc : PairComm op) (hs : SplitOver op) (hcC : PairComm opC) (Q : (I → ℂ) → Prop) :
    eigSum opC Q ≤ Submodule.span ℂ (j '' (eigSum op (fun s => Q fun i => σ (s i)) : Set V)) := by
  have hA := span_eigSum_le j hj Q
  have hB := span_eigSum_le j hj fun y => ¬ Q y
  have htop : Submodule.span ℂ (j '' (eigSum op (fun s => Q fun i => σ (s i)) : Set V)) ⊔
      Submodule.span ℂ (j '' (eigSum op (fun s => ¬ Q fun i => σ (s i)) : Set V)) = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      ((isCompl_eigSum hc hs (fun s => Q fun i => σ (s i))).sup_eq_top ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule K V)))
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨a, ha, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨b, hb, rfl⟩))
  have hd := (disjoint_eigSum hcC (C := Q) (C' := fun y => ¬ Q y) fun _ h h' => h' h).mono_right hB
  calc eigSum opC Q = (Submodule.span ℂ (j '' (eigSum op (fun s => Q fun i => σ (s i)) : Set V)) ⊔
      Submodule.span ℂ (j '' (eigSum op (fun s => ¬ Q fun i => σ (s i)) : Set V))) ⊓ eigSum opC Q := by
        rw [htop, top_inf_eq]
    _ ≤ _ := by rw [sup_inf_assoc_of_le _ hA, hd.symm.eq_bot, sup_bot_eq]
end GlobalTheory.LiftAdjointBlock

-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.integral_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:38.814481+00:00
-- url     : https://prove2.me/submissions/59329b4e-7140-4a30-b000-0ed42dab0a1e

import Mathlib
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf
import Definitions.hex_b5.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsCompactOfFinite
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierUniquenessOfOpenSubgroup
import Definitions.hex_90.hex_55.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralCompAddEquiv
import Theorems.hex_77.hex_a4.Thm_GlobalTheory_SplitLagrF_integral_comp_addEquiv
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_5c.hex_7b.Thm_GlobalTheory_AdelicMatrixLatticeF_lattice
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_95.hex_f9.Thm_GlobalTheory_HeisThetaF_isTopologicalRing_AEF
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_99.hex_cd.Thm_GlobalTheory_SplitLagrF_isClosed_conjHalf
import Theorems.hex_7c.hex_72.Thm_GlobalTheory_SplitLagrF_mul_mem_conjHalf
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
namespace GlobalTheory.SplitLagrF
theorem _root_.solution (e : AEF F E) [MeasurableSpace (conjHalf σ e nS nT)] [BorelSpace (conjHalf σ e nS nT)]
    [IsTopologicalAddGroup (WOF F E nS nT)]
    (μ : Measure (conjHalf σ e nS nT)) [μ.IsAddHaarMeasure] (M : Matrix (Fin nT) (Fin nT) (AF F ⊗[F] E))
    (hM : IsUnit M.det) : ∃ r : ℝ, 0 < r ∧ ∀ φ : WOF F E nS nT → ℂ,
      ∫ x : conjHalf σ e nS nT, φ (M * x.1) ∂μ = r * ∫ x : conjHalf σ e nS nT, φ x.1 ∂μ := by
  obtain ⟨-, i2, i3, i4, -⟩ := GlobalTheory.AdelicMatrixLatticeF.lattice F E nS nT
  have := GlobalTheory.HeisThetaF.isTopologicalRing_AEF (F := F) (E := E)
  have : LocallyCompactSpace (conjHalf σ e nS nT) :=
    (isClosed_conjHalf e).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (conjHalf σ e nS nT) := Topology.IsInducing.subtypeVal.secondCountableTopology
  let T : conjHalf σ e nS nT ≃+ conjHalf σ e nS nT :=
    { toFun := fun x => ⟨M * x.1, mul_mem_conjHalf M x.2⟩
      invFun := fun x => ⟨M⁻¹ * x.1, mul_mem_conjHalf M⁻¹ x.2⟩
      left_inv := fun x => Subtype.ext (Matrix.nonsing_inv_mul_cancel_left M x.1 hM)
      right_inv := fun x => Subtype.ext (Matrix.mul_nonsing_inv_cancel_left M x.1 hM)
      map_add' := fun x y => Subtype.ext (Matrix.mul_add M x.1 y.1) }
  have hc : Continuous T := by
    show Continuous fun x : conjHalf σ e nS nT => (⟨M * x.1, mul_mem_conjHalf M x.2⟩ : conjHalf σ e nS nT)
    exact Continuous.subtype_mk (continuous_const.matrix_mul continuous_subtype_val) _
  have hc' : Continuous T.symm := by
    show Continuous fun x : conjHalf σ e nS nT => (⟨M⁻¹ * x.1, mul_mem_conjHalf M⁻¹ x.2⟩ : conjHalf σ e nS nT)
    exact Continuous.subtype_mk (continuous_const.matrix_mul continuous_subtype_val) _
  obtain ⟨r, hr, hφ⟩ := integral_comp_addEquiv μ T hc hc'
  exact ⟨r, hr, fun φ => hφ fun x => φ x.1⟩
end GlobalTheory.SplitLagrF

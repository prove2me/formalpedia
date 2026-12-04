-- Prove2me | solution 1 for GlobalTheory.DefiniteForms.kfin_of_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:09.141249+00:00
-- url     : https://prove2.me/submissions/f5518bb5-113f-4c7c-91c0-ba1546a68776

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalEigenspaceSumSqInvariantFieldsAStatement
import Definitions.hex_79.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKerAevalOfEigenspacesStatement
import Definitions.hex_99.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfFiniteDimensionalTranslationStableStatement
import Definitions.hex_9a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefiniteStatement
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteHermitianEqPmGramUnitaryCompactStatement
import Definitions.hex_ef.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntertwineAeval
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulAntiOfUnitary
import Theorems.hex_c9.hex_2d.Thm_GlobalTheory_DefiniteForms_finite_translates
import Theorems.hex_24.hex_af.Thm_GlobalTheory_DefiniteForms_isCompact_unitary
import Theorems.hex_49.hex_32.Thm_GlobalTheory_DefiniteForms_exists_secInf
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_DefiniteForms_gelf_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e1.hex_1b.Thm_GlobalTheory_SmoothForms_RealPts_realPoints
import Theorems.hex_c9.hex_b7.Thm_GlobalTheory_SmoothForms_smooth_iff
import Theorems.hex_0b.hex_f8.Thm_GlobalTheory_SmoothForms_sum_atPlace
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteForms
open GlobalTheory.SmoothForms Filter Topology
open scoped ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfF D} {V : HSp D}
namespace GlobalTheory.DefiniteForms
theorem _root_.solution (hθ : IsInfFam θ) (hs : V.SigOK) (hd : V.IsDefinite) {φ : GA D V → ℂ} (h : IsAutFunSm θ V φ) :
    IsAutFunDef V φ := by
  classical
  have R := RealPts.realPoints D |>.2 θ hθ V
  refine ⟨h.toIsAutFun, ?_⟩
  obtain ⟨W, hW, hφ, hst⟩ := h.zfin
  choose X hX hg using gelf_one R hs hd
  have : FiniteDimensional ℂ (W.comap (SmF θ V).subtype) :=
    FiniteDimensional.of_injective ((SmF θ V).subtype.restrict (p := W.comap (SmF θ V).subtype) (q := W) fun _ hx => hx)
      fun x y hxy => by
        have h' := congrArg Subtype.val hxy
        exact Subtype.ext (Subtype.ext h')
  have key := finite_translates (isLieData R) (hasLog R) (isCompact_unitary R hs hd)
    (fun p : D.what₂.Tau × Fin V.rank × Fin V.rank × Bool => (atPlace V p.1 (X p.1 p.2) : LieN V)) ?_
    (W.comap (SmF θ V).subtype) (fun f hf => ?_) (φ := ⟨φ, (smooth_iff R φ).1 h.smooth⟩) hφ
  · obtain ⟨M, hM, hm⟩ := key
    refine Submodule.finiteDimensional_of_le (S₂ := M) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_secInf hθ R hk
    exact hm u hu
  · rw [eq_top_iff]
    intro Y _
    have : Y = ∑ τ, (atPlace V τ (Y τ) : LieN V) := (sum_atPlace Y).symm
    rw [this]
    refine sum_mem fun τ _ => ?_
    have hY : (Y τ : LieAt V τ) ∈ Submodule.span ℝ (Set.range (X τ)) := hX τ ▸ Submodule.mem_top
    generalize (Y τ : LieAt V τ) = Z at hY
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨(τ, i), rfl⟩
    | zero => rw [atPlace, Pi.single_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [atPlace, Pi.single_add]; exact add_mem hx hy
    | smul c x _ hx => rw [atPlace, Pi.single_smul]; exact Submodule.smul_mem _ c hx
  · rw [Fintype.sum_prod_type, LinearMap.sum_apply]
    refine sum_mem fun τ _ => ?_
    change ((∑ i, opInf R (atPlace V τ (X τ i)) * opInf R (atPlace V τ (X τ i))) f).1 ∈ W
    rw [hg]
    exact neg_mem (hst τ 1 _ hf)
end GlobalTheory.DefiniteForms

-- Prove2me | solution 1 for GlobalTheory.CarriedPart.core_witness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:09:46.593586+00:00
-- url     : https://prove2.me/submissions/79772c05-1be5-44cb-84f4-75e0b2945fed

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeakStatement
import Definitions.hex_02.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsEqOfSameEigensystemThetaAdjointStatement
import Definitions.hex_a9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperatorsStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelVectorGoodTypeStableSubspace
import Definitions.hex_08.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodFormsBaseLevelIffGoodProjection
import Definitions.hex_91.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeComplexPointsLevelFormsEqGoodForms
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_59.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGoodRationalEigenformHittingCarriedPart
import Theorems.hex_c3.hex_bd.Thm_GlobalTheory_CarriedPart_eig_of_normal
import Theorems.hex_40.hex_5c.Thm_GlobalTheory_CarriedPart_inner_eq_zero_of_eig
import Theorems.hex_92.hex_7d.Thm_GlobalTheory_CarriedPart_mem_of_components
import Theorems.hex_da.hex_c1.Thm_GlobalTheory_CarriedPart_exists_rational_eig
import Theorems.hex_4e.hex_17.Thm_GlobalTheory_CarriedPart_map_maxGen
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_25.hex_be.Thm_Formalism_IndefR_Cx_map_maxGen
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_17.hex_50.Thm_GlobalTheory_SphLabelOps_SameDC_symm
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
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CarriedPart
variable {D : D7}
open Formalism.L2.Col
variable {K V Hv Hw I ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [NormedAddCommGroup Hv] [InnerProductSpace ℂ Hv] [FiniteDimensional ℂ Hv]
  [NormedAddCommGroup Hw] [InnerProductSpace ℂ Hw] [FiniteDimensional ℂ Hw] {σ : K →+* ℂ}
namespace GlobalTheory.CarriedPart
theorem _root_.solution (j : V →ₛₗ[σ] Hv) (θ : Hv →ₗ[ℂ] Hw)
    (hli : ∀ (n : ℕ) (v : Fin n → V), LinearIndependent K v → LinearIndependent ℂ fun i => j (v i))
    (op : I → Module.End K V) (T : I → Module.End ℂ Hv) (S : I → Module.End ℂ Hw) (hint : ∀ i x, j (op i x) = T i (j x))
    (hc : PairComm op) (hs : SplitOver op) (Gd : Submodule K V) (hG : ∀ i, ∀ x ∈ Gd, op i x ∈ Gd)
    (hTn : ∀ i, Commute (T i) (LinearMap.adjoint (T i))) (hθS : ∀ i y, θ (T i y) = S i (θ y))
    (Wp : ι → Submodule ℂ Hw) (lab : ι → I → ℂ) (hSev : ∀ c i, ∀ v ∈ Wp c, S i v = lab c i • v)
    (hSadj : ∀ c i, ∀ v ∈ Wp c, ∃ ν : ℂ, LinearMap.adjoint (S i) v = ν • v)
    (hTy : ∀ c i, ∀ w ∈ Wp c, T i (LinearMap.adjoint θ w) = lab c i • LinearMap.adjoint θ w)
    (horth : ∀ c c', Wp c ≠ Wp c' → ∀ x ∈ Wp c, ∀ x' ∈ Wp c', ⟪x, x'⟫_ℂ = 0) (hsup : ∀ y, θ y ∈ ⨆ c, Wp c)
    (hsep : ∀ c c', ∀ w ∈ Wp c, ∀ w' ∈ Wp c', LinearMap.adjoint θ w ≠ 0 → LinearMap.adjoint θ w' ≠ 0 → lab c = lab c' → Wp c = Wp c')
    (c : ι) {w : Hw} (hw : w ∈ Wp c) (hyS : LinearMap.adjoint θ w ∈ Submodule.span ℂ (j '' (Gd : Set V)))
    (hy : θ (LinearMap.adjoint θ w) ≠ 0) :
    ∃ (sy : I → K) (x : V), x ∈ Gd ∧ (∀ i, op i x = sy i • x) ∧ θ (j x) ∈ Wp c ∧ θ (j x) ≠ 0 ∧ lab c = fun i => σ (sy i) := by
  have hy0 : LinearMap.adjoint θ w ≠ 0 := fun h0 => hy (by rw [h0, map_zero])
  obtain ⟨sy, hsy, hyE⟩ := exists_rational_eig j hli op T hint hc hs Gd hG (lab c) hyS hy0 fun i => hTy c i w hw
  obtain ⟨x, hxS, hxθ⟩ : ∃ x ∈ (Gd ⊓ eigAt op sy : Submodule K V), θ (j x) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h1 : Submodule.span ℂ (j '' ((Gd ⊓ eigAt op sy : Submodule K V) : Set V)) ≤ LinearMap.ker θ :=
      Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact hno x hx)
    exact hy (h1 hyE)
  have hxe : ∀ i, op i x = sy i • x := by
    intro i
    have hg := (Submodule.mem_iInf _).1 hxS.2 i
    have he := eig_of_normal (T i) (hTn i) _ (map_maxGen j (op i) (T i) (fun z => hint i z) (sy i) hg)
    have hz : j (op i x - sy i • x) = 0 := by
      rw [map_sub, map_smulₛₗ, hint, he, sub_self]
    by_contra hne
    have h2 : LinearIndependent K (fun _ : Fin 1 => op i x - sy i • x) :=
      linearIndependent_unique_iff.2 (sub_ne_zero.2 hne)
    exact (hli 1 _ h2).ne_zero 0 hz
  refine ⟨sy, x, hxS.1, hxe, ?_, hxθ, hsy⟩
  refine mem_of_components Wp horth (hsup _) c fun c' v hv hvu => ?_
  have hv0 : LinearMap.adjoint θ v ≠ 0 := by
    intro h0
    apply hvu
    rw [← LinearMap.adjoint_inner_left, h0, inner_zero_left]
  refine (hsep c c' w hw v hv hy0 hv0 (funext fun i => ?_)).symm
  have hTu : S i (θ (j x)) = lab c i • θ (j x) := by
    rw [← hθS, ← hint, hxe i, map_smulₛₗ, map_smul, hsy]
  by_contra hne
  obtain ⟨ν, hν⟩ := hSadj c' i v hv
  have h0 := inner_eq_zero_of_eig (S i) hTu (hSev c' i v hv) hν hne
  apply hvu
  rw [← inner_conj_symm, h0, map_zero]
end GlobalTheory.CarriedPart

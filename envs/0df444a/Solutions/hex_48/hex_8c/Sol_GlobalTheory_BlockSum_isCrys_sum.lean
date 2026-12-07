-- Prove2me | solution 1 for GlobalTheory.BlockSum.isCrys_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:43:32.868731+00:00
-- url     : https://prove2.me/submissions/96a68dab-b641-42b3-a615-3e4d9901e0cd

import Mathlib
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasString
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockIsTheRun
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModel
import Theorems.hex_f3.hex_49.Thm_GlobalTheory_BlockSum_finrank_eq_sum
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_BlockSum_mem_Dcris_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_44.hex_a2.Thm_GlobalTheory_CoeffExt_mem_Dcris_iff
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockSum
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module LL (V i)] [∀ i, Module Qp (V i)]
    [∀ i, IsScalarTower Qp LL (V i)]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : ∀ i, Representation LL G (V i)} {ρ' : Representation LL G V'} {E : V' ≃ₗ[LL] (∀ i, V i)}
    (hE : ∀ g x i, E (ρ' g x) i = ρ i g (E x i))
include hE
namespace GlobalTheory.BlockSum
theorem _root_.solution [∀ i, FiniteDimensional LL (V i)] (h : ∀ i, IsCrys PD (ρ i)) : IsCrys PD ρ' := by
  have hK : FiniteDimensional Qp K₀ := by
    have := PD.finK
    exact Module.Finite.of_injective (IsScalarTower.toAlgHom Qp K₀ K).toLinearMap (algebraMap K₀ K).injective
  have : ∀ i, FiniteDimensional LL ↥(Dcris PD (ρ i)) := fun i => by
    rcases subsingleton_or_nontrivial (V i) with hs | hs
    · infer_instance
    · exact Module.finite_of_finrank_pos (h i ▸ Nat.mul_pos finrank_pos finrank_pos)
  unfold IsCrys at h ⊢
  rw [finrank_eq_sum (tensComp E B) _ _ (mem_Dcris_iff PD hE), E.finrank_eq, Module.finrank_pi_fintype,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i
end GlobalTheory.BlockSum

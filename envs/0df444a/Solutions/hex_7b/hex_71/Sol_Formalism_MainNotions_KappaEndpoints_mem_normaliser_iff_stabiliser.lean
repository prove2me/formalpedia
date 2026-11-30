-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.mem_normaliser_iff_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:35:06.897356+00:00
-- url     : https://prove2.me/submissions/ae05a32d-8a2e-49df-961c-e973c56e9643

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_20.hex_ca.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_mul
import Theorems.hex_d4.hex_97.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_one
import Theorems.hex_bc.hex_f3.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_inv
import Theorems.hex_8f.hex_69.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_M
import Theorems.hex_c1.hex_df.Thm_Formalism_MainNotions_KappaEndpoints_ng_M_eq
import Theorems.hex_f0.hex_7c.Thm_Formalism_MainNotions_KappaEndpoints_ng_span_frame
import Theorems.hex_6c.hex_f6.Thm_Formalism_MainNotions_KappaEndpoints_ng_coef_of_M
import Theorems.hex_54.hex_01.Thm_Formalism_MainNotions_KappaEndpoints_ng_N_Xp
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_72.hex_db.Thm_Formalism_MainNotions_BridgeLemma_mem_NSet_of_mem_N
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hX : H.Xp P.A.f ⊓ H.Xp P.B.f = ⊥) {κ : V ≃ₗ[E] V} :
    κ ∈ P.K0 ↔ κ ∈ P.St ∧ img κ (ngM (M := M) P.A.f P.B.f) = ngM (M := M) P.A.f P.B.f := by
  constructor
  · intro hκ
    unfold FPair.K0 at hκ
    induction hκ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨hxS, hint⟩ := hx
      refine ⟨hxS, ?_⟩
      rw [ng_img_M]
      exact ng_M_eq (ng_span_frame P.A (mem_NSet_of_mem_N P.A hxS.1) (fun a b => (hint a b).1))
        (ng_span_frame P.B (mem_NSet_of_mem_N P.B hxS.2) (fun a b => (hint a b).2))
    | one => exact ⟨P.St.one_mem, ng_img_one _⟩
    | mul x y _ _ hx hy => exact ⟨P.St.mul_mem hx.1 hy.1, by rw [ng_img_mul, hy.2, hx.2]⟩
    | inv x _ hx => exact ⟨P.St.inv_mem hx.1, ng_img_inv hx.2⟩
  · rintro ⟨hS, hM⟩
    refine Subgroup.subset_closure ⟨hS, fun a b => ⟨?_, ?_⟩⟩
    · refine (ng_coef_of_M hX ?_).1 (ng_N_Xp P.A (mem_NSet_of_mem_N P.A hS.1) b) a
      rw [← hM]
      exact ⟨P.A.f b, Submodule.subset_span ⟨Sum.inl b, rfl⟩, rfl⟩
    · refine (ng_coef_of_M hX ?_).2 (ng_N_Xp P.B (mem_NSet_of_mem_N P.B hS.2) b) a
      rw [← hM]
      exact ⟨P.B.f b, Submodule.subset_span ⟨Sum.inr b, rfl⟩, rfl⟩
end Formalism.MainNotions.KappaEndpoints

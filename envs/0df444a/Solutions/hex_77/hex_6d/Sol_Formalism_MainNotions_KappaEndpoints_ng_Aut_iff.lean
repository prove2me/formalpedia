-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ng_Aut_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:16:08.589386+00:00
-- url     : https://prove2.me/submissions/741806cc-ad33-43dc-b6f6-eb3bd8269e81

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
import Theorems.hex_39.hex_e7.Thm_Formalism_MainNotions_KappaEndpoints_ng_MM_L
import Theorems.hex_a6.hex_98.Thm_Formalism_MainNotions_KappaEndpoints_ng_span_base
import Theorems.hex_20.hex_ca.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_mul
import Theorems.hex_d4.hex_97.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_one
import Theorems.hex_bc.hex_f3.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_inv
import Theorems.hex_44.hex_cb.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_mono
import Theorems.hex_9b.hex_27.Thm_Formalism_MainNotions_KappaEndpoints_ng_mem_Aut
import Theorems.hex_ee.hex_a7.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_of_M
import Theorems.hex_01.hex_57.Thm_Formalism_MainNotions_KappaEndpoints_ng_St_ME
import Theorems.hex_7a.hex_e1.Thm_Formalism_MainNotions_KappaEndpoints_ng_ME_le
import Theorems.hex_1a.hex_09.Thm_Formalism_MainNotions_BridgeLemma_gram_det_eq
import Theorems.hex_6f.hex_77.Thm_Formalism_MainNotions_BridgeLemma_isUnitO_mul
import Theorems.hex_b6.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_isUnitO_neg_one_pow
import Theorems.hex_34.hex_85.Thm_Formalism_MainNotions_BridgeLemma_sat_of_unit_gram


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
theorem _root_.solution (hP : P.PrimeTo) (hX : H.Xp P.A.f ⊓ H.Xp P.B.f = ⊥) {d : Datum P} {t : Term V M r}
    (ht : IsTermOver P d t) {s : V ≃ₗ[E] V} (hsS : s ∈ P.St) :
    s ∈ Aut t.abelian₂ ↔ img s (ngM (M := M) t.f t.f') = ngM (M := M) t.f t.f' := by
  rw [ng_mem_Aut]
  have hs := hP.1
  have hu : IsUnitO M (H.gram (Sum.elim t.f t.f')).det := by
    rw [← ng_MM_L hs t, ng_term_gram ht, gram_det_eq P hs]
    exact isUnitO_mul (isUnitO_neg_one_pow _) hP.2.1
  have hmem : ∀ j, Sum.elim t.f t.f' j ∈ t.abelian₂ := by rw [← ng_MM_L hs t]; exact ng_term_MM ht
  have hMle : ngM (M := M) t.f t.f' ≤ t.abelian₂ := by
    unfold ngM
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hmem j
  have half : ∀ s' : V ≃ₗ[E] V, s' ∈ P.St → img s' t.abelian₂ = t.abelian₂ → img s' (ngM (M := M) t.f t.f') ≤ ngM (M := M) t.f t.f' := by
    rintro s' hs' hΛ _ ⟨m, hm, rfl⟩
    show s' m ∈ ngM (M := M) t.f t.f'
    refine sat_of_unit_gram t.abelian₂ _ hmem (fun v hv j => ng_term_int ht hv (hmem j)) hu _ ?_ ?_
    · rw [← hΛ]; exact ⟨m, hMle hm, rfl⟩
    · exact ng_ME_le ht (ng_St_ME hs' (ng_span_base ht hm))
  constructor
  · intro hΛ
    refine le_antisymm (half s hsS hΛ) ?_
    have h2 := ng_img_mono s (half s⁻¹ (P.St.inv_mem hsS) (ng_img_inv hΛ))
    rwa [← ng_img_mul, mul_inv_cancel, ng_img_one] at h2
  · intro hM
    exact ng_img_of_M hP hX ht ht hsS hM
end Formalism.MainNotions.KappaEndpoints

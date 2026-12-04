-- Prove2me | solution 1 for GlobalTheory.Balanced.keeps_of_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:17:23.335638+00:00
-- url     : https://prove2.me/submissions/993a5915-fb77-4f2c-b4e4-b2bd4fee8c25

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemOfNonempty
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardQuotientKTorsionPairs
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvrStatement
import Definitions.hex_dc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculusStatement
import Definitions.hex_2a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismActionUniformizationDataStatement
import Definitions.hex_38.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointEndomorphismImageEqMovedGtPointStatement
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndomorphismTorusExtensionPeriodOfAdjointStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationAdjointEndomorphismsCommute
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_26.hex_5f.Thm_GlobalTheory_IntEnd_exists_nsmul_and_neg
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1e.hex_32.Thm_GlobalTheory_T_uniformisation_torsion_identification_with_pairing
import Theorems.hex_9f.hex_64.Thm_GlobalTheory_T_uniformizationEndomorphism_calculus
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_a4.hex_9d.Thm_GlobalTheory_TorusExt_qkAdd_qkAdd
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.Balanced
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable (hL : LL) {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} (hR : AdmBase R I) {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (hG : IsSemiAbelian G) {U : Unif I D A G}
include hL hR hG
namespace GlobalTheory.Balanced
theorem _root_.solution (E : EndU U.toUnifPre) (h : D.toPre.X →+ D.toPre.X) (m : ℕ) (E₁ : EndU U.toUnifPre)
    (h₁ : D.toPre.X →+ D.toPre.X) (eG : E₁.aG = E.aG * 𝟙 G ^ m) (eA : E₁.aA = E.aA * 𝟙 A.A ^ m)
    (eh : ∀ y, h₁ y = h y + m • y) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F]
    (H₁ : KeepsIota E₁ h₁ F) (H₂ : KeepsTors E₁ h₁ F) : KeepsIota E h F ∧ KeepsTors E h F := by
  have hB := D.tau_bimult
  obtain ⟨M, mG, -, -, -, mAct⟩ := (GlobalTheory.IntEnd.exists_nsmul_and_neg hL R I hR D A G hG U).1 m
  obtain ⟨-, -, hsum⟩ := (GlobalTheory.T.uniformizationEndomorphism_calculus hL R I hR D A G hG U F E M E₁).2.2.2.2.1 (by rw [eG, mG])
  have sum : ∀ g g' : GtPtF D.toPre F, E.Act g g' → E₁.Act g (g' + m • g) := fun g g' ha =>
    hsum g g' _ _ ha ((mAct F _ _).2 ((isNsmul_iff_eq _ _ _).2 rfl)) ((isAdd_iff_eq _ _ _).2 rfl)
  refine ⟨fun y g g' hy ha => ?_, fun k hk p p' x hy ha hx => ?_⟩
  · have := (isIota_iff_eq hB _ _).1 (H₁ y _ _ hy (sum g g' ha))
    rw [eh, map_add, map_nsmul, (isIota_iff_eq hB _ _).1 hy] at this
    exact (isIota_iff_eq hB _ _).2 (add_right_cancel this)
  · obtain ⟨f, hf, -, -, hadd, -⟩ := GlobalTheory.T.uniformisation_torsion_identification_with_pairing hL R I hR D A G hG U F k hk
    let q : ℕ → QkPt D.toPre F k := fun n => qkMk hB (n • p.y) (n • p.g) (by
      rw [smul_comm, qk_nsmul hB, map_nsmul])
    have hq : ∀ n, f (q n) = f p ^ n := fun n => by
      induction n with
      | zero =>
        have := hadd _ _ _ (qkAdd_qkAdd hB (q 0) (q 0))
        rw [show qkAdd hB (q 0) (q 0) = q 0 from qk_ext (add_nsmul p.y 0 0).symm (add_nsmul p.g 0 0).symm] at this
        exact (mul_eq_left.1 this.symm).trans (pow_zero _).symm
      | succ n ih =>
        have := hadd _ _ _ (qkAdd_qkAdd hB (q n) p)
        rw [show qkAdd hB (q n) p = q (n + 1) from qk_ext (succ_nsmul p.y n).symm (succ_nsmul p.g n).symm] at this
        rw [this, ih, pow_succ]
    have a := (hf _ _).1 (H₂ k hk p (qkAdd hB p' (q m)) x (by rw [eh, ← hy]; rfl) (sum _ _ ha) hx)
    have b : x ≫ (E.aA * 𝟙 A.A ^ m) = (x ≫ E.aA) * x ^ m :=
      (map_mul (preHom x) _ _).trans (congrArg _ ((map_pow (preHom x) _ _).trans
        (congrArg (· ^ m) (Category.comp_id x))))
    rw [hadd _ _ _ (qkAdd_qkAdd hB p' (q m)), hq, eA, b, ← (hf _ _).1 hx] at a
    exact (hf _ _).2 (mul_right_cancel a)
end GlobalTheory.Balanced

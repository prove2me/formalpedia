-- Prove2me | solution 1 for GlobalTheory.UU.Transl.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:48.587925+00:00
-- url     : https://prove2.me/submissions/505b366f-b149-44b4-b3f2-9da2ec8b55e3

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenOfIso
import Definitions.hex_9d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLevelPoint
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfWeightSum
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FourierJacobiExpansionOverFieldInjective
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansions
import Theorems.hex_29.hex_88.Thm_GlobalTheory_UU_Transl_base_pow
import Theorems.hex_79.hex_ed.Thm_GlobalTheory_UU_Transl_exists_frameRel
import Theorems.hex_3a.hex_46.Thm_GlobalTheory_UU_Transl_pow_eq_one_of_samePt
import Theorems.hex_c7.hex_e5.Thm_GlobalTheory_UU_Transl_theta_ratio
import Theorems.hex_df.hex_0f.Thm_GlobalTheory_UU_Transl_exists_expF_sum
import Theorems.hex_78.hex_a7.Thm_GlobalTheory_UU_Transl_sval_act
import Theorems.hex_c4.hex_e2.Thm_GlobalTheory_UU_Transl_exists_line
import Theorems.hex_34.hex_28.Thm_GlobalTheory_UU_Transl_phiRaw_of
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_1a.hex_48.Thm_GlobalTheory_UU_ExpLin_expF_linear
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_UU_PullSec_existsUnique_pullB
import Theorems.hex_bb.hex_8b.Thm_GlobalTheory_UU_PullSec_existsUnique_pullG
import Theorems.hex_55.hex_1b.Thm_GlobalTheory_UU_PullSec_sec_eq
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_93.hex_65.Thm_GlobalTheory_UU_Transl_exists_thetaGen
import Theorems.hex_21.hex_86.Thm_GlobalTheory_UU_Transl_exists_translFam
import Theorems.hex_02.hex_6c.Thm_GlobalTheory_UU_Transl_exists_translSec
import Theorems.hex_14.hex_e9.Thm_GlobalTheory_UU_Transl_expT_transl
import Theorems.hex_c9.hex_92.Thm_GlobalTheory_expT_eq_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Transl
namespace GlobalTheory.UU.Transl
theorem _root_.solution : Laws → Laws2 → (AllPre fun {V} _ _ _ {D} {A} {G} _ _ U => ∀ (W : Type) [CommRing W] [IsLocalRing W] [Algebra V W], FinExt V W → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (φ : TF (R := V) F ⟶ TA V W) (N : ℕ), 1 ≤ N → ∀ (x : TA V W ⟶ G) (g' : GtPt D (TA V W)) (g : GtPtF D F) (xA : TFK (R := V) F ⟶ A.A), x ^ N = 1 → U.Red x g' → GtPt.IsPullF F φ.left g' g → U.SamePt xA (φ ≫ x) → U.Acts F N 0 g xA) := by
  intro hL hL2 V _ _ _ hV D A G _ _ U W _ _ _ hW F _ _ φ N hN x g' g xA hx hr hp hA
  have := hW.2.2.2.2
  have hG := hL.globalFns
  have hb : g'.b ^ N = 1 := base_pow (φ := algebraMap V W) hr hx
  obtain ⟨f₀, w, hf₀, hw, hfr⟩ := exists_frameRel (φ := algebraMap V W) hr N
  obtain ⟨v, hv, vv⟩ := exists_thetaGen U.P.c x hx f₀ hf₀
  refine ⟨pow_eq_one_of_samePt hA (by rw [← MonObj.comp_pow, hx, MonObj.comp_one]), fun θ hθ => ?_⟩
  subst hθ
  obtain ⟨c₀, hc⟩ := theta_ratio hG θ hA v hv
  obtain ⟨w', hw', vw⟩ := exists_line (b' := g.b) (Over.OverMorphism.ext hp.1) w hw c₀
  refine ⟨w', hw', fun t t' s s' ⟨n, c, σ, f, h₁, h₂, h₃⟩ hE' hact => ?_⟩
  choose σ' hσ using fun i => exists_translSec U.P.L.isLB x v hv (σ i)
  choose f' hf' using fun i α => exists_translFam g' hb w hw α (f i α)
  have hT : ∀ i, U.ExpT (TA V W) N (σ' i) (f' i) := fun i =>
    expT_transl hG hr hx hfr (fun T' τ y z J hJ => by rw [hσ i T' τ y z J hJ, vv T' τ y z J hJ]) (hf' i) (h₁ i)
  choose u hu using fun i => (PullSec.existsUnique_pullG U F φ N (σ' i)).exists
  choose r hr' using fun i => (PullSec.existsUnique_pullB D F φ N (f' i)).exists
  have hF : ∀ i, U.ExpF F N (u i) (r i) := fun i => by
    obtain ⟨f'', e, H⟩ := ExpExt.main hL hL2 V hV D A G U W hW N hN (σ' i)
    obtain rfl := (GlobalTheory.expT_eq_iff V hV D A G U W hW N _ _ _ _ (hT i) e).1 rfl
    exact H F φ _ _ (hu i) (hr' i)
  obtain ⟨t₀, s₀, e, vt, vs⟩ := exists_expF_sum (ExpLin.expF_linear V hV D A G U F N) n
    (fun i => (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom c₀.val * c i) u r hF
  obtain rfl : t' = t₀ := PullSec.sec_eq fun j => sec_ext_val A.isLB (fun z J hJ =>
    (sval_act θ hA hc hact h₂ hσ hu z J hJ).trans (vt z J hJ).symm) j
  obtain rfl := (ExpFUniq.main V hV D A G U F N _ _ _ _ hE' e).1 rfl
  exact phiRaw_of hG hp hb hw' vw h₃ hf' hr' vs
end GlobalTheory.UU.Transl

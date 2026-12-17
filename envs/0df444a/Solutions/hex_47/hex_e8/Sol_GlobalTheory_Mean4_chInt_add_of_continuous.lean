-- Prove2me | solution 1 for GlobalTheory.Mean4.chInt_add_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:41:08.770554+00:00
-- url     : https://prove2.me/submissions/b75a07df-40c1-4ae0-95d4-5edf35425e99

import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_ed.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntAddFunctions
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CxPts_compactSpace
import Theorems.hex_a9.hex_a0.Thm_GlobalTheory_IsArithVar_compactSpace
import Theorems.hex_8b.hex_bb.Thm_GlobalTheory_IsArithVar_finite_emb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_Points_PtsOver_compactSpace
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Published_ArCalc_arExists
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_9e.hex_6e.Thm_GlobalTheory_Published_ArMix_fnB
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_31.hex_2f.Thm_GlobalTheory_Weight_chernInt_add
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_73.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_integrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4
open MeasureTheory
namespace GlobalTheory.Mean4
theorem _root_.solution : GlobalTheory.Published.ArCalc → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D → ∀ (ι : Type) [Fintype ι] (L : ι → HermLB p) (n : ι → ℤ) (f g : ∀ σ : k →+* ℂ, CxPts p σ → ℝ), (∀ σ, Continuous (f σ)) → (∀ σ, Continuous (g σ)) → chInt (ArInt.comb L n) D (fun σ y => f σ y + g σ y) = chInt (ArInt.comb L n) D f + chInt (ArInt.comb L n) D g := by
  intro H k _ X _ p D hX ι _ L n f g hf hg
  have hu : ∀ (σ : k →+* ℂ) (y : CxPts p σ), CxPts.CInfAt (fun _ : CxPts p σ => (1 : ℝ)) y :=
    fun σ y => CxPts.cInfAt_const 1 y
  have hc : ∀ σ σ' : k →+* ℂ, (Weight.ofFun (fun _ : CxPts p σ => (1 : ℝ))).IsConj
      (Weight.ofFun (fun _ : CxPts p σ' => (1 : ℝ))) := fun _ _ _ _ _ _ _ => rfl
  obtain ⟨Φ, hΦ⟩ := ((H.arExists k X p D hX).2 (Option ι)
    (fun o : Option ι => o.elim (ArInt.fnB (fun σ (_ : CxPts p σ) => (1 : ℝ)) hu hc) L)).1
  have h1 := (H.arMix.fnB H.arExists hX hΦ n).1
  have hfin : ∀ σ (ε : ℤˣ), IsFiniteMeasure (((ArInt.comb L n).φ σ).chernPart D ε) := by
    intro σ ε
    have h1' : Integrable (fun _ : CxPts p σ => (1 : ℝ)) (((ArInt.comb L n).φ σ).chernPart D ε) := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact integrableOn_univ.1 (h1 σ).1
      · exact integrableOn_univ.1 (h1 σ).2
    exact (integrable_const_iff.1 h1').resolve_left one_ne_zero
  have hint : ∀ σ (u : CxPts p σ → ℝ), Continuous u → ((ArInt.comb L n).φ σ).ChernIntegrableOn D Set.univ u := by
    intro σ u hu'
    haveI := hX.compactSpace σ
    have hi : ∀ ε : ℤˣ, IntegrableOn u Set.univ (((ArInt.comb L n).φ σ).chernPart D ε) := fun ε => by
      haveI := hfin σ ε
      exact integrableOn_univ.2
        ((BoundedContinuousFunction.mkOfCompact ⟨u, hu'⟩).integrable (((ArInt.comb L n).φ σ).chernPart D ε))
    exact ⟨hi 1, hi (-1)⟩
  have hfs : Finite (k →+* ℂ) := hX.finite_emb
  unfold chInt
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun σ => Weight.chernInt_add (hint σ _ (hf σ)) (hint σ _ (hg σ))
end GlobalTheory.Mean4

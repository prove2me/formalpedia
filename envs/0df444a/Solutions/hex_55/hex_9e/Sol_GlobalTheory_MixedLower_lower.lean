-- Prove2me | solution 1 for GlobalTheory.MixedLower.lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T14:24:47.109493+00:00
-- url     : https://prove2.me/submissions/f84d00ac-a11a-48d5-bc02-03fb26b8170f

import Mathlib
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMem
import Definitions.hex_84.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorAmpleCriterionStatement
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorPolarizationPosStatement
import Definitions.hex_1a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLineBundleTrivialStatement
import Definitions.hex_0d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationAmple
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_8a.hex_87.Thm_GlobalTheory_T_blowup_divisor_ample_criterion
import Theorems.hex_ee.hex_f1.Thm_GlobalTheory_T_blowup_divisor_line_bundle_trivial
import Theorems.hex_85.hex_c1.Thm_GlobalTheory_T_blowup_divisor_polarization_pos
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.MixedLower
namespace GlobalTheory.MixedLower
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (Y : Model Xo c (RingHom.id c.F)) (BY : EffCartierData Y.X) (π : Z.X ⟶ X.X) (e : gen Y ≅ gen Z) (J : X.X.IdealSheafData) (EX : EffCartierData Z.X) (n d d' k g : ℕ) (φs : InvFun ℤ) (𝒩 : Finset ℕ) (φ : InvFun (𝓞 E)) (DX : EffCartierData X.X), Module.finrank ℚ E * min D.p D.q ≤ g → IsPolFan id g φs → Refines H (min D.p D.q) φs 𝒩 φ → HasCones (ConeZ E φs) X → X.N4 → IsPol (comb d (resInt _ φs) 0 φ) k X DX → 0 < d' → IsPhiDiv (comb 0 φ d' φ) Y BY → IsBlowOf X Z Y BY π e J EX n → ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ¬ (∀ p : ℕ, p.Prime → IsUnit (p : W)) → ∀ ϖ : W, Irreducible ϖ → ∀ (χ : Sp W ⟶ Z.X) (t : SAB H (Sp W)) (_ : SABMap t Z.t χ) (P : PELUnif (maximalIdeal W) t), Set.range (jK W ≫ χ) ⊆ Set.range Z.j → ∀ be ∈ levelForms H 1 P.D.toPre.X, IsMonomial P.D.toPre ![ϖ] ![be] → ∃ m : ℕ, (m : ℝ) = (comb 0 φ (n * d') φ).evalZ be ∧ Ideal.span {ϖ ^ m} ≤ idlAlong J (χ ≫ π) := by
  intro E _ _ _ H D l Xo c X Z Y BY π e J EX n d d' k g φs 𝒩 φ DX h1 h2 h3 h4 h5 h6 h7 h8 h9 W _ _ _ hW hp ϖ hϖ χ t ht P hχ be hbe hmon
  obtain ⟨m, hm⟩ := GlobalTheory.T.blowup_divisor_ample_criterion E H D l Xo c X Z Y BY π e J EX n d d' k g φs 𝒩 φ DX h1 h2 h3 h4 h5 h6 h7 h8 h9 W hW hp ϖ hϖ χ t
    ht P hχ be hbe hmon
  exact ⟨m, hm, GlobalTheory.T.blowup_divisor_line_bundle_trivial E H D l Xo c X Z Y BY π e J EX n d d' k g φs 𝒩 φ DX h1 h2 h3 h4 h5 h6 h7 h8 h9
    (GlobalTheory.T.blowup_divisor_polarization_pos E H D l Xo c X Z Y BY π e J EX n d d' k g φs 𝒩 φ DX h1 h2 h3 h4 h5 h6 h7 h8 h9) W hW hp ϖ hϖ χ t ht P hχ be
    hbe hmon m hm⟩
end GlobalTheory.MixedLower

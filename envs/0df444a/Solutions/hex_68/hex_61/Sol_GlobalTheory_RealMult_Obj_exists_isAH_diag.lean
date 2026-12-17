-- Prove2me | solution 1 for GlobalTheory.RealMult.Obj.exists_isAH_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:51:46.409522+00:00
-- url     : https://prove2.me/submissions/107ec643-2d63-43e4-b2f3-fb045e7fb567

import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_69.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianThetaFactorStatement
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFactorOfHermitianStatement
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUniformization
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_T_appell_humbert_factor_of_hermitian
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_exists_hermitian_theta_factor
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.Obj
namespace GlobalTheory.RealMult.Obj
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (X : Obj F 𝔠 (Sp ℂ)) (c : 𝔠.elt),
    IsTotPos (c : F) → ∀ u : HolUnif X.A (X.diag c) (Module.finrank ℚ F),
    ∃ (u' : HolUnif X.A (X.diag c) (Module.finrank ℚ F)) (Hm : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ)
      (χ : u'.Λ → ℂ), u'.ex = u.ex ∧ u'.IsAH Hm χ := by
  intro F _ _ _ 𝔠 X c hc u
  obtain ⟨u', Hm, χ, hex, hH, hχ, hfr⟩ := GlobalTheory.T.exists_hermitian_theta_factor X.A X.ab (X.diag c) (pull_isLB (X.isLB c) _) _ u
  exact ⟨u', Hm, χ, hex, hH,
    GlobalTheory.T.appell_humbert_factor_of_hermitian X.A X.ab (X.diag c) (pull_isLB (X.isLB c) _) (X.pos c hc) _ u' Hm χ hH hχ hfr, hχ, hfr⟩
end GlobalTheory.RealMult.Obj

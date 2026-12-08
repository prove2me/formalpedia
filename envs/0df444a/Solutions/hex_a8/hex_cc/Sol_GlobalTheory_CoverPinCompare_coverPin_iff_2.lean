-- Prove2me | solution 2 for GlobalTheory.CoverPinCompare.coverPin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:22:52.228636+00:00
-- url     : https://prove2.me/submissions/fae4d5f8-9180-4c31-a4e0-88b194e2ce71

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_ff.hex_88.Thm_GlobalTheory_CoverPinCompare_isXiDet_ne_zero
import Theorems.hex_cb.hex_24.Thm_GlobalTheory_CoverPinCompare_dvd_of_level
import Theorems.hex_f0.hex_9c.Thm_GlobalTheory_CoverPinCompare_half_sup
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_CoverPinCompare_isCover_iff
import Theorems.hex_c9.hex_bc.Thm_GlobalTheory_CoverPinCompare_isNab_iff_exists
import Theorems.hex_70.hex_81.Thm_GlobalTheory_ClsVal_Cmp_coe_incl
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_44.hex_df.Thm_GlobalTheory_ClsVal_Cmp_isCover_iff
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_ClsVal_Cmp_overBase_of_ne
import Theorems.hex_46.hex_cc.Thm_P2M_GlobalTheory_ClsVal_Cmp_spMap_comp__43316dde567d
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
variable [StarRing (𝓞 E)]
namespace GlobalTheory.CoverPinCompare
theorem _root_.solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (hr : 1 ≤ Dw.p + Dw.q) (d : DeltaDat Xo c n) (σ : c.F →+* ℂ)
    {Q : Finset (Ideal (𝓞 E))} {xi : Ideal (𝓞 E) →*₀ c.F} (hxi : IsTwist H Q xi) (I : Ideal (𝓞 E)) :
    (Nat.Coprime (primeUnder Q) l.M ∧ IsPinnedCover₂ d σ Q xi I) ↔
      (d.IsLev ∧ d.l₂.A = l.A ∧ OverBase d ∧ ∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) ∧
        d.pd = primeUnder Q ∧ d.I = I ∧ XiValues d σ (modulus H Q) xi ∧ d.φδ = fun _ => 1 := by
  rw [IsPinnedCover₂, isCover_iff hr, ← isNab_iff_exists hs]
  constructor
  · rintro ⟨h0, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10, h11⟩
    exact ⟨⟨⟨dvd_of_level h3 h4 h5, h3, h1 ▸ h0, h4, half_sup h4, h7, h8, h10.1,
      fun k _ _ _ y => isXiDet_ne_zero hxi h10 k y⟩, h5, h6, h9⟩, h1, h2, h10.2, h11⟩
  · rintro ⟨⟨⟨-, h3, h0, h4, -, h7, h8, h10, -⟩, h5, h6, h9⟩, h1, h2, h12, h11⟩
    exact ⟨h1 ▸ h0, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, ⟨h10, h12⟩, h11⟩
end GlobalTheory.CoverPinCompare

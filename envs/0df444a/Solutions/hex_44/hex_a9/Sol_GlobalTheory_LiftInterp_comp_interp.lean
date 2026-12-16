-- Prove2me | solution 1 for GlobalTheory.LiftInterp.comp_interp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:38.711962+00:00
-- url     : https://prove2.me/submissions/06ed8923-374a-494a-aef6-926727013c07

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUpperLevelSubgroupComponentStatement
import Definitions.hex_77.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelIsUnitaryStabiliserBothLatticesStatement
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallySplitPrimeUpperLevelUnipotentStatement
import Definitions.hex_57.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelTrivialDefiniteNoContractionStatement
import Definitions.hex_2f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetPowerSectionNeZeroDefiniteStatement
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallNoContractionUnitaryUpperLevelStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitInterpolationDetWeightFreeBallIndefiniteStatement
import Definitions.hex_3e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormNonzeroAtOneLift
import Theorems.hex_37.hex_23.Thm_GlobalTheory_LiftInterp_bchar_ne_zero
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_MajInv_lact_mem_dom
import Theorems.hex_c8.hex_0c.Thm_GlobalTheory_T_exists_detPowerSection_ne_zero_definite
import Theorems.hex_8d.hex_4d.Thm_GlobalTheory_T_freeBall_noContraction_unitaryUpperLevel
import Theorems.hex_39.hex_f6.Thm_GlobalTheory_T_orbitInterpolation_detWeight_freeBall_indefinite
import Theorems.hex_c6.hex_6c.Thm_GlobalTheory_T_upperLevel_trivial_definite_noContraction
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_05.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_bchar_ne_zero
import Theorems.hex_51.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_rmul
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_e2.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_orth_mem_dom
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.LiftInterp
namespace GlobalTheory.LiftInterp
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : DataX E r)
    (hχ : ∀ la, ∀ γ ∈ X.Γ, X.χ la γ = 1) (G : Subgroup (GL (Fin r) E)) (g : ℕ)
    (hg : GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsTotallySplitPrime E g) (hgr : 3 * r < g) (hΓG : X.Γ ≤ G)
    (hL' : ∀ γ ∈ G, IsUStab X.Gm X.L' γ) (hΛ : ∀ γ ∈ G, IsUStab X.Gm X.Λ γ)
    (hU : ∀ γ ∈ G, GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.IsUnipotentModOver X.L' g γ) (s : ℕ) (hs : Even s)
    (hsb : 2 * r + 50 * r ^ 2 * (X.Ψ.card * (X.p0 * (r - X.p0))) + 1 ≤ s)
    (x : Frame X.Ψ r) (hx : x ∈ X.dom) (hNC : GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.NoContraction X x) :
    ∃ P ∈ X.SS (deMul X.Ψ r X.p0 s), P x ≠ 0 ∧ ∀ γ ∈ G, γ ∉ X.Γ → P (lact γ x) = 0 := by
  by_cases hdef : X.p0 = 0 ∨ X.p0 = r
  · have h1 := GlobalTheory.T.upperLevel_trivial_definite_noContraction E r X G g hg hgr hL' hU hdef x hx hNC
    obtain ⟨P, hP, hP0⟩ := GlobalTheory.T.exists_detPowerSection_ne_zero_definite E r X.toData (fun γ hγ => h1 γ (hΓG hγ)) hdef s x hx
    refine ⟨P, hP, hP0, fun γ hγ hγ' => absurd ?_ hγ'⟩
    rw [h1 γ hγ]
    exact X.Γ.one_mem
  · push_neg at hdef
    have hp0 : 0 < X.p0 := Nat.pos_of_ne_zero hdef.1
    have hp1 : X.p0 < r := lt_of_le_of_ne X.p0_le hdef.2
    obtain ⟨x0, h0, ⟨b, hb, rfl⟩, hFB⟩ := GlobalTheory.T.freeBall_noContraction_unitaryUpperLevel E r X G g hg hgr hΓG hL' hΛ hU x hx hNC
    obtain ⟨P, hP, hP0, hPγ⟩ := GlobalTheory.T.orbitInterpolation_detWeight_freeBall_indefinite E r X.toData hχ G x0 h0 hFB hp0 hp1 s hs hsb
    have hx0 : x0 ∈ X.dom := IW.orth_mem_dom X.toData x0 h0
    refine ⟨P, hP, ?_, fun γ hγ hγ' => ?_⟩
    · rw [hP.1.1.2.1 x0 hx0 b hb]
      exact mul_ne_zero (bchar_ne_zero _ hb) hP0
    · have hy : lact γ x0 ∈ X.dom := GlobalTheory.MajInv.lact_mem_dom X.toData (hΛ γ hγ) hx0
      rw [FundSetPf.lact_rmul, hP.1.1.2.1 _ hy b hb, hPγ γ hγ hγ', mul_zero]
end GlobalTheory.LiftInterp

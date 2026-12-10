-- Prove2me | solution 1 for GlobalTheory.HSApp.GapArith.gaps_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T12:49:30.70357+00:00
-- url     : https://prove2.me/submissions/965b9496-a8ee-4eff-a52a-a68020d016ab

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_ce.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTwoLeGapKap
import Theorems.hex_4a.hex_53.Thm_GlobalTheory_HSApp_GapArith_gap_add
import Theorems.hex_bc.hex_c7.Thm_GlobalTheory_HSApp_GapArith_gap_nsmul
import Theorems.hex_57.hex_a0.Thm_GlobalTheory_HSApp_GapArith_neg_two_le_gap_kap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_38.Thm_GlobalTheory_CompHS_WtPar_gap_rem
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_01.hex_a9.Thm_GlobalTheory_ZJ_GenericWt_one_le
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSApp GlobalTheory.HSApp.GapArith
namespace GlobalTheory.HSApp.GapArith
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (P : WtPar Dw) : WtBig P → GapGe 1 P.u₁ ∧ GapGe 1 P.u₂ ∧ ∀ i : ℕ, GapGe 1 (P.wt i) := by
  intro hB
  have hD : 1 ≤ dimFlag Dw := hB.one_le
  have h4 : ∀ (τ : Psi H) (k : ℕ), k + 1 < Dw.p + Dw.q → 4 ≤ gap (P.u₁ τ) k := by
    intro τ k hk
    have h := hB.gaps τ k hk
    have hb : 4 ≤ (dimFlag Dw + 3) * ((dimFlag Dw + 1).choose 2 + 4 * (Dw.p + Dw.q) + dimFlag Dw + 3) :=
      Nat.le_trans (by omega : 4 ≤ (dimFlag Dw + 3) * 1)
        (Nat.mul_le_mul_left _ (by omega))
    have hb' : (4 : ℤ) ≤ (((dimFlag Dw + 3) * ((dimFlag Dw + 1).choose 2 + 4 * (Dw.p + Dw.q) + dimFlag Dw + 3) : ℕ) : ℤ) := by
      exact_mod_cast hb
    exact hb'.trans h
  have hu₂ : ∀ (τ : Psi H) (k : ℕ), gap (P.u₂ τ) k = gap (P.u₁ τ) k + gap (P.rem τ) k := by
    intro τ k
    exact gap_add _ _ _
  have hwt : ∀ (i : ℕ) (τ : Psi H) (k : ℕ), gap (P.wt i τ) k =
      gap (FlagTan.kap Dw τ) k + gap (P.u₂ τ) k + (dimFlag Dw : ℤ) * gap (P.u₁ τ) k + (i : ℤ) * gap (P.u₁ τ) k := by
    intro i τ k
    have e : P.wt i τ = FlagTan.kap Dw τ + P.u₂ τ + dimFlag Dw • P.u₁ τ + i • P.u₁ τ := rfl
    rw [e, gap_add, gap_add, gap_add, gap_nsmul, gap_nsmul]
  refine ⟨fun τ k hk => by have := h4 τ k hk; omega, fun τ k hk => ?_, fun i τ k hk => ?_⟩
  · have := h4 τ k hk
    have := (P.gap_rem τ k).1
    rw [hu₂]; omega
  · have a := h4 τ k hk
    have b := (P.gap_rem τ k).1
    have c := neg_two_le_gap_kap Dw τ hk
    rw [hwt, hu₂]
    have d : (4 : ℤ) ≤ (dimFlag Dw : ℤ) * gap (P.u₁ τ) k := by
      have : (1 : ℤ) ≤ dimFlag Dw := by exact_mod_cast hD
      nlinarith
    have e : (0 : ℤ) ≤ (i : ℤ) * gap (P.u₁ τ) k := by positivity
    omega
end GlobalTheory.HSApp.GapArith

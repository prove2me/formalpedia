-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrRef.has_ref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:51:27.692677+00:00
-- url     : https://prove2.me/submissions/2229e815-6d82-478a-be1e-4de48add589f

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapCompStatement
import Definitions.hex_42.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootTowerUniformHeightBoundStatement
import Definitions.hex_57.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareThirdStatement
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_fa.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimes
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_vertBound_mono
import Theorems.hex_65.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_archBetween_mono
import Theorems.hex_ed.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_vertBound_none
import Theorems.hex_bc.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_exists_comparison
import Theorems.hex_4c.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_genUnit_some
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_sum_bound
import Theorems.hex_6f.hex_4e.Thm_CoverDenseAlt_mul_left
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8a.hex_6f.Thm_GlobalTheory_LevelComparison_exists_comparison
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_T_exists_uniform_height_constant_alt
import Theorems.hex_84.hex_ec.Thm_GlobalTheory_T_root_origin_compare_third
import Theorems.hex_3c.hex_8c.Thm_GlobalTheory_T_root_tower_uniform_height_bound
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_e6.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ClearsDen_mul_left_c2d720598446
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_87.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_sum_bound
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
  {S S₀ : Finset ℕ} {M R : Top.RootModel (CMType H) (D.p + D.q)}
namespace GlobalTheory.CompanionTheory.Ar.OrRef
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : Top.RootTower (CMType H) (D.p + D.q)) (g : Top.GoodOrigin Y T), (∀ B a, ∀ p ∈ g.S B, ∃ κ, HT.IsCp p κ ∧ HT.Sandwich (g.Or B a).𝔐 p κ) → Ht.HasRef T g.R := by
  intro E _ _ _ H D l Xo c Y _ T g hS
  have hC₀ := fun a => GlobalTheory.T.exists_uniform_height_constant_alt E H D l Xo c Y (g.Sys a) (g.Fx a) (g.R a) (g.refOr a)
  choose C₀ hC₀ using hC₀
  obtain ⟨C₂, s₀, hs₀, hA⟩ := GlobalTheory.T.root_tower_uniform_height_bound E H D l Xo c Y T g
  obtain ⟨C₃, hC₃⟩ := sum_bound g.toTowerOrigin
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₁ : ℝ := ∑ a, |C₀ a| with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC₁a : ∀ a, C₀ a ≤ C₁ := fun a => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |C₀ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  set C : ℝ := C₁ / Real.log 2 + |C₃| + |C₂| + 1 with hC
  have hCC₂ : C₂ ≤ C := by
    have := le_abs_self C₂
    have : 0 ≤ C₁ / Real.log 2 := div_nonneg hC₁0 hl2.le
    have := abs_nonneg C₃
    linarith
  have hC0 : 0 ≤ C := by
    have : 0 ≤ C₁ / Real.log 2 := div_nonneg hC₁0 hl2.le
    have := abs_nonneg C₃
    have := abs_nonneg C₂
    linarith
  refine ⟨C, min s₀ 1, lt_min hs₀ one_pos, fun B hB a => ?_⟩
  have hlB : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hlB0 : 0 < Real.log B := hl2.trans_le hlB
  obtain ⟨i, hi⟩ := exists_comparison (g.refOr a) (g.ref_deg a) (g.Or B a)
  refine ⟨i, fun j => j.elim 1 fun r => i ((g.refOr a).e r) / (g.Or B a).e r, ?_, ?_⟩
  · refine ⟨by rw [(g.Or B a).kA_eq, (g.refOr a).kA_eq], ?_, ?_⟩
    · rintro (_ | r)
      · exact (GlobalTheory.T.root_origin_compare_third E H D l Xo c Y (g.S B) ∅ (T.M B a) (g.R a) (g.Sys a) (g.Fx a) (g.Or B a)
          (g.refOr a) i hi).1
      · exact genUnit_some (g.Or B a) (g.refOr a) i hi r
    · rintro (_ | r)
      · exact vertBound_none (g.Or B a) (g.refOr a) i hi (mul_nonneg hC0 hlB0.le)
      · have hdisc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ g.S B := by
          intro p hp hd
          refine (g.S_iff B p).mpr ⟨hp, Or.inr ((g.bad_iff p).mpr ⟨hp, ?_⟩)⟩
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd 2) _
        refine vertBound_mono (hC₀ a (g.S B) (T.M B a) (g.Or B a) i hi hdisc (hS B a) r) ?_
        have h₃ := hC₃ B hB
        have h₄ : C₁ ≤ C₁ / Real.log 2 * Real.log B := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
          exact mul_le_mul_of_nonneg_left hlB hC₁0
        have h₅ : C₃ * Real.log B ≤ |C₃| * Real.log B :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hlB0.le
        have h₆ : 0 ≤ (|C₂| + 1) * Real.log B := mul_nonneg (by positivity) hlB0.le
        have h₇ := hC₁a a
        rw [hC]
        nlinarith
  · intro mu s hmu hn hs hs'
    have hs₁ : s ≤ s₀ := hs'.trans (min_le_left _ _)
    have hs₂ : s ≤ 1 := hs'.trans (min_le_right _ _)
    have hlog : 0 ≤ Real.log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith)
    refine archBetween_mono (hA B a i hi mu s hmu hn hs hs₁) ?_ hCC₂
    have := mul_le_mul_of_nonneg_right hCC₂ hlog
    linarith
end GlobalTheory.CompanionTheory.Ar.OrRef

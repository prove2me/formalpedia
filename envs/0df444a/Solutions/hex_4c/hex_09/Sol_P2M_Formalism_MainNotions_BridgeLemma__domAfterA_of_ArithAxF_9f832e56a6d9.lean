-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__domAfterA_of_ArithAxF_9f832e56a6d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:53.249117+00:00
-- url     : https://prove2.me/submissions/6c672fb9-1bbe-4e5e-80b0-77557b98521f

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_49.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormBallVolumes
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarScaling
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e7.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaBOfComponents
import Definitions.hex_61.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChangeOfVariablesXy
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_cd.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RecursionWithDensities
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_e6.hex_4f.Thm_P2M_Formalism_MainNotions_BridgeLemma__ta_pull_e3e9b3790337
import Theorems.hex_f4.hex_fa.Thm_P2M_Formalism_MainNotions_BridgeLemma__ta_heads_63190c7ff7d5
import Theorems.hex_bb.hex_39.Thm_Formalism_FourierDecayAlt_P_BudgetLiftBounds_isPt_PT
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_7e.hex_8c.Thm_Formalism_FourierDecayAlt_P_GramConjugationNorm_isPt_PT
import Theorems.hex_9c.hex_b4.Thm_Formalism_FourierDecayAlt_P_PointSetConstantMembership_isPt_PT
import Theorems.hex_7c.hex_31.Thm_Formalism_FourierDecayAlt_P_TA1_isPt_PT
import Theorems.hex_00.hex_20.Thm_Formalism_FourierDecayAlt_P_TA2_isPt_PT
import Theorems.hex_57.hex_e4.Thm_Formalism_MainNotions_InterlacingSignCuts_ph_ext
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.FourierDecayAlt.TA Formalism.MainNotions.InterlacingSignCuts
attribute [local instance] Classical.propDecidable
variable {D : D7} {L : LatticeDataWithDual D} {Kd : KernelData D} (Lv : ℕ → AddSubgroup D.host.E)
namespace Formalism.MainNotions.BridgeLemma₅
theorem _root_.solution (h : ArithAxF D L Kd) : Formalism.FourierDecayAlt.TC.DomAfterA (taData D L Kd Lv) := by
  intro Sg' hNZ
  obtain ⟨Th, hTh⟩ := h.2.2.2.2 (taSg D Sg')
  refine ⟨fun i s t p p' => Th (i - s) s t (ph (i - s) p') (ph (i - s) p), ?_⟩
  intro i s hs hsi hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + s := ⟨i - s, by omega⟩
  obtain ⟨hdom, hper, _, hsum⟩ := hTh j s hs hi
  have e : j + s - s = j := by omega
  have hPt : ∀ x ∈ PT Sg' j, IsPt j x := fun x hx => Formalism.FourierDecayAlt.P.TA1.isPt_PT Sg' hNZ j x hx
  have hHd : ∀ x ∈ PT Sg' j, ph j x ∈ headsOf D (taSg D Sg') j := fun x hx => ta_heads D Sg' hNZ j x hx
  have hSg : ∀ t, t ∈ Sg' (j + s) s → t ∈ taSg D Sg' (j + 1) s := by
    intro t ht
    show t ∈ Sg' (j + 1 + s - 1) s
    have e2 : j + 1 + s - 1 = j + s := by omega
    rw [e2]; exact ht
  refine ⟨fun t ht => ?_, fun t ht t' ht' hl p hp p' hp' => ?_, fun R hRS hR => ?_⟩
  · have ht0 : t ≠ 0 := hNZ _ _ t ht
    show PSDOn (PT Sg' (j + s - s)) (fun p p' => Th (j + s - s) s t (ph (j + s - s) p') (ph (j + s - s) p) -
      Kd.K (j + s) (ph (j + s) (ext p' s t)) (ph (j + s) (ext p s t)))
    rw [e]
    have h1 := ta_pull (hdom t ht0 (hSg t ht)) (PT Sg' j) (ph j) unsw (fun x hx => unsw_ph (hPt x hx)) hHd
    refine ⟨fun x hx y hy => ?_, fun a => ?_⟩
    · have := h1.1 x hx y hy
      beta_reduce at this ⊢
      rw [ph_ext D (hPt x hx) hs ht0, ph_ext D (hPt y hy) hs ht0]
      exact this
    · have := h1.2 a
      refine le_of_le_of_eq this ?_
      congr 1
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      beta_reduce
      rw [ph_ext D (hPt x hx) hs ht0, ph_ext D (hPt y hy) hs ht0]
  · show Th (j + s - s) s t (ph (j + s - s) p') (ph (j + s - s) p) = Th (j + s - s) s t' (ph (j + s - s) p') (ph (j + s - s) p)
    have hl' : t - t' ∈ L.La (j + 1) s := by
      have : t - t' ∈ (L.La (j + s - s + 1) s).toAddSubgroup := hl
      rwa [e, Submodule.mem_toAddSubgroup] at this
    rw [e] at hp hp' ⊢
    have := hper t' (t - t') hl' (ph j p') (hHd p' hp') (ph j p) (hHd p hp)
    rwa [add_sub_cancel] at this
  · show PSDOn (PT Sg' (j + s - s)) (fun p p' => ((1 + Kd.e (j + s) : ℝ) : ℂ) * Kd.K (j + s - s) (ph (j + s - s) p') (ph (j + s - s) p) -
      ∑ t ∈ R, Th (j + s - s) s t (ph (j + s - s) p') (ph (j + s - s) p))
    have hR' : ∀ t ∈ R, ∀ t' ∈ R, t - t' ∈ L.La (j + 1) s → t = t' := fun t ht t' ht' hm => by
      refine hR t ht t' ht' ?_
      show t - t' ∈ (L.La (j + s - s + 1) s).toAddSubgroup
      rw [e, Submodule.mem_toAddSubgroup]; exact hm
    rw [e]
    have h1 := ta_pull (hsum R hR') (PT Sg' j) (ph j) unsw (fun x hx => unsw_ph (hPt x hx)) hHd
    have e2 : ((1 + Kd.e (j + s) : ℝ) : ℂ) = 1 + (Kd.e (j + s) : ℂ) := by push_cast; ring
    rw [e2]
    exact h1
end Formalism.MainNotions.BridgeLemma₅

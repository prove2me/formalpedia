-- Prove2me | solution 1 for GlobalTheory.SeriesTie.thetaLatticeCondition_of_seriesComparison_universalChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:03.156429+00:00
-- url     : https://prove2.me/submissions/d15497e8-968b-4189-a326-86e449f048f9

import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemThPsiOfMemSpan
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_35.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeriesStatement
import Definitions.hex_db.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSeriesSpecialisedUniversalDatumMemSpanStatement
import Definitions.hex_52.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLatticeConditionOfSeriesComparisonUniversal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_62.hex_a2.Thm_GlobalTheory_SeriesTie_CellTie_injective_rdK
import Theorems.hex_9a.hex_39.Thm_GlobalTheory_SeriesTie_Faithful_injective_rdK
import Theorems.hex_53.hex_df.Thm_GlobalTheory_SeriesTie_exists_mem_thPsi_of_mem_span
import Theorems.hex_14.hex_71.Thm_GlobalTheory_SeriesTie_rdK_specU_grpSum
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_3e.hex_cc.Thm_GlobalTheory_T_specialised_universal_series_eq_twisted_thetaSeries
import Theorems.hex_66.hex_31.Thm_GlobalTheory_T_twistedSeries_specialisedUniversalDatum_mem_span
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
namespace GlobalTheory.SeriesTie
theorem _root_.solution {D : D7} {ρ : Setup D.ntw} {hρ : ρ.Good} {rd : Rds D.nexp ρ} (T : Comparison₂ hρ rd)
    (hY : GlobalTheory.UnivChar.IsUnivChar D.nexp) (hR : ∀ i, D.ntw.NonzeroIndexPlace i → ∀ j b, RatTwist hρ (rd i j b)) :
    Formalism.MainNotions.IntegralHeckeForms.TwistedSeriesSpecialisation D.nexp := by
  intro i hi j hj b k Q M χ hψ a hQa
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  let j' : Fin D.R.m := ⟨n, hj2⟩
  have T := T i j' b
  by_cases hoff : InRange D.ntw i Q ∧ ∀ a', ρ.xi i j' b D.nexp Q M (T.cls a) (T.coef a) a' ∈ Set.range (rd i j' b)
  · choose x hx using hoff.2
    rw [T.thU_eq Q M a hoff.1 x hx]
    obtain ⟨z, hz, hzr⟩ := exists_mem_thPsi_of_mem_span T (hR i hi j' b) hψ hoff.1.2.1 a
      (f := specXi ρ D.nexp i j' b k Q M χ (T.cls a) (T.coef a))
      (by
        rw [GlobalTheory.T.specialised_universal_series_eq_twisted_thetaSeries ρ hρ D.nexp hY i j' b k Q M χ hψ]
        exact GlobalTheory.T.twistedSeries_specialisedUniversalDatum_mem_span ρ hρ D.nexp hY i j' b k Q M χ hψ hoff.1 _ _ _ (T.dat a)
          fun v hv h => Finset.disjoint_left.1 hQa hv ((T.lev_iff a v).2 h))
    have e : z = Formalism.MainNotions.IntegralHeckeForms.specU D.nexp i ((j' : ℕ) + 1) b Q M k χ (grpSum D.nexp (ρ.ch i) Q M x) := by
      refine T.injective_rdK k (hzr.trans ?_)
      rw [rdK_specU_grpSum hρ (rd i j' b) k Q M χ x, specXi]
      exact Finset.sum_congr rfl fun a' _ => by rw [hx a']
    rw [← e]
    exact hz
  · rw [T.thU_off Q M a hoff, map_zero]
    exact zero_mem _
end GlobalTheory.SeriesTie

-- Prove2me | solution 1 for PositivityTheory.Xgp.t_re_pot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:27.917556+00:00
-- url     : https://prove2.me/submissions/7bf24319-4f9c-4dab-8744-f16a49abefef

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_50.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_CombLineSmoothConjInvariant
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ff.hex_cc.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XRePot
import Theorems.hex_e1.hex_32.Thm_PositivityTheory_Xgp_re_pot_isC2At_of_isPotential
import Theorems.hex_f1.hex_c8.Thm_PositivityTheory_Xgp_re_pot_samePot_line
import Theorems.hex_3d.hex_19.Thm_PositivityTheory_Xgp_re_pot_isNull_compl_univ
import Theorems.hex_24.hex_dc.Thm_PositivityTheory_Xgp_re_pot_mass_eq
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_anSys_open_basics
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_eq_top
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_formPoly_isHomogeneous_and_eval
import Theorems.hex_51.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_sumPot_expand
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
import Theorems.hex_d8.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_locDens_congr_of_eqOn
import Theorems.hex_48.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mInt_congr
import Theorems.hex_74.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_one_eq_mInt
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge
import Theorems.hex_05.hex_a0.Thm_RootFieldNumerics_combLine_smooth_conj_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp
theorem _root_.solution : ResExistsStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (D : ℕ) (σ : Type) [Fintype σ] (S : AnSys D σ) (P : Ideal (MRing ι)) (Re : Realis S P), (∀ a t, 0 < t → t ≤ S.t₀ → SamePot Re.R.A Set.univ (potOf Re.R (Re.line a t)) ((S.potT a t).pullback Re.π Re.holo.1)) ∧ (∀ (w : Fin D → σ), ptsIntegral P (pot fun j => Re.ref (w j)) (fun _ => 1) = Re.deg * S.degNum w) ∧ (∀ (w : Fin D → σ) (t : Fin D → ℝ), (∀ j, 0 < t j ∧ t j ≤ S.t₀) → ptsIntegral P (pot fun j => Re.line (w j) (t j)) (fun _ => 1) = Re.deg * S.degNum w) ∧ ∀ n : σ → ℤ, IsSmoothHerm (combLine Re.ref n) ∧ geomDeg P (combLine Re.ref n) D = Re.deg * eval (fun a => (n a : ℝ)) S.degPoly := by
  intro hE K _ ι _ D σ _ S P Re
  have href : ∀ w : Fin D → σ,
      mInt Re.R.A (fun j => potOf Re.R (Re.ref (w j))) (fun _ => 1) = Re.deg * S.degNum w := fun w =>
    PositivityTheory.Xgp.re_pot.mass_eq Re _ _ (fun j => (S.sing (w j)).1) fun j => Re.ref_pot (w j)
  refine ⟨fun a t h0 h1 => PositivityTheory.Xgp.re_pot.samePot_line Re a t h0 h1, fun w => ?_, fun w t ht => ?_,
    fun n => ?_⟩
  · rw [ptsIntegral_one_eq_mInt hE resBridge Re.R Re.arith fun j => Re.ref_smooth (w j)]
    exact href w
  · rw [ptsIntegral_one_eq_mInt hE resBridge Re.R Re.arith
        fun j => Re.line_smooth (w j) (t j) (ht j).1 (ht j).2,
      PositivityTheory.Xgp.re_pot.mass_eq Re _ (fun j => S.potT (w j) (t j))
        (fun j => (anSys_open_basics D σ S).2.2.2.1 (w j) (t j) (ht j).1 (ht j).2)
        fun j => PositivityTheory.Xgp.re_pot.samePot_line Re (w j) (t j) (ht j).1 (ht j).2]
    congr 1
    exact massIndep S.A (fun j => S.th (w j)) (fun j => S.phT (w j) (t j)) (fun j => (S.sing (w j)).1)
      fun j => ((S.reg (w j)).2.2 (t j) (ht j).1 (ht j).2).1
  · have hsm : IsSmoothHerm (combLine Re.ref n) := by
      rw [combLine_eq_top]
      exact (RootFieldNumerics.combLine_smooth_conj_invariant K ι σ Re.ref n).1 Re.ref_smooth
    refine ⟨hsm, ?_⟩
    have hQ : ∀ a, IsPotential Re.R.A (potOf Re.R (Re.ref a)) := fun a =>
      isPotential_potOf Re.R (Re.ref_smooth a)
    have h1 : ReciprocityTheory.ChartRestriction.G.Geo.geomDeg P (combLine Re.ref n) D =
        mInt Re.R.A (fun _ : Fin D => potOf Re.R (combLine Re.ref n)) (fun _ => 1) :=
      ptsIntegral_one_eq_mInt hE resBridge Re.R (L := fun _ => combLine Re.ref n) Re.arith fun _ => hsm
    have h2 : mInt Re.R.A (fun _ : Fin D => potOf Re.R (combLine Re.ref n)) (fun _ => 1) =
        mInt Re.R.A (fun _ : Fin D => sumPot (fun a => (n a : ℝ)) fun a => potOf Re.R (Re.ref a))
          (fun _ => 1) := by
      refine ReciprocityTheory.ChartRestriction.G.Geo.mInt_congr Re.R.A (locDens_congr_of_eqOn Re.R fun _ x y hy => ?_) fun _ => rfl
      have hz := (Re.R.mem x y hy).1
      show Real.log (∏ a, (Re.ref a).h (Re.R.lift x y) ^ n a) =
        ∑ a, (n a : ℝ) * Real.log ((Re.ref a).h (Re.R.lift x y))
      rw [Real.log_prod fun a _ => zpow_ne_zero _ ((Re.ref a).pos _ hz).ne']
      exact Finset.sum_congr rfl fun a _ => Real.log_zpow _ _
    have h3 := (mInt_sumPot_expand D Re.R.X Re.R.A σ Set.univ (fun a => potOf Re.R (Re.ref a))
      (fun _ a => (n a : ℝ)) (fun _ => 1) (PositivityTheory.Xgp.re_pot.isNull_compl_univ _)
      (fun a x _ => PositivityTheory.Xgp.re_pot.isC2At_of_isPotential _ (hQ a) x)
      fun w => mIntegrableCont Re.R.A _ (fun j => hQ (w j)) _ continuous_const).2
    rw [h1, h2, h3, AnSys.degPoly, (formPoly_isHomogeneous_and_eval σ D S.degNum).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [href w]
    ring
end PositivityTheory.Xgp

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.nefPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:25.62073+00:00
-- url     : https://prove2.me/submissions/f9fd69f4-ad60-415f-bba8-2e26a1a34809

import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_e6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticVarietyGenericFibreProjectiveStatement
import Definitions.hex_e3.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericIntersectionEqualsPointsIntegralStatement
import Definitions.hex_b7.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GeometricDegreeNonnegativePshStatement
import Definitions.hex_d4.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLatticeShiftNonzeroStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_27.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarization
import Theorems.hex_63.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_PB_NefPolProof_exists_ne_zero_of_relevant
import Theorems.hex_35.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_NefPolProof_fin_one_const
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_siuZ
import Theorems.hex_15.hex_67.Thm_GlobalTheory_T_arithmetic_variety_generic_fibre_projective
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_T_chart_lattice_shift_nonzero
import Theorems.hex_65.hex_3a.Thm_GlobalTheory_T_generic_intersection_equals_points_integral
import Theorems.hex_25.hex_d8.Thm_GlobalTheory_T_geometric_degree_nonnegative_psh
import Theorems.hex_06.hex_78.Thm_GlobalTheory_T_realisation_potential_degree_compatibility
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.NefPolProof
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : NefPol := by
  intro hIn D σ _ S Fl hFl K _ ι _ Ω _ _ y Re hJ hBir I hI n hn
  have hK : Nonempty K := Re.arith.1
  have hRe := GlobalTheory.T.realisation_potential_degree_compatibility hIn.resExists K ι D σ S (mCoordIdeal y) Re
  have hsm : IsSmoothHerm (combLine Re.ref n) := (hRe.2.2.2 n).1
  have hnef : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.NefOnF I (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.genIdeal y) (combLine Re.ref n).a := by
    intro W hW hle
    obtain ⟨hW', hWmap⟩ := (GlobalTheory.T.arithmetic_variety_generic_fibre_projective K ι 1).1 W hK hW
    have hPW : mCoordIdeal y ≤ W.comap (MvPolynomial.map (Int.castRingHom ℚ)) :=
      (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
    have h0 := GlobalTheory.T.geometric_degree_nonnegative_psh hIn K ι D σ S (mCoordIdeal y) Re Fl hFl hJ n hn _ hW' hPW
    have h1 := GlobalTheory.T.generic_intersection_equals_points_integral hIn K ι I hI 1 (W.comap (MvPolynomial.map (Int.castRingHom ℚ)))
      (fun _ => combLine Re.ref n) hW' (fun _ => hsm)
    rw [hWmap] at h1
    have h2 : (0 : ℝ) ≤ (I W 1 fun _ => (combLine Re.ref n).a : ℤ) := by
      rw [← h1]; exact h0
    rw [← fin_one_const]
    exact_mod_cast h2
  refine ⟨hnef, ?_⟩
  intro hpos β dβ _ _
  have hdeg := (hRe.2.2.2 n).2
  have hgp : 0 < geomDeg (mCoordIdeal y) (combLine Re.ref n) D := by
    rw [hdeg]
    exact mul_pos (by exact_mod_cast Re.deg_pos) hpos
  have h1 := GlobalTheory.T.generic_intersection_equals_points_integral hIn K ι I hI D (mCoordIdeal y) (fun _ => combLine Re.ref n) Re.arith (fun _ => hsm)
  have hI0 : 0 < I (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.genIdeal y) D (fun _ => (combLine Re.ref n).a) := by
    have : (0 : ℝ) < (I (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.genIdeal y) D (fun _ => (combLine Re.ref n).a) : ℤ) := by
      rw [ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.genIdeal, ← h1]; exact hgp
    exact_mod_cast this
  have hsec := hIn.siuZ K ι Ω y D (combLine Re.ref n).a I hI Re.arith hBir hnef hI0
  exact GlobalTheory.T.chart_lattice_shift_nonzero K ι Ω y (combLine Re.ref n).a dβ
    (exists_ne_zero_of_relevant y Re.arith.2.1.2.2) hsec
end GlobalTheory.CompanionTheory.Ar.PB

-- Prove2me | solution 1 for Chemotaxis.M3Counterexample.directionPolynomialFirstJet_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:59:55.064849+00:00
-- url     : https://prove2.me/submissions/26ebf162-0b8c-4381-93fe-781fa18f9c34

import Definitions.hex_64.hex_50.Def_Chemotaxis_Paper3_MinimalSteadyWADirection
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology
theorem implicitSensitivity_comp_hasDerivAt
    {q : ℝ → BranchImplicit} {q' : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q q' a) :
    HasDerivAt
      (fun t : ℝ => implicitSensitivityCLM (q t))
      (implicitSensitivityCLM q') a := by
  have hcomp :=
    @HasFDerivAt.comp
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
      branchImplicitNormedSpace
      ℝ inferInstance inferInstance
      q (ContinuousLinearMap.toSpanSingleton ℝ q') a
      (fun x : BranchImplicit => implicitSensitivityCLM x)
      implicitSensitivityCLM
      implicitSensitivityCLM.hasFDerivAt hq.hasFDerivAt
  have hsimpa := hcomp.hasDerivAt
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hsimpa ⊢; exact hsimpa)
theorem implicitWA1_comp_hasDerivAt
    (L : BranchImplicit →L[ℝ] WA 1)
    {q : ℝ → BranchImplicit} {q' : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q q' a) :
    HasDerivAt (fun t : ℝ => L (q t)) (L q') a := by
  have hcomp :=
    @HasFDerivAt.comp
      ℝ inferInstance
      ℝ inferInstance inferInstance
      BranchImplicit branchImplicitNormedAddCommGroup
      branchImplicitNormedSpace
      (WA 1) inferInstance inferInstance
      q (ContinuousLinearMap.toSpanSingleton ℝ q') a
      (fun x : BranchImplicit => L x) L
      L.hasFDerivAt hq.hasFDerivAt
  have hsimpa := hcomp.hasDerivAt
  first
    | exact hsimpa
    | (have hsimpa := hsimpa; simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hsimpa ⊢; exact hsimpa)
theorem implicitWA1_const_add_comp_hasDerivAt
    (c : WA 1) (L : BranchImplicit →L[ℝ] WA 1)
    {q : ℝ → BranchImplicit} {q' : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q q' a) :
    HasDerivAt (fun t : ℝ => c + L (q t)) (L q') a :=
  HasDerivAt.const_add c (implicitWA1_comp_hasDerivAt L hq)
end Chemotaxis.M3Counterexample
end
end

open Chemotaxis
open Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology

theorem solution
    {q qdot : ℝ → BranchImplicit} {qddot : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q (qdot a) a)
    (hqdot : HasDerivAt qdot qddot a) :
    HasDerivAt
      (fun t : ℝ =>
        directionPolynomialFirstJet t (q t) (qdot t))
      (directionPolynomialSecondJet a (q a) (qdot a) qddot) a := by
  have ha : HasDerivAt (fun t : ℝ => t) 1 a :=
    hasDerivAt_id a
  have hH :
      HasDerivAt (fun t : ℝ => directionProfile21 (q t))
        (implicitProfileAmbient21CLM (qdot a)) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchProfileAmbient21CLM (firstModeMeanZero 2))
      implicitProfileAmbient21CLM hq
  have hHdot :
      HasDerivAt
        (fun t : ℝ => implicitProfileAmbient21CLM (qdot t))
        (implicitProfileAmbient21CLM qddot) a :=
    implicitWA1_comp_hasDerivAt implicitProfileAmbient21CLM hqdot
  have hR :
      HasDerivAt (fun t : ℝ => directionResolved21 (q t))
        (implicitResolvedAmbient21CLM (qdot a)) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchResolvedAmbient21CLM (firstModeMeanZero 2))
      implicitResolvedAmbient21CLM hq
  have hRdot :
      HasDerivAt
        (fun t : ℝ => implicitResolvedAmbient21CLM (qdot t))
        (implicitResolvedAmbient21CLM qddot) a :=
    implicitWA1_comp_hasDerivAt implicitResolvedAmbient21CLM hqdot
  have hD :
      HasDerivAt (fun t : ℝ => directionDerivative21 (q t))
        (implicitDerivativeAmbient21CLM (qdot a)) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchDerivativeAmbientCLM (firstModeMeanZero 2))
      implicitDerivativeAmbient21CLM hq
  have hDdot :
      HasDerivAt
        (fun t : ℝ => implicitDerivativeAmbient21CLM (qdot t))
        (implicitDerivativeAmbient21CLM qddot) a :=
    implicitWA1_comp_hasDerivAt implicitDerivativeAmbient21CLM hqdot
  have hDR :
      HasDerivAt (fun t : ℝ => directionDerivResolved21 (q t))
        (implicitDerivResolvedAmbient21CLM (qdot a)) a :=
    implicitWA1_const_add_comp_hasDerivAt
      (branchDerivResolvedAmbient21CLM (firstModeMeanZero 2))
      implicitDerivResolvedAmbient21CLM hq
  have hDRdot :
      HasDerivAt
        (fun t : ℝ => implicitDerivResolvedAmbient21CLM (qdot t))
        (implicitDerivResolvedAmbient21CLM qddot) a :=
    implicitWA1_comp_hasDerivAt
      implicitDerivResolvedAmbient21CLM hqdot
  have hpopulation :
      HasDerivAt
        (fun t : ℝ => directionPopulation21 t (q t))
        (directionPopulationDot a (q a) (qdot a)) a := by
    have hp := HasDerivAt.const_add (1 : WA 1) (ha.smul hH)
    convert hp using 1 <;> (try rfl)
    simp only [directionPopulationDot, one_smul]
    abel
  have hpopulationDot :
      HasDerivAt
        (fun t : ℝ => directionPopulationDot t (q t) (qdot t))
        (directionPopulationDDot a (q a) (qdot a) qddot) a := by
    have hp := hH.add (ha.smul hHdot)
    convert hp using 1 <;> (try rfl)
    simp only [directionPopulationDDot, one_smul]
    module
  have hdenominator :
      HasDerivAt
        (fun t : ℝ => directionDenominator21 t (q t))
        (directionDenominatorDot a (q a) (qdot a)) a := by
    have hd := HasDerivAt.const_add
      ((2 : ℝ) • (1 : WA 1)) (ha.smul hR)
    convert hd using 1 <;> (try rfl)
    simp only [directionDenominatorDot, one_smul]
    abel
  have hdenominatorDot :
      HasDerivAt
        (fun t : ℝ => directionDenominatorDot t (q t) (qdot t))
        (directionDenominatorDDot a (q a) (qdot a) qddot) a := by
    have hd := hR.add (ha.smul hRdot)
    convert hd using 1 <;> (try rfl)
    simp only [directionDenominatorDDot, one_smul]
    module
  have hpopulationCube :
      HasDerivAt
        (fun t : ℝ => directionPopulation21 t (q t) ^ 3)
        (directionPopulationCubeDot a (q a) (qdot a)) a := by
    have hsimpa := hpopulation.pow 3
    exact hsimpa
  have hpopulationCubeDot :
      HasDerivAt
        (fun t : ℝ =>
          directionPopulationCubeDot t (q t) (qdot t))
        (directionPopulationCubeDDot
          a (q a) (qdot a) qddot) a := by
    have hthree : HasDerivAt
        (fun _ : ℝ => (3 : WA 1)) 0 a :=
      hasDerivAt_const a (3 : WA 1)
    have hp :=
      (hthree.mul (hpopulation.pow 2)).mul hpopulationDot
    convert hp using 1 <;> (try rfl)
    simp only [directionPopulationCubeDDot, Pi.mul_apply, pow_two]
    ring
  have hcore :
      HasDerivAt
        (fun t : ℝ => directionFluxCore t (q t))
        (directionFluxCoreDot a (q a) (qdot a)) a := by
    have hsimpa := hpopulationCube.mul hDR
    exact hsimpa
  have hcoreDot :
      HasDerivAt
        (fun t : ℝ =>
          directionFluxCoreDot t (q t) (qdot t))
        (directionFluxCoreDDot a (q a) (qdot a) qddot) a := by
    have hc :=
      (hpopulationCubeDot.mul hDR).add
        (hpopulationCube.mul hDRdot)
    convert hc using 1 <;> (try rfl)
    simp only [directionFluxCoreDDot]
    ring
  have hchi :
      HasDerivAt (fun t : ℝ => (q t).2) (qdot a).2 a :=
    implicitSensitivity_comp_hasDerivAt hq
  have hchidot :
      HasDerivAt (fun t : ℝ => (qdot t).2) qddot.2 a :=
    implicitSensitivity_comp_hasDerivAt hqdot
  have hleft :
      HasDerivAt
        (fun t : ℝ =>
          directionDenominatorDot t (q t) (qdot t) *
              directionDerivative21 (q t) +
            directionDenominator21 t (q t) *
              implicitDerivativeAmbient21CLM (qdot t))
        (directionDenominatorDDot a (q a) (qdot a) qddot *
              directionDerivative21 (q a) +
            (2 : WA 1) *
              directionDenominatorDot a (q a) (qdot a) *
                implicitDerivativeAmbient21CLM (qdot a) +
            directionDenominator21 a (q a) *
              implicitDerivativeAmbient21CLM qddot) a := by
    have hl :=
      (hdenominatorDot.mul hD).add
        (hdenominator.mul hDdot)
    convert hl using 1 <;> (try rfl)
    ring
  have hright :
      HasDerivAt
        (fun t : ℝ =>
          (qdot t).2 • directionFluxCore t (q t) +
            (q t).2 • directionFluxCoreDot t (q t) (qdot t))
        (qddot.2 • directionFluxCore a (q a) +
          (2 : ℝ) • (qdot a).2 •
            directionFluxCoreDot a (q a) (qdot a) +
          (q a).2 •
            directionFluxCoreDDot a (q a) (qdot a) qddot) a := by
    have hr :=
      (hchidot.smul hcore).add (hchi.smul hcoreDot)
    refine hr.congr_deriv ?_
    module
  have hsimpa := hleft.sub hright
  exact hsimpa

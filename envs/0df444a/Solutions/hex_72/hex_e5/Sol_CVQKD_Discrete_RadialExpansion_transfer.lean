-- Prove2me | solution 1 for CVQKD.Discrete.RadialExpansion.transfer
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:18.323582+00:00
-- url     : https://prove2.me/submissions/f9f10411-f194-4d29-bbec-b1edc7131603

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_61.hex_49.Thm_CVQKD_Discrete_OpticalTilt_bad_bound
import Theorems.hex_53.hex_5e.Thm_CVQKD_Discrete_closed_recovered_two_mode
import Theorems.hex_a6.hex_34.Thm_CVQKD_Discrete_tilted_synthesis
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_b0.hex_12.Thm_CVQKD_Operator_truncatedDomain_subset_matrixBall

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open Set
variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}
open CVQKD.Discrete.RadialExpansion

theorem solution (h : RadialExpansion n η g ψ) (hn : 4 ≤ n) (hη : η < 1)
    (A : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : A.a ^ 2 ≤ A.h)
    (L : Levels m →L[ℂ] Levels m) (hL : A.DiskBound s L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (u : ℝ) {S : Set ParameterMatrix} (hS : MeasurableSet S)
    (hbad : S ∩ truncatedDomain η ⊆ (scoreTilt A hs ha).bad n (A.exponent s) u) :
    retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
      (copyPiece n η g S) ≤
      (q * Real.exp (-u)) * ∫ X in S, radialEnergy g X ∂truncatedMeasure n η := by
  refine (closed_recovered_two_mode A hs ha L hL ρ hρ hk e₀ he₀ _).2.trans ?_
  have hi : ((manuscriptMeasure n).restrict (S ∩ truncatedDomain η)) =
      (truncatedMeasure n η).restrict S := (Measure.restrict_restrict hS).symm
  have hh (i : Fin (K+1) × Fin q) := (scoreTilt A hs ha).bad_bound hn
    (hS.inter (measurableSet_truncatedDomain η))
    (inter_subset_right.trans (truncatedDomain_subset_matrixBall hη)) (g i)
    (by rw [IntegrableOn,hi]; exact (h.first i).restrict)
    (by rw [IntegrableOn,hi]; exact (h.second i).restrict) (A.exponent s) u hbad
  simp_rw [hi] at hh
  have he := (tilted_synthesis (by omega) hs ha
    (fun i => physicalEveEquiv n (piece n η (g i) S))).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hh i)) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos (A.exponent s)).le).trans_eq ?_
  unfold radialEnergy
  rw [integral_finsetSum _ (fun i _ => (h.second i).integrableOn),← Finset.mul_sum,
    mul_left_comm (Real.exp _),← mul_assoc (Real.exp _), ← Real.exp_add,
    show A.exponent s + -(A.exponent s + u) = -u by ring,mul_assoc]

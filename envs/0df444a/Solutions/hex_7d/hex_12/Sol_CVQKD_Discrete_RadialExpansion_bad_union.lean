-- Prove2me | solution 1 for CVQKD.Discrete.RadialExpansion.bad_union
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:49:19.638834+00:00
-- url     : https://prove2.me/submissions/fb550aa4-2ca0-4b57-a43c-e09952367c34

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_8c.hex_8c.Thm_CVQKD_Discrete_RadialExpansion_integral
import Theorems.hex_72.hex_e5.Thm_CVQKD_Discrete_RadialExpansion_transfer
import Theorems.hex_53.hex_5e.Thm_CVQKD_Discrete_closed_recovered_two_mode
import Theorems.hex_d6.hex_52.Thm_CVQKD_Discrete_retained_pair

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
variable {K k q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}
open CVQKD.Discrete.RadialExpansion

theorem solution (h : RadialExpansion n η g ψ) (hq : 0 < q) (hn : 4 ≤ n) (hη : η < 1)
    (A : ScoreTest n m l) (B : ScoreTest n m k) (hAB : ∀ r, A.accepted r ⊆ B.accepted r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : A.a ^ 2 ≤ A.h) (hb : B.a ^ 2 ≤ B.h)
    (L : Levels m →L[ℂ] Levels m) (hA : A.DiskBound s L) (hB : B.DiskBound t L)
    (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : TraceClass.sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (u v : ℝ) :
    let S := excluded n (scoreTilt A hs ha) (scoreTilt B ht hb) (A.exponent s) (B.exponent t) u v
    retainedMass A L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary
      (copyPiece n η g S) ≤
      (q * (Real.exp (-u) + Real.exp (-v))) * ∫ X in S, radialEnergy g X ∂truncatedMeasure n η := by
  let S := (scoreTilt A hs ha).bad n (A.exponent s) u
  let W := (scoreTilt B ht hb).bad n (B.exponent t) v
  have hS : MeasurableSet S := OpticalTilt.measurable_bad _ _ _ _
  have hW : MeasurableSet W := OpticalTilt.measurable_bad _ _ _ _
  have hd : Disjoint S (W \ S) := disjoint_sdiff_right
  have hx := h.transfer hn hη A hs ha L hA ρ hρ hk e₀ he₀ u hS inter_subset_left
  have hy := h.transfer hn hη B ht hb L hB ρ hρ hk e₀ he₀ v (hW.diff hS)
    (inter_subset_left.trans sdiff_subset)
  have hi := (h.integral (by omega) hη S).1
  have hp : copyPiece n η g (S ∪ (W \ S)) =
      copyPiece n η g S + copyPiece n η g (W \ S) := by
    simp_rw [← (h.integral (by omega) hη _).2]
    exact setIntegral_union hd (hW.diff hS) hi.integrableOn hi.integrableOn
  dsimp only [excluded]
  rw [show S ∪ W = S ∪ (W \ S) by ext; simp,hp,mul_add,
    setIntegral_union hd (hW.diff hS) h.energy.integrableOn h.energy.integrableOn]
  exact retained_pair A B hAB L _ (recoveryChannel_positive ρ hρ hk e₀ he₀)
    (recoveryChannel_trace ρ hρ hk e₀ he₀) _ _ _
    (closed_recovered_two_mode A hs ha L hA ρ hρ hk e₀ he₀ _).1
    (closed_recovered_two_mode A hs ha L hA ρ hρ hk e₀ he₀ _).1
    (closed_recovered_two_mode B ht hb L hB ρ hρ hk e₀ he₀ _).1
    (mul_pos (by exact_mod_cast hq) (Real.exp_pos _))
    (mul_pos (by exact_mod_cast hq) (Real.exp_pos _)) hx hy

-- Prove2me | solution 1 for CVQKD.Discrete.closed_recovered_two_mode
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:10.019365+00:00
-- url     : https://prove2.me/submissions/cf5d4c6f-b058-41d4-bdc4-8747edba6b15

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1e.hex_76.Thm_CVQKD_Discrete_closed_integrated_two_mode

noncomputable section

/-! The full physical bad-score estimate for any measurable part of
the compact coherent resolution. The coefficient norm remains local. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.TraceClass
variable {m l K : ℕ} {η : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem solution (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s)
    (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m)
    (hL : T.DiskBound s L) (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (ψ : Joint n (CanonicalCopy n)) :
    Integrable (retainedDensity T L (recoveryChannel n K ρ e₀)
      (fixedEnsemble n K).unitary ψ) ∧
    retainedMass T L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary ψ ≤
      Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ :=
  closed_integrated_two_mode T hs ha L hL (recoveryChannel n K ρ e₀)
    (recoveryChannel_positive ρ hρ hk e₀ he₀) (recoveryChannel_trace ρ hρ hk e₀ he₀)
    (fixedEnsemble n K).unitary ψ

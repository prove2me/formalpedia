-- Prove2me | solution 1 for GlobalTheory.CharDepth.nuW_le_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T03:08:39.285362+00:00
-- url     : https://prove2.me/submissions/c3e981ab-5333-4bf0-b1b9-54a8ecef7f6b

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_f7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDepthLeResidueCharTwoStatement
import Definitions.hex_40.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPoint
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_3e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuationBoundAtResidueCharacteristic
import Theorems.hex_ea.hex_eb.Thm_Formalism_L2_Pj_Crude_crv_vLa_char
import Theorems.hex_65.hex_5d.Thm_GlobalTheory_CharDepth_ramOverZ_pos_place
import Theorems.hex_23.hex_d1.Thm_GlobalTheory_CharDepth_vV_eq_zero_of_isUnit
import Theorems.hex_e4.hex_ab.Thm_GlobalTheory_IntChartExists_intChart_exists
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_76.hex_c7.Thm_GlobalTheory_T_integralChartDepth_le_residueChar_two
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CharDepth
theorem solution : ∀ (p : ℕ) [Fact p.Prime], AvFSt p → HTFSt p → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (f : ℕ) (vd : ℝ), 0 ≤ vd → UpperTheory.Depth.SplitAt H.d p → UpperTheory.Depth.SplitPlaces p H f vd → ∀ (la : HeightOneSpectrum (𝓞 c.F)), resCharOf la = p → ∀ (k n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ), DomW Dw a → Fintype.card (Lt1 Dw) ≤ n → ∀ Ap : ℝ, 0 ≤ Ap → (∀ τ, InPsi H τ → (a (τ, 0) : ℝ) ≤ Ap) → (open Classical in nuW Xo c la k a n ≤ (((ramOverZ la : ℝ) * ((f : ℝ) * Dw.q * (1 + vd / 2) * Ap + Dw.q * ∑ τ ∈ Finset.univ.filter (fun τ => ¬ InPsi H τ), (a (τ, 0) : ℝ)) : ℝ) : EReal)) := by
  intro p _ hA hH E _ _ _ H Dw l Xo c inst hst f vd hvd hsp hT la hla k n a ha hn Ap hAp hle
  obtain rfl : inst = H.starRing := GlobalTheory.PowGerm.starSt E H inst hst
  letI := H.starRing
  have hE : IntChartEx Xo c := (GlobalTheory.IntChartExists.intChart_exists E H Dw l Xo c).2.1 hst
  refine max_le ?_ ?_
  · rw [EReal.coe_nonneg]
    positivity
  refine iSup_le fun T => iSup_le fun io => iSup_le fun e => iSup_le fun ho => iSup_le fun y => iSup_le fun hy => ?_
  obtain ⟨C⟩ := hE T io y hy
  have hv : vV T.V ((p : ℕ) : T.Fr) = (e : ℤ) * (ramOverZ la : ℤ) := by
    rw [← map_natCast io, ho.2, ← hla, Crude.crv_vLa_char]
  have he : 0 < e := ho.1
  have hnu : ¬ IsUnit ((p : ℕ) : T.V) := by
    intro hu
    have h0 := vV_eq_zero_of_isUnit T hu
    rw [map_natCast, hv] at h0
    have := ramOverZ_pos_place la
    have : (0 : ℤ) < (e : ℤ) * (ramOverZ la : ℤ) := by positivity
    omega
  refine (iInf_le _ C).trans ((GlobalTheory.T.integralChartDepth_le_residueChar_two p hA hH E H Dw l Xo c T io y C hy hnu hsp f vd hvd hT e k n a he ha hn Ap hAp hle).trans (le_of_eq ?_))
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  rw [hv, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_cancel_left₀ _ he']

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.Mult.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:07.394095+00:00
-- url     : https://prove2.me/submissions/12250df6-b495-454f-9fda-48ad8b2317ea

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_ac.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValueStatement
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBound
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_norm_le_of_small
import Theorems.hex_b3.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_mem_chartLatNm_mul
import Theorems.hex_9d.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_nonzeroDefect_height_power_absorbs_constants
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_scaled_bound
import Theorems.hex_10.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_nOf_smul
import Theorems.hex_96.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Mult_deg_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_CompHt_LieTie_scale
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_91.hex_41.Thm_GlobalTheory_FlatLine_FlatExists_deg_eq
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_a1.hex_4b.Thm_GlobalTheory_ProjVar_Var_IsCurve_deg_eq
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_ProjVar_Var_deg_eq
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_ShortSpanCompare_ValueLaw_scale
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_VB_IsVB_deg_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Mult
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {S : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
namespace GlobalTheory.CompanionTheory.Ar.Plug.Mult
theorem _root_.solution (Or : RootOrigin Y S RM Fx) (u : GlobalTheory.AllWt.Weight Dw) (nu : Top.Wt (CMType H) (Dw.p + Dw.q))
    {q₀ : ℕ} (hq₀ : 0 < q₀) {n₀ : Option (RootIx Dw) → ℤ} {ε : RM.Ω}
    (hεm : ε ∈ chartLatNm RM.y (Top.combLine (RM.line 1) n₀).a 1) {w e : MRing RM.ι}
    (hform : Small.IsFormOff (mCoordIdeal RM.y) (w * e))
    (hev : ∀ z : (Σ k, RM.ι k) → ℂ, MvPolynomial.aeval z e ≠ 0 →
      ∃ x, Small.HasVal RM.y (Top.combLine (RM.line 1) n₀).a ε z x)
    {C s t : ℝ} (q : ℕ) (hq : (q : ℝ) * s = 8 * q₀) (m : Option (RootIx Dw) → ℤ)
    (hmZ : ∀ j, m j = q * nOf u j - 8 * n₀ j)
    (hmR : ∀ j, (m j : ℝ) = q * RM.coef (reW u - s • nu) s j)
    (hI : ∀ z ∈ mcPts (mCoordIdeal RM.y), MvPolynomial.aeval z w ≠ 0 → ∀ x : ℂ,
      Small.HasVal RM.y (Top.combLine (RM.line 1) n₀).a ε z x → x ≠ 0 →
        s / q₀ * Real.log ‖x‖ + RM.weight (Top.scale s) (reW u - s • nu) s z ≤
          C * s + Real.log (∏ r, (Or.sing r).h z ^ nOf u (some r)))
    (τ : ℕ) (σ : RM.Ω) (hσ : σ ∈ chartLatNm RM.y (Top.combLine (RM.line (Top.scale s)) m).a τ)
    (hS : IsSmallH (mCoordIdeal RM.y) RM.y (Small.shiftH (Top.combLine (RM.line (Top.scale s)) m) (q * t)) τ σ) :
    σ * (ε ^ 8) ^ τ ∈ modelSmall Or ((τ * q) • u) (Real.exp (((τ * q : ℕ) : ℝ) * (t + C * s))) := by
  have hD : ∀ k, degOf RM ((τ * q) • u) k = τ * (Top.combLine (RM.line (Top.scale s)) m).a k +
      ((8 * τ : ℕ) : ℤ) * (Top.combLine (RM.line 1) n₀).a k := deg_eq u n₀ m q τ _ hmZ
  rw [← pow_mul]
  refine ⟨mem_chartLatNm_mul RM.y _ _ _ τ (8 * τ) hD hσ hεm, ?_⟩
  show HodgeLe Or _ _ _
  unfold HodgeLe
  refine ⟨w * e, hform, fun z hz hne W hW => ?_⟩
  rw [map_mul] at hne
  obtain ⟨x, hx⟩ := hev z (right_ne_zero_of_mul hne)
  have hb := norm_le_of_small RM.y (Small.shiftH (Top.combLine (RM.line (Top.scale s)) m) (q * t)) _ _ ε σ τ (8 * τ)
    hD hS hz hx hW
  have hSv : 0 < ∏ r, (Or.sing r).h z ^ nOf u (some r) :=
    Finset.prod_pos fun r _ => zpow_pos ((Or.sing r).pos z hz.1) _
  have hfin := nonzeroDefect_height_power_absorbs_constants (X := ‖x‖) (Hh := (Top.combLine (RM.line (Top.scale s)) m).h z)
    (S := ∏ r, (Or.sing r).h z ^ nOf u (some r)) (t := t) (d := C * s) (W := ‖W‖) (τ := τ) (q := q)
    (norm_nonneg _) ((Top.combLine (RM.line (Top.scale s)) m).pos z hz.1) hSv
    (fun h0 => scaled_bound RM (reW u) nu hz.1 q q₀ hq₀ s C _ _ hSv x (norm_ne_zero_iff.1 h0) m hq hmR
      (hI z hz (left_ne_zero_of_mul hne) x hx (norm_ne_zero_iff.1 h0))) hb
  have hprod : ∏ r, (Or.sing r).h z ^ nOf ((τ * q) • u) (some r) =
      (∏ r, (Or.sing r).h z ^ nOf u (some r)) ^ (τ * q) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [nOf_smul, mul_comm, zpow_mul, zpow_natCast]
  rw [hprod]
  exact hfin
end GlobalTheory.CompanionTheory.Ar.Plug.Mult

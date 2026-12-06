-- Prove2me | solution 1 for GlobalTheory.ThetaBound.bound_of_chBound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:12:52.493142+00:00
-- url     : https://prove2.me/submissions/502f327b-621d-4578-a99f-68fa34662bee

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_de.hex_31.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValuationLowerBoundHostFieldAllPlacesStatement
import Definitions.hex_5c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsExtAllModelsUniformised
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_0f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsThetaValData
import Definitions.hex_f9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfCastDvd
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_3c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleValueIntegralFramedPointExtensionFieldStatement
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_6d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBound
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_16.hex_64.Thm_Formalism_L2_Pj_nval_bc
import Theorems.hex_cd.hex_a6.Thm_Formalism_L2_Pj_nval_smul
import Theorems.hex_6c.hex_70.Thm_GlobalTheory_PlaceInt_hv_linear
import Theorems.hex_2d.hex_af.Thm_GlobalTheory_PlaceInt_uu_through_moves
import Theorems.hex_36.hex_31.Thm_GlobalTheory_PowGerm_starRing_ext_of_star
import Theorems.hex_f0.hex_39.Thm_GlobalTheory_RatData_exists_thetaVal_data
import Theorems.hex_67.hex_db.Thm_GlobalTheory_T_harmonicValue_translated_product_valuation_bound
import Theorems.hex_f6.hex_ab.Thm_GlobalTheory_T_thetaRule_value_integral_framed_point_extension_field
import Theorems.hex_14.hex_64.Thm_GlobalTheory_ThetaBound_Prep_exists_good_chart_allRat
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_ThetaBound_exists_fac
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_ThetaBound_exists_resChar
import Theorems.hex_72.hex_ea.Thm_GlobalTheory_ThetaBound_nrm_isIntegral
import Theorems.hex_b2.hex_6f.Thm_GlobalTheory_ThetaBound_nrm_mul
import Theorems.hex_a2.hex_6b.Thm_GlobalTheory_ThetaBound_nrm_ne_zero
import Theorems.hex_c8.hex_f9.Thm_GlobalTheory_ThetaBound_vLa_mul
import Theorems.hex_51.hex_c5.Thm_GlobalTheory_ThetaBound_vLa_nonneg
import Theorems.hex_90.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ffvMap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.ThetaBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
theorem solution (Xo : Moduli Dw l) (c : Coeff l) (π : 𝓞 E) (hπ : π ≠ 0)
    (hM : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ l.M → ¬ ℓ ^ 2 ∣ l.M ∧
      ∃ α α' : 𝓞 E, α * α' = π ∧ α * H.bar α = (ℓ : 𝓞 E) ∧ l.Mb ≤ Ideal.span {H.bar α})
    [inst : StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) (la : HeightOneSpectrum (𝓞 c.F))
    (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (ρ : ℝ)
    (hρ : ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y) (e : ℕ),
      OverLa la T.V io e → ChBound C e ρ w n)
    (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (ho : OverLa la T.V io e) (y : IntFr Xo c T io) (hy : T.FinRes)
    (f : Rul Xo c) (hf : f ∈ thGen Xo c nab w n) :
    ((-(ρ + ((vLa la (nrm Dw c w π) : ℤ) : ℝ)) : ℝ) : EReal) ≤ nval T.V e (evI y f) := by
  obtain rfl : inst = H.starRing := GlobalTheory.PowGerm.starRing_ext_of_star inst H.starRing hnab.1
  letI := H.starRing
  obtain ⟨x, P, hP, hf⟩ := hf
  have hM0 : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨T', iT, r, y', C', ⟨hr, hiT, φ, hφ, hmap⟩, hfin, hgood, hrat⟩ :=
    Prep.exists_good_chart_allRat E H Dw l Xo c hnab.1 T io y hy (l.M ^ 2) (pow_pos hM0 2)
  have ho' := ho.bc iT hr hiT
  rw [← nval_bc iT hr hiT e]
  obtain ⟨ℓ, hp, hu⟩ := exists_resChar T' hfin
  obtain ⟨n', A, Bn, α, α', β, e1, a1, a2, a3, a4, a5⟩ := exists_fac Xo π hM ℓ hp
  letI := (iT.comp io).toAlgebra
  choose F hF using fun b : Fin n =>
    (RatData.exists_thetaVal_data E H Dw l Xo c T'.Fr y'.1).1 hrat (x b)
  have hev : iT (evI y f) = thExpr Xo c nab y'.1 P F := by
    letI : Algebra T.Fr T'.Fr := iT.toAlgebra
    exact GlobalTheory.T.thetaRule_value_integral_framed_point_extension_field E H Dw l Xo c nab hnab T io y T'.Fr φ hφ y'.1 hmap w n x P hP F hF f hf
  have ht : ∀ b, ∃ t' : ptO Xo (xOf y') ⟶ Xo.univ.t.G, KilledBy Xo (l.Mb ^ 2) t' ∧
      IsUUOver Xo.univ.t.G Xo.univ.t.PP l.M (sOf1 y') 1 t' (F b) := by
    intro b
    have h1 : levPt Xo y'.1.x (x b) ^ l.M = 1 := by
      obtain ⟨t', -, -, -, -, b1, b2, -⟩ := hF b
      rw [← b1, ← pow_mul, ← pow_two]
      exact (a5 _ t' b2).1
    obtain ⟨t', -, b2, b3⟩ := (uu_through_moves E H Dw l Xo T'.Fr (xOf y') l.M l.odd (sOf1 y')).2 _ _ (F b) h1 (hF b)
    exact ⟨t', b2, b3⟩
  choose t' ht1 ht2 using ht
  have hb := GlobalTheory.T.harmonicValue_translated_product_valuation_bound E H Dw l Xo c hnab.1 T' (iT.comp io) y' C' hgood nab hnab (r * e) ρ w n ho'.1
    (hρ T' _ y' C' _ ho') l.M n' A Bn α β l.odd a2 a3 a4 (hu n' a1) (fun _ => 1) t' F
    (fun b => ⟨one_pow _, (a5 _ _ (ht1 b)).1, by
      haveI := Xo.univ.t.act.hom (α * β)
      rw [MonObj.one_comp, one_pow], (a5 _ _ (ht1 b)).2, ht2 b⟩) P hP.1
    (ReciprocityTheory.ChartRestriction.G.PullbackSections.ffvMap E H Dw l c w n P hP T' _)
  have hh := (hv_linear E H Dw l Xo c hnab.1 nab hnab T'.Fr y'.1 n P).2.2 l.M F
  have hα : α ≠ 0 := by rintro rfl; exact hπ (by rw [← e1, zero_mul])
  have hα' : α' ≠ 0 := by rintro rfl; exact hπ (by rw [← e1, mul_zero])
  rw [map_mul, _root_.mul_assoc, nval_smul ho' (nrm_ne_zero c w hα), ← hh] at hb
  have hv1 : vLa la (nrm Dw c w α) ≤ vLa la (nrm Dw c w π) := by
    rw [← e1, nrm_mul, vLa_mul la (nrm_ne_zero c w hα) (nrm_ne_zero c w hα')]
    have := vLa_nonneg la (nrm_ne_zero (Dw := Dw) c w hα') (nrm_isIntegral c w α')
    omega
  rw [hev]
  change _ ≤ _ + nval T'.V (r * e) (thExpr Xo c nab y'.1 P F) at hb
  generalize nval T'.V (r * e) (thExpr Xo c nab y'.1 P F) = v at hb ⊢
  have hv2 : ((vLa la (nrm Dw c w α) : ℤ) : ℝ) ≤ ((vLa la (nrm Dw c w π) : ℤ) : ℝ) := by exact_mod_cast hv1
  induction v using EReal.rec with
  | bot => simp at hb
  | top => exact le_top
  | coe v =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hb
    rw [EReal.coe_le_coe_iff]
    linarith

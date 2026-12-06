-- Prove2me | solution 1 for GlobalTheory.IntegralExt.exists_ext_chart_unif
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:20:37.461223+00:00
-- url     : https://prove2.me/submissions/77e23319-4b4d-4cbd-8ea4-38340b6f9504

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_40.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPoint
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_37.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointIntegralOpenDisc
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantArcEigenbasisFlatBaseChange
import Definitions.hex_3d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarisationSectionGeneratesOfSpecialFibre
import Definitions.hex_75.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_IntegralThetaSectionExistsAndBaseChange
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FiniteExtensionRamificationEmbedding
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecUnitClosedFibre
import Definitions.hex_07.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelPadicPrincipallyPolarised
import Definitions.hex_61.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsNonzeroOfGenerator
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5c.hex_6b.Thm_Formalism_L2_Pj_frMap_trans
import Theorems.hex_16.hex_64.Thm_Formalism_L2_Pj_nval_bc
import Theorems.hex_54.hex_90.Thm_GlobalTheory_EtaVal_finite_extension_ramification_embedding
import Theorems.hex_e4.hex_ab.Thm_GlobalTheory_IntChartExists_intChart_exists
import Theorems.hex_ec.hex_aa.Thm_GlobalTheory_IntegralExt_exists_unif_of_split
import Theorems.hex_9e.hex_9a.Thm_GlobalTheory_IntegralExt_integral_baseChange
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_e5.hex_1c.Thm_GlobalTheory_SS_finiteDimensional_of_finite_of_isFractionRing
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_UnifAfterExt_exists_split_baseChange
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntegralExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l),
 letI := H.starRing
 ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (la : HeightOneSpectrum (𝓞 c.F)) (e : ℕ), OverLa la T.V io e → y.IsAlg → ∃ (T' : CDVR) (φ : T.Fr →+* T'.Fr) (y' : IntFr Xo c T' (φ.comp io)) (e' : ℕ), φ.Finite ∧ OverLa la T'.V (φ.comp io) e' ∧ y'.IsAlg ∧ (∀ a : T.V, ∃ b : T'.V, algebraMap T'.V T'.Fr b = φ (algebraMap T.V T.Fr a)) ∧ (letI := io.toAlgebra; letI := (φ.comp io).toAlgebra; FrMap ({ φ with commutes' := fun _ => rfl } : T.Fr →ₐ[c.F] T'.Fr) y.1 y'.1) ∧ (∀ f : Rul Xo c, IsNatural (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) f → evI y' f = φ (evI y f) ∧ nval T'.V e' (evI y' f) = nval T.V e (evI y f)) ∧ ∃ C : IntegralChartA3 Xo c T' (φ.comp io) y', FrTrunc C.I.G (𝟙 (Sp T'.V)) (chD C.ch) C.xT C.eT ∧ ∃ P : PELUnif (maximalIdeal T'.V) C.I.G, P.TorsionIso := by
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro T io y la e ho hy
  have : Finite (ResidueField T.V) := hy
  obtain ⟨hL, -⟩ := GlobalTheory.Reg.evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨G, t, m1, m2, -⟩ := y.2.2
  obtain ⟨W, _, _, _, hc, _, hf, hi, hr, hS⟩ := GlobalTheory.UnifAfterExt.exists_split_baseChange T.V G.G G.semi
  have hz : CharZero W := charZero_of_injective_ringHom hi
  let T' : Formalism.L2.Pj.CDVR := { V := W }
  obtain ⟨φ, r, hr0, hφ, hv, -⟩ := GlobalTheory.EtaVal.finite_extension_ramification_embedding T T' (algebraMap T.V W) hi
    (RingHom.finite_algebraMap.2 hf)
  letI := io.toAlgebra
  letI := (φ.comp io).toAlgebra
  let ψ : T.Fr →ₐ[c.F] T'.Fr := { φ with commutes' := fun _ => rfl }
  obtain ⟨z, hz⟩ := hL.bc _ _ ψ y.1
  let y' : IntFr Xo c T' (φ.comp io) :=
    ⟨z, hL.test _ z, integral_baseChange T T' io (φ.comp io) _ hi ψ hφ y.1 z hz y.2.2⟩
  obtain ⟨C, hC⟩ := (GlobalTheory.IntChartExists.intChart_exists E H Dw l Xo c).2.2 (fun _ => rfl) T' _ y'
  refine ⟨T', φ, y', r * e, ?_, ho.bc φ hr0 hv, hr, fun a => ⟨_, (hφ a).symm⟩, hz, fun f hf => ?_, C, hC,
    exists_unif_of_split T T' _ φ hφ m1 m2 hz.1 C.I.m1 C.I.m2 hS⟩
  · letI := φ.toAlgebra
    exact GlobalTheory.SS.finiteDimensional_of_finite_of_isFractionRing T.V T.Fr W T'.Fr (RingHom.ext fun a => (hφ a).symm)
  · have h : evI y' f = φ (evI y f) := by
      have h1 := y.2.1
      have h2 := y'.2.1
      show evalAt _ _ f z = φ (evalAt _ _ f y.1)
      unfold evalAt
      rw [dif_pos h1, dif_pos h2]
      exact hL.wd f hf _ _ _ _ _ _ _ z h2.choose_spec.choose_spec.choose_spec
        (Formalism.L2.Pj.frMap_trans (Xo := Xo) (c := c) _ _ _ _ ψ _ y.1 z h1.choose_spec.choose_spec.choose_spec hz)
    exact ⟨h, h ▸ nval_bc φ hr0 hv e _⟩

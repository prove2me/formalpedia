-- Prove2me | solution 1 for GlobalTheory.CuspFrom.point_exp_eq_of_isometry_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:03:39.981903+00:00
-- url     : https://prove2.me/submissions/f7cb5af9-5f65-4e60-a96c-9aa33bcc19c1

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_1e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArithmeticCMKnownTheoremsProof
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcAgreesAnalyticDictionary
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointExpEqOfIsometry
import Definitions.hex_4e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcEqFlowOrbit
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffNeZeroOfFourierJacobiArcDatum
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsPeriodCompIsometry
import Definitions.hex_8a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyFamilyUnifIffUnifAt
import Definitions.hex_ac.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcsOnFlowLinesOfAnalyticModelOnOrbit
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_97.hex_49.Thm_GlobalTheory_ArcCM_isHolTo_exp_of_isPeriod
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_29.hex_4a.Thm_GlobalTheory_ArcPts_exp_eq_of_matching_markings
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_94.hex_52.Thm_GlobalTheory_UnifPoint_point_eq_iff_isometry_closed
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcCM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.CuspFrom
open scoped LaurentSeries
open GlobalTheory GlobalTheory.CuspFrom
namespace GlobalTheory.CuspFrom
theorem _root_.solution (hK : Known) {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (Fu : FamilyUnif Xo σ ty) (i i' : Fin Fu.n) (P : (Fu.Di i).La →+ (Fin g → ℂ))
    (P' : (Fu.Di i').La →+ (Fin g → ℂ)) (gm : (Fu.Di i).La ≃ₗ[𝓞 E] (Fu.Di i').La)
    (L : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (hpq : 1 ≤ D.p + D.q) (hσ : σ (baseKA l).ρ = H.rt0)
    (hty : IsTypeFn H D.p D.q ty) (hA' : ∀ a, ∃ x, gm (Fu.t i a) = Fu.t i' a + l.A • x)
    (hP : IsPeriod (Fu.Di i) ty P) (hP' : IsPeriod (Fu.Di i') ty P')
    (hiso : ∀ u v, (Fu.Di i').EF (gm u) (gm v) = (Fu.Di i).EF u v)
    (hM : ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∃ e, gm (Fu.t i v) = Fu.t i' v + l.M • e)
    (hL : ∀ u, P' (gm u) = L (P u)) : Fu.u i P = Fu.u i' P' ∧ ∀ z, (Fu.ex i' P' (L z)).left = (Fu.ex i P z).left := by
  have hu : Fu.u i P = Fu.u i' P' :=
    (GlobalTheory.UnifPoint.point_eq_iff_isometry_closed hK.theta hK.laws E H D l Xo σ g ty hpq hσ hty (Fu.Di i) (Fu.Di i')
      (Fu.t i) (Fu.t i') P P' (Fu.u i P) (Fu.u i' P') (Fu.ex i P) (Fu.ex i' P')
      ⟨Fu.over_σ i P hP, hP, ⟨Fu.ex_add i P hP, Fu.ex_onto i P hP, GlobalTheory.ArcCM.isHolTo_exp_of_isPeriod Fu i P hP,
        (Fu.ex_diff i P hP).1, (Fu.ex_diff i P hP).2⟩, Fu.ex_ker i P hP, Fu.ex_lin i P hP, Fu.ex_weil i P hP,
        Fu.ex_eta i P hP, Fu.ex_etaA i P hP⟩
      ⟨Fu.over_σ i' P' hP', hP', ⟨Fu.ex_add i' P' hP', Fu.ex_onto i' P' hP', GlobalTheory.ArcCM.isHolTo_exp_of_isPeriod Fu i' P' hP',
        (Fu.ex_diff i' P' hP').1, (Fu.ex_diff i' P' hP').2⟩, Fu.ex_ker i' P' hP', Fu.ex_lin i' P' hP',
        Fu.ex_weil i' P' hP', Fu.ex_eta i' P' hP', Fu.ex_etaA i' P' hP'⟩).2 ⟨gm, L, hiso, hM, hA', hL⟩
  obtain rfl : i = i' := Fu.disj i i' P P' hP hP' hu
  letI : StarRing (𝓞 E) := H.starRing
  exact GlobalTheory.ArcPts.exp_eq_of_matching_markings E H D l Xo σ g ty Fu i P P' gm L rfl hP hP' hiso hM hA' hL
end GlobalTheory.CuspFrom

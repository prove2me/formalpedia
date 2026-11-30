-- Prove2me | solution 1 for GlobalTheory.ChartCompare.isChart_iff_isChartG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:15:08.694339+00:00
-- url     : https://prove2.me/submissions/855b5cf0-8250-4fb9-9445-1453a3dedd45

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_26.hex_9d.Thm_GlobalTheory_ChartCompare_dif_bijective_of_param
import Theorems.hex_76.hex_a3.Thm_GlobalTheory_ChartCompare_param_of_dif_bijective
import Theorems.hex_99.hex_32.Thm_GlobalTheory_ChartCompare_zero_iff
import Theorems.hex_b8.hex_d0.Thm_GlobalTheory_ChartCompare_trunc_iff
import Theorems.hex_88.hex_1b.Thm_GlobalTheory_ChartCompare_law_iff
import Theorems.hex_5c.hex_a9.Thm_GlobalTheory_ChartCompare_end_iff
import Theorems.hex_9f.hex_27.Thm_GlobalTheory_ChartCompare_tan_iff
import Theorems.hex_ac.hex_0a.Thm_GlobalTheory_ChartCompare_basis_iff
import Theorems.hex_50.hex_04.Thm_P2M_GlobalTheory_ChartCompare_basis_iff__63efddd5cf09
import Theorems.hex_1e.hex_3e.Thm_GlobalTheory_ChartCompare_tanBasis_iff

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
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ} {κ : Type} [Fintype κ]
variable (j : JetPts t.G x0 d)
namespace GlobalTheory.ChartCompare
theorem _root_.solution (F : Fin d → Germ.PS S 2 d) (A : 𝓞 E → Germ.Pt S 1 d)
    (tg : κ → (Sp (DualNumber S) ⟶ t.G.left)) (c : κ → Fin d → S) :
    IndefiniteRowSideFullHecke.JetChartLaws.IsChart t x0 j F A tg c ↔
      IsChartG t x0 d F A tg c (famEquiv x0 t.G d j) ∧ IsTanBasisG t x0 tg ∧
        (∀ i, MvPowerSeries.constantCoeff (F i) = 0) ∧ ∀ a i, MvPowerSeries.constantCoeff (A a i) = 0 := by
  constructor
  · rintro ⟨hP, hF, hA, hT, hc⟩
    have hc' := (basis_iff c).1 hc
    exact ⟨⟨fun m => (zero_iff t x0 j m).2 (hP.2.1 m), fun m => (trunc_iff t x0 j m).2 (hP.1 m),
      ((law_iff t x0 j F).1 hF).2, fun m a => ((end_iff t x0 j _ _).1 (hA a)).2 m,
      fun ℓ => (tan_iff t x0 j (hP.2.1 1) _ _).1 (hT ℓ), (basis_iff' c).2 hc'⟩,
      (tanBasis_iff t x0 j (hP.2.1 1) tg c hT hc').2 (dif_bijective_of_param hP), hF.1, fun a => (hA a).1⟩
  · rintro ⟨h, hb, hF, hA⟩
    have h0 := fun m => (zero_iff t x0 j m).1 (h.zero m)
    have hT := fun ℓ => (tan_iff t x0 j (h0 1) _ _).2 (h.tan ℓ)
    have hc' := (basis_iff' c).1 h.basis
    exact ⟨param_of_dif_bijective t.semi.smooth (fun m => (trunc_iff t x0 j m).1 (h.trunc m)) h0
      ((tanBasis_iff t x0 j (h0 1) tg c hT hc').1 hb), (law_iff t x0 j F).2 ⟨hF, h.law⟩,
      fun a => (end_iff t x0 j _ _).2 ⟨hA a, fun m => h.act m a⟩, hT, (basis_iff c).2 hc'⟩
end GlobalTheory.ChartCompare

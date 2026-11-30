-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.P_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:45.408306+00:00
-- url     : https://prove2.me/submissions/75057829-5a9b-4811-88ba-bc3eb48fc696

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Theorems.hex_98.hex_de.Thm_PositivityTheory_Xgf_OntoKer_ty_eq_of_rt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {P : D.La →+ (Fin g → ℂ)}
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution (hP : IsPeriod D ty P) {b : Bool} (a : PureType.lat hP (sgnRt H b)) (α : OK H) :
    P ((α : 𝓞 E) • (a : D.La)) = kap ty H b α • P a := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, hP.1]
  by_cases hi : ty i (H.rt : E) = sgnRt H b
  · have hex : ∃ i, ty i (H.rt : E) = sgnRt H b := ⟨i, hi⟩
    rw [kap, dif_pos hex, ty_eq_of_rt (hi.trans hex.choose_spec.symm) α]
  · have h0 : P (a : D.La) i = 0 := a.2 i hi
    rw [h0, mul_zero, mul_zero]
end PositivityTheory.Xgf.OntoKer

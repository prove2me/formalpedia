-- Prove2me | solution 1 for GlobalTheory.MumfordChart.admissibleBase_chartRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:44:51.403036+00:00
-- url     : https://prove2.me/submissions/ffc62089-5550-4b6f-8548-a5fe66548473

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_62.hex_43.Thm_GlobalTheory_CohenStructure_isAdicComplete_mvPowerSeries
import Theorems.hex_c7.hex_62.Thm_GlobalTheory_CohenStructure_isAdicComplete_of_ringEquiv
import Theorems.hex_25.hex_0b.Thm_GlobalTheory_CohenStructure_isIntegrallyClosed_mvPowerSeries
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.MumfordChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.MumfordChart
theorem _root_.solution (k : Type) [Field k] (m d : ℕ) :
    AdmBase (ChartRing k m d) (maximalIdeal (ChartRing k m d)) := by
  let e : MvPowerSeries (Fin (m + d)) k ≃+* ChartRing k m d :=
    (MvPowerSeries.renameEquiv k finSumFinEquiv.symm).toRingEquiv
  have h₁ := GlobalTheory.CohenStructure.isIntegrallyClosed_mvPowerSeries k (m + d)
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [maximalIdeal_eq_bot]; infer_instance
  have h₂ := GlobalTheory.CohenStructure.isAdicComplete_mvPowerSeries k (m + d)
  exact ⟨isNoetherianRing_of_ringEquiv _ e, inferInstance, IsIntegrallyClosed.of_equiv e,
    GlobalTheory.CohenStructure.isAdicComplete_of_ringEquiv e⟩
end GlobalTheory.MumfordChart

-- Prove2me | solution 1 for GlobalTheory.MumfordChart.hasChart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:21:47.920877+00:00
-- url     : https://prove2.me/submissions/962f9027-9e1d-4799-a756-d5c800fbb4cf

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Theorems.hex_4d.hex_e8.Thm_GlobalTheory_MumfordChart_admissibleBase_chartRing
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_FlatTors_torsionIso_holds
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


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
theorem _root_.solution (Z : Model Xo c β) (x : gen Z) : HasChart Z x ↔ HasToricChart Z x := by
  constructor
  · rintro ⟨k, _, m, d, ξ, t, P, γ, hx, h₁, h₂, h₃, h₄, h₅, h₆⟩
    have : CharZero (ChartRing k m d) :=
      (Spec.preimage (ξ ≫ genStr Z)).hom.charZero_iff (RingHom.injective _) |>.1 inferInstance
    exact ⟨k, _, m, d, ξ, t, P, γ, hx, h₁, h₂, h₃, h₄,
      GlobalTheory.FlatTors.torsionIso_holds E H _ _ (admissibleBase_chartRing k m d) t P, h₅, h₆⟩
  · rintro ⟨k, _, m, d, ξ, t, P, γ, hx, h₁, h₂, h₃, h₄, -, h₅, h₆⟩
    exact ⟨k, _, m, d, ξ, t, P, γ, hx, h₁, h₂, h₃, h₄, h₅, h₆⟩
end GlobalTheory.MumfordChart

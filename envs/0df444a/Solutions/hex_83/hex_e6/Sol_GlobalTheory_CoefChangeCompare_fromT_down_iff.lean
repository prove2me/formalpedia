-- Prove2me | solution 1 for GlobalTheory.CoefChangeCompare.fromT_down_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:51:40.115111+00:00
-- url     : https://prove2.me/submissions/0bb1cf26-5999-4cc9-95a6-c7059e509c15

import Mathlib
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_13.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ComplexResidueRing
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_0d.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_FrameRingGlRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Theorems.hex_f3.hex_3b.Thm_GlobalTheory_CoefChangeCompare_exists_testRing_ext
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_62.hex_25.Thm_GlobalTheory_CoefChangeCompare_fromT_down_test
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.CoefChangeCompare
open Formalism.L2.Pj Formalism.L2.PjFree NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.ComplexResidueRing TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l}
variable (hle : c.F ≤ c'.F)
namespace GlobalTheory.CoefChangeCompare
theorem _root_.solution (hBC : HasBC Xo c) {S : Type} [CommRing S] [Algebra c'.F S] (y : FrPt Xo c' S) :
    FromT (ptDown hle y) ↔ FromT y := by
  constructor
  · rintro ⟨p, φ, y₀, h⟩
    letI := (incl hle).toAlgebra
    obtain ⟨q, α, hα, hu, -⟩ := exists_testRing_ext (K' := c'.F) p
    obtain ⟨β, hβ⟩ := hu S φ.toRingHom φ.commutes
    let α' : p.R →ₐ[c.F] Res hle q.R := { α with commutes' := hα }
    obtain ⟨z, hz⟩ := hBC _ _ α' y₀
    exact ⟨q, β, ptUp hle z, map_cancel hBC (β := resHom hle β) (AlgHom.ext hβ) hz h⟩
  · rintro ⟨q, φ, y₀, h⟩
    obtain ⟨p, ψ, z, hz⟩ := fromT_down_test hle hBC q y₀
    exact ⟨p, _, z, map_trans ψ (resHom hle φ) hz h⟩
end GlobalTheory.CoefChangeCompare

-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.IsLTEndo_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:07:23.057485+00:00
-- url     : https://prove2.me/submissions/49b0e023-37a8-42dc-89de-2c90709fabe7

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_a0.hex_3e.Thm_GlobalTheory_PZ_LTModel_two_le_resCard
import Theorems.hex_26.hex_42.Thm_GlobalTheory_PZ_LTModel_lubinTateSeries_eq_of_coeff_one_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution {K : FinExt l} {π a : ↥(OL K)} (hπ : Irreducible π) {φ ψ : PowerSeries ↥(OL K)}
    (h : IsLTEndo K π a φ) (h' : IsLTEndo K π a ψ) : φ = ψ :=
  lubinTateSeries_eq_of_coeff_one_eq hπ (two_le_resCard K) h.1 h'.1 (h.2.1.trans h'.2.1.symm) h.2.2 h'.2.2
end GlobalTheory.PZ.LTModel

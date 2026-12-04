-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:22.49648+00:00
-- url     : https://prove2.me/submissions/6f115030-f834-4a29-8adb-89fbb48c85a3

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_79.hex_04.Thm_GlobalTheory_PZ_LTModel_bij
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution : Irreducible (2 : ↥(OL Kb)) := by
  have h := (MulEquiv.irreducible_iff (x := ((2 : ℕ) : ℤ_[2]))
    (RingEquiv.ofBijective (algebraMap ℤ_[2] ↥(OL Kb)) bij).toMulEquiv).2 (PadicInt.irreducible_p (p := 2))
  have e : (RingEquiv.ofBijective (algebraMap ℤ_[2] ↥(OL Kb)) bij).toMulEquiv ((2 : ℕ) : ℤ_[2]) = 2 :=
    map_natCast (algebraMap ℤ_[2] ↥(OL Kb)) 2
  rwa [e] at h
end GlobalTheory.PZ.LTModel

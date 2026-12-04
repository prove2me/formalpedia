-- Prove2me | solution 1 for GlobalTheory.Cyc.act_mem_EurT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:16:06.484882+00:00
-- url     : https://prove2.me/submissions/21abca28-4b5a-49f4-b657-4db8d6afc9c3

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_d2.hex_be.Thm_GlobalTheory_Cyc_map_mem_Eur
import Theorems.hex_29.hex_e9.Thm_GlobalTheory_Cyc_map_mem_EurT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
variable {P : LocPrime l} {AI : LocAinf l P} {K LL : FinExt l}
  {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)}
namespace GlobalTheory.Cyc
theorem _root_.solution (g : ↥(GK K)) (hg : ∀ x ∈ E0 io, AI.actWCbHom (g : GQ l) x ∈ E0 io) {z : TW (RW LL) T}
    (hz : z ∈ EurT LL io T) : TWact (AI.gRW LL (g : GQ l)) T g z ∈ EurT LL io T :=
  map_mem_EurT (T' := T) (AI.actWCbHom (g : GQ l)).toAlgHom
    (fun _ hx => map_mem_Eur (AI.actWCbHom (g : GQ l)).toAlgHom hg hx) (T.actT g) hz
end GlobalTheory.Cyc

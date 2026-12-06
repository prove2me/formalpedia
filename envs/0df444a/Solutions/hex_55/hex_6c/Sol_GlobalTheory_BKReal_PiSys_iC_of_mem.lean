-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.iC_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:03:41.656573+00:00
-- url     : https://prove2.me/submissions/863fb92d-8bd3-47ce-b727-f6d6714282a3

import Mathlib
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
import Theorems.hex_9f.hex_b2.Thm_GlobalTheory_BKReal_PiSys_iS_of_mem
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
open GlobalTheory.BKReal.PiSys
variable {e : ℕ} [NeZero e] (O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (ϖ : PiSys l e)
variable {O}
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution (f : ZMod a → A O K) :
    ϖ.iC t K (fun τ => ⟨f τ, A_le_S l e (f τ).2⟩) = toOCr l O (ϖ.iTot t K f) :=
  (map_glue (toOCr l O).toRingHom 0 (fun τ => by rw [add_zero]; rfl) fun τ => by
    rw [sub_zero]; exact (ϖ.iS_of_mem O K _ _).symm).symm
end GlobalTheory.BKReal.PiSys

-- Prove2me | solution 1 for GlobalTheory.BKReal.toW_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:34.027984+00:00
-- url     : https://prove2.me/submissions/f23aebe4-7607-477d-82ea-ae10f4a0c985

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrisToODToOCr
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Theorems.hex_65.hex_e9.Thm_GlobalTheory_BKReal_toW_of_mx
import Theorems.hex_98.hex_39.Thm_GlobalTheory_BKReal_PiSys_iTot_frob
import Theorems.hex_05.hex_9f.Thm_GlobalTheory_BKReal_frobOW_inclO
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot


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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable (P : PhiMod O K l e a ι)
namespace GlobalTheory.BKReal
theorem _root_.solution {v : Vec K a ι} (hv : v ∈ P.M) :
    toW t ϖ P ⟨P.phi v, mem_ME_of_mem_L (P.phi_mem_L hv)⟩ = phiW t ϖ P (toW t ϖ P ⟨v, mem_ME_of_mem_M hv⟩) := by
  rw [toW_of_mx t ϖ P _ (fun j => frobAc l fun τ => ⟨v τ j, mem_tot.1 hv τ j⟩) fun τ => rfl, phiW_apply]
  congr 1
  ext1 j
  rw [PiSys.iTot_frob, ← frobOW_inclO, ← ϖ.iW_of_mem t K]
  rfl
end GlobalTheory.BKReal

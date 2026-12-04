-- Prove2me | solution 1 for GlobalTheory.BKReal.realises_unitPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:21:25.105079+00:00
-- url     : https://prove2.me/submissions/d56fdd37-a138-4596-8492-ac55b0b1a805

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
import Theorems.hex_88.hex_17.Thm_GlobalTheory_BKReal_unitPowMap_frob
import Theorems.hex_20.hex_2a.Thm_GlobalTheory_BKReal_unitPowMap_gal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.Prism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.BKReal
theorem _root_.solution (F : FinExt l) {T J : Type} [AddCommGroup T] [Module ℤ_[l] T] [Fintype J]
    [DecidableEq J] (β : Module.Basis J ℤ_[l] T) (ρ : ↥(GK F) → (T →ₗ[ℤ_[l]] T)) (hρ : ∀ g x, ρ g x = x) :
    Realises F (unitPow l ↥(OL F) J) (ainfObj F) (ainfId F) T ρ (unitPowMap F β) where
  ainf := isAinf_ainfObj F
  bc := SemiBC.comp_equiv (semiBC_piMap ((inclW l).comp (ainfId F).toRingHom) J) _
  j_φ d hd x m k h := unitPowMap_frob F β d.1 hd x m k h
  j_act g x := unitPowMap_gal F β g (ρ g) (hρ g) x
end GlobalTheory.BKReal

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.mem_B_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:38.311465+00:00
-- url     : https://prove2.me/submissions/29fd4c88-fe4d-4f1d-8ad3-2772db001c96

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_f4.hex_77.Thm_GlobalTheory_CompanionTheory_ReesUp_ext_comp
import Theorems.hex_f1.hex_2b.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesUp
theorem _root_.solution (j : ℕ) (a : Cn Φ.rees j) :
    a ∈ (cx Φ.rees).B j ↔ ∀ r, comp Φ r a ∈ (cx (Φ.S r).fn).B j := by
  cases j with
  | zero =>
    constructor
    · intro h r
      have h0 : a = 0 := h
      rw [h0]
      exact Submodule.zero_mem _
    · intro h
      have : a = 0 := ext_comp Φ fun r => h r
      rw [this]
      exact Submodule.zero_mem _
  | succ j =>
    constructor
    · rintro ⟨b, rfl⟩ r
      exact ⟨comp Φ r b, (comp_d Φ r j b).symm⟩
    · intro h
      have h' : ∀ r, ∃ b, d (Φ.S r).fn j b = comp Φ r a := h
      choose b hb using h'
      exact ⟨asm Φ b, ext_comp Φ fun r => by
        change comp Φ r (d Φ.rees j (asm Φ b)) = _
        rw [comp_d]
        exact hb r⟩
end GlobalTheory.CompanionTheory.ReesUp

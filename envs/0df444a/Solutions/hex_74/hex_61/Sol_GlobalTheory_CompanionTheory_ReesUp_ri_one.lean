-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.ri_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:26:46.321565+00:00
-- url     : https://prove2.me/submissions/863b0e5a-d4d1-415c-a953-a73ede7cce9f

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_31.hex_38.Thm_GlobalTheory_CompanionTheory_ReesUp_d_eq_zero_iff
import Theorems.hex_83.hex_d5.Thm_GlobalTheory_CompanionTheory_ReesUp_mem_B_iff
import Theorems.hex_34.hex_bb.Thm_GlobalTheory_CompanionTheory_ReesUp_inj_iff
import Theorems.hex_bf.hex_f4.Thm_GlobalTheory_CompanionTheory_ReesUp_surj_iff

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
theorem _root_.solution (G : C' ⥤ C) (n : ℕ) (h : ∀ r, RI 1 n (Φ.S r).fn G) : RI 1 n Φ.rees G := by
  intro j hj
  refine ⟨(inj_iff _ _ _).2 fun a ha hb => ?_, (surj_iff _ _ _).2 fun b hb => ?_⟩
  · refine (mem_B_iff Φ j a).2 fun r => ?_
    exact (inj_iff _ _ _).1 (h r j hj).1 _ ((d_eq_zero_iff Φ j a).1 ha r)
      ((mem_B_iff (Φ.comap G) j _).1 hb r)
  · have hb' := (d_eq_zero_iff (Φ.comap G) j b).1 hb
    have := fun r => (surj_iff _ G j).1 (h r j hj).2 _ (hb' r)
    choose a ha hm using this
    exact ⟨asm Φ a, (d_eq_zero_iff Φ j _).2 ha, (mem_B_iff (Φ.comap G) j _).2 fun r => hm r⟩
end GlobalTheory.CompanionTheory.ReesUp

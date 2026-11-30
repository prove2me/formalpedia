-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeRepExact.exists_of_mem_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:11:07.419237+00:00
-- url     : https://prove2.me/submissions/c7ad070f-45ba-4bcf-97af-55349814809b

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_a8.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCochainExtendOfSurjective
import Theorems.hex_02.hex_6c.Thm_GlobalTheory_CompanionTheory_ConeRepExact_Rp_sub
import Theorems.hex_aa.hex_65.Thm_GlobalTheory_CompanionTheory_ConeRepExact_Rp_mem
import Theorems.hex_0e.hex_e1.Thm_GlobalTheory_CompanionTheory_ConeRepExact_Rp_zero
import Theorems.hex_a9.hex_f2.Thm_GlobalTheory_CompanionTheory_ConeRepExact_exists_lift
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRepExact
universe v u
variable {R : Type} [CommRing R] {D : Type u} [Category.{v} D] {A : D ⥤ CommAlgCat.{0} R} (a b : IdF A)
variable {a b}
namespace GlobalTheory.CompanionTheory.ConeRepExact
theorem _root_.solution {n : ℕ} {w : CH.Cn (sq a b) n} {z : CH.Cn (CH.modF A) n} (hr : Rp a b w z)
    (hw : w ∈ (CH.cx (sq a b)).B n) : ∃ e : CH.Cn (CH.modF A) n, (∀ s, e s ∈ b.S _) ∧ CH.d _ n z = CH.d _ n e := by
  cases n with
  | zero =>
    have h0 : w = 0 := hw
    subst h0
    exact ⟨z, hr.mem, rfl⟩
  | succ n =>
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨g, -, hg⟩ := exists_lift t
    have h0 : Rp a b 0 (z - CH.d _ n g) := by
      have := hr.sub hg.d
      rwa [sub_self] at this
    refine ⟨_, h0.mem, ?_⟩
    rw [map_sub, CH.d_d, sub_zero]
end GlobalTheory.CompanionTheory.ConeRepExact

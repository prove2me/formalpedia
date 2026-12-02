-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueLim.cup_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:43:33.768489+00:00
-- url     : https://prove2.me/submissions/bd225dfa-6113-4205-8a0c-945fb2ea87b4

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueLim
variable {R : Type} [CommRing R] {Γ : Type} (S : ℕ → Sys.{1} R) {σ : Γ → R →+* R} (act : ∀ j g, Sys.Hom (S j) (S j) (σ g))
variable (one : ∀ n, (S 0).M n) (cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n)
namespace CrystallineSemistableComparison.GlueLim
theorem _root_.solution (hr : ∀ n i j x y, (S (i + j)).r n (cup (n + 1) i j x y) = cup n i j ((S i).r n x) ((S j).r n y))
    {i j : ℕ} (x : (limAlg S act one cup).N i) (y : (limAlg S act one cup).N j) : ∃ z, (limAlg S act one cup).cup x y z :=
  ⟨(⟨fun n => cup n i j ((show (S i).lim from x).1 n) ((show (S j).lim from y).1 n), fun n =>
    (hr n i j _ _).trans (by rw [(show (S i).lim from x).2 n, (show (S j).lim from y).2 n])⟩ : (S (i + j)).lim), fun _ => rfl⟩
end CrystallineSemistableComparison.GlueLim

-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueLim.cup_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:42:50.415272+00:00
-- url     : https://prove2.me/submissions/380b07bb-cc0f-41b6-b465-5abea6f1836c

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
theorem _root_.solution (hb : ∀ n i j, ∃ b : (S i).M n →ₗ[R] (S j).M n →ₗ[R] (S (i + j)).M n, ∀ x y, b x y = cup n i j x y)
    {i j : ℕ} (c c' : R) (x : (limAlg S act one cup).N i) (y : (limAlg S act one cup).N j)
    (z : (limAlg S act one cup).N (i + j)) (hz : (limAlg S act one cup).cup x y z) :
    (limAlg S act one cup).cup (c • x) (c' • y) ((c * c') • z) := fun n =>
  Exists.elim (hb n i j) fun b hb => by
    have h : (show (S (i + j)).lim from z).1 n = cup n i j ((show (S i).lim from x).1 n) ((show (S j).lim from y).1 n) := hz n
    change (c * c') • (show (S (i + j)).lim from z).1 n =
      cup n i j (c • (show (S i).lim from x).1 n) (c' • (show (S j).lim from y).1 n)
    rw [h, ← hb, ← hb, LinearMap.map_smul₂, map_smul, smul_smul]
end CrystallineSemistableComparison.GlueLim

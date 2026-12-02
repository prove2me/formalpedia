-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueBL.lim_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:44:14.959201+00:00
-- url     : https://prove2.me/submissions/49ab34f2-62d7-4739-917e-99517d9abd95

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_06.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_LimSurjFil
import Theorems.hex_b0.hex_87.Thm_CrystallineSemistableComparison_P_lim_upTo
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
open CrystallineSemistableComparison.GlueBL
variable {R : Type} [CommRing R]
variable {Γ Γ' : Type} {S S' : ℕ → Sys.{1} R} {σ : Γ → R →+* R} {σ' : Γ' → R →+* R}
  {act : ∀ j g, Sys.Hom (S j) (S j) (σ g)} {act' : ∀ j g, Sys.Hom (S' j) (S' j) (σ' g)}
  {one : ∀ n, (S 0).M n} {one' : ∀ n, (S' 0).M n}
  {cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n} {cup' : ∀ n i j, (S' i).M n → (S' j).M n → (S' (i + j)).M n}
variable {A B : Sys.{1} R}
namespace CrystallineSemistableComparison.GlueBL
theorem _root_.solution (φ : Sys.Hom A B (RingHom.id R)) (a u t : R) (N : ℕ) (ht : t = a * u) (h : ∀ n, UpTo (a ^ N) (φ.f n))
    (x : A.lim) (hx : φ.lim x = 0) : t ^ (2 * N) • x = 0 := by
  have h0 : (a ^ N) ^ 2 • x = 0 := (P.lim_upTo φ (a ^ N) h).1 x hx
  have e : t ^ (2 * N) = u ^ (2 * N) * (a ^ N) ^ 2 := by rw [ht]; ring
  rw [e, mul_smul, h0, smul_zero]
end CrystallineSemistableComparison.GlueBL

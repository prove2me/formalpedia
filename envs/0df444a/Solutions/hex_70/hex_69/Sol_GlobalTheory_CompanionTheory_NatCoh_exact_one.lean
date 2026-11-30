-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.exact_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:52:52.218474+00:00
-- url     : https://prove2.me/submissions/c43cdefa-a18d-42e5-8fb0-11356b892ff1

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_CompanionTheory_NatCoh_E_surj
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_CompanionTheory_NatCoh_gp_zero
import Theorems.hex_0d.hex_ab.Thm_GlobalTheory_CompanionTheory_NatCoh_gp_add
import Theorems.hex_bd.hex_74.Thm_GlobalTheory_CompanionTheory_NatCoh_d_eq
import Theorems.hex_00.hex_25.Thm_GlobalTheory_CompanionTheory_NatCoh_rel
import Theorems.hex_a5.hex_59.Thm_GlobalTheory_CompanionTheory_NatCoh_cochain_degree_zero_subsingleton
import Theorems.hex_83.hex_3f.Thm_GlobalTheory_CompanionTheory_NatCoh_dp0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution (σ : R) (hS : SurjUpTo σ (gp N 1 - LinearMap.id)) (y : Ch 1 → Vv N)
    (hy : d N 1 (y : Cn N 1) = 0) :
    ∃ x : Ch 0 → Vv N, ∀ t : Ch 1, (d N 0 (x : Cn N 0) t : Vv N) = σ • y t := by
  have hr : ∀ a b, y (E b m0) - y (E (a + b) m0) + gp N b (y (E a m0)) = 0 := by
    intro a b
    have h := rel N (p := 0) y hy a b m0
    rw [dp0] at h
    simpa [sub_eq_add_neg] using h
  have y0 : y (E 0 m0) = 0 := by simpa [gp_zero] using hr 0 0
  obtain ⟨x, hx⟩ := hS (y (E 1 m0))
  have hx' : gp N 1 x - x = σ • y (E 1 m0) := by simpa using hx
  have key : ∀ a, gp N a x - x = σ • y (E a m0) := by
    intro a
    induction a with
    | zero => rw [gp_zero, sub_self, y0, smul_zero]
    | succ a ih =>
      have h := hr a 1
      have e1 : y (E (a + 1) m0) = y (E 1 m0) + gp N 1 (y (E a m0)) := by
        linear_combination (norm := module) (-1 : ℤ) • h
      rw [e1, smul_add, ← map_smul, ← ih, gp_add, map_sub, ← hx']
      abel
  refine ⟨fun _ => -x, fun t => ?_⟩
  have e2 : E (len t) m0 = t := by
    have := E_surj t
    rwa [cochain_degree_zero_subsingleton (face _ t) m0] at this
  have h3 := key (len t)
  rw [e2] at h3
  rw [d_eq, dp0, ← h3]
  simp
  abel
end GlobalTheory.CompanionTheory.NatCoh

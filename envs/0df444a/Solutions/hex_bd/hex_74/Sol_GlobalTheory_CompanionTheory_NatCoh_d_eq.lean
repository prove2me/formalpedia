-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.d_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:42.265248+00:00
-- url     : https://prove2.me/submissions/1e02e6f4-cb11-483c-adad-b2a9181dc081

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_CompanionTheory_NatCoh_map_eq_gp
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_CompanionTheory_NatCoh_gp_zero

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
theorem _root_.solution {n : ℕ} (f : Ch n → Vv N) (s : Ch (n + 1)) :
    (d N n (f : Cn N n) s : Vv N) = dp N f s + (-1 : ℤ) ^ (n + 1) • gp N (len s) (f (face (Fin.last (n + 1)) s)) := by
  change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (N.map (toLast i s)).hom (f (face i s)) = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : val (toLast i.castSucc s) = 0 := by
      have hl : i.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
        have := i.2
        ext; simp [Fin.succAbove, Fin.lt_def]
        rw [if_neg (by omega)]; simp
      have key : ∀ (x : Fin (n + 2)) (hx : x ≤ Fin.last (n + 1)), x = Fin.last (n + 1) → val (s.map (homOfLE hx)) = 0 := by
        intro x hx e
        subst e
        have : homOfLE hx = 𝟙 _ := Subsingleton.elim _ _
        rw [this, s.map_id]; rfl
      exact key _ _ hl
    rw [map_eq_gp, h, gp_zero]
    simp
end GlobalTheory.CompanionTheory.NatCoh

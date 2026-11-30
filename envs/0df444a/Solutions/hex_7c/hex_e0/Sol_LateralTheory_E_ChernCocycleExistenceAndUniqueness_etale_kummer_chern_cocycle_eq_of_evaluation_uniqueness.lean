-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleExistenceAndUniqueness.etale_kummer_chern_cocycle_eq_of_evaluation_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:28.481931+00:00
-- url     : https://prove2.me/submissions/93b65017-2192-4a7c-96a9-34e822e18b12

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
import Theorems.hex_a5.hex_e4.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_cochain_ext_ev
import Theorems.hex_7d.hex_09.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_res_isZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleExistenceAndUniqueness
open LateralTheory.E.CupProductRingLaws
namespace LateralTheory.E.ChernCocycleExistenceAndUniqueness
theorem _root_.solution (hU : EtaleKummerChernCocycleEvaluationsUnique) (q : ℕ) [NeZero q] {E : Spc} (L : E ⟶ ofCat (glCat 1)) (hq : Inv q E)
    (γ γ' : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2) (h : IsEtaleFirstChernClassCocycle q L γ) (h' : IsEtaleFirstChernClassCocycle q L γ') :
    γ = γ' := by
  obtain ⟨h1, h2⟩ := hU q L hq γ γ' h h'
  apply Subtype.ext
  apply cochain_ext_ev
  intro p s hs U x
  rcases p with _ | _ | _ | p
  · obtain rfl : s = 2 := by omega
    rw [h.1 U x, h'.1 U x]
  · obtain rfl : s = 1 := by omega
    exact h1 U x
  · obtain rfl : s = 0 := by omega
    exact h2 U x
  · unfold ev
    rw [(res_isZero (tw q 1) s (by omega)).eq_of_tgt ((chainsXIso _ E _).inv ≫ γ.1.v _ _ hs)
      ((chainsXIso _ E _).inv ≫ γ'.1.v _ _ hs)]
end LateralTheory.E.ChernCocycleExistenceAndUniqueness

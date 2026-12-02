-- Prove2me | solution 1 for LateralTheory.E.ChainsDiscCoprodPf.degColimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:55.529168+00:00
-- url     : https://prove2.me/submissions/6953b010-3422-4b12-81a2-96a61d21c349

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_e8.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_ChainsDiscCoprodPf
import Theorems.hex_a1.hex_be.Thm_LateralTheory_E_ChainsDiscCoprodPf_chains_disc_f
import Theorems.hex_0e.hex_a9.Thm_LateralTheory_E_ChainsDiscCoprodPf_isZero_chains_X
import Theorems.hex_f5.hex_7b.Thm_LateralTheory_E_ChainsDiscCoprodPf_cofan_of_isos
import Theorems.hex_c6.hex_29.Thm_LateralTheory_E_ChainsDiscCoprodPf_cofan_of_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChainsDiscCoprodPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.ChainsDiscCoprodPf
theorem _root_.solution {ι : Type} (P : ι → PSh) (Q : PSh) (p : ∀ j, P j ⟶ Q)
    (hc : IsColimit (Cofan.mk ((free R).obj Q) fun j => (free R).map (p j))) (i : ℤ) :
    Nonempty (IsColimit ((HomologicalComplex.eval _ _ i).mapCocone
      (Cofan.mk ((chains R).obj (disc.obj Q)) fun j => (chains R).map (disc.map (p j))))) := by
  rw [(isColimitMapCoconeCofanMkEquiv _ _ _).nonempty_congr]
  by_cases h : 0 < i
  · have h' : ∀ n : ℕ, -(n : ℤ) ≠ i := fun n => by omega
    exact cofan_of_zero (fun j => isZero_chains_X R _ i h') (isZero_chains_X R _ i h') _
  · have hi : i = -(((-i).toNat : ℕ) : ℤ) := by omega
    rw [hi]
    generalize (-i).toNat = n
    exact cofan_of_isos (fun j => chainsXIso R (disc.obj (P j)) n) (chainsXIso R (disc.obj Q) n)
      (fun j => (free R).map (p j)) _ (fun j => chains_disc_f R (p j) n) hc
end LateralTheory.E.ChainsDiscCoprodPf

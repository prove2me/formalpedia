-- Prove2me | solution 1 for LateralTheory.E.LeafNatCupPf.isAW_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:22.697663+00:00
-- url     : https://prove2.me/submissions/8832e141-1fd7-41ac-a36a-4ddcf0a71b0a

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_63.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatCupPf
import Theorems.hex_3e.hex_94.Thm_LateralTheory_E_LeafNatCupPf_ev_pull
import Theorems.hex_f8.hex_7b.Thm_LateralTheory_E_LeafNatCupPf_sub_pull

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatCupPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafNatCupPf
theorem _root_.solution {I J K : Cx R} (μ : Pair I J K) {E E' : Spc} (f : E ⟶ E') {n m k : ℤ} (hk : n + m = k)
    (α : Cochain ((chains R).obj E') I n) (β : Cochain ((chains R).obj E') J m) (γ : Cochain ((chains R).obj E') K k)
    (hγ : μ.IsAW hk α β γ) :
    μ.IsAW hk ((Cochain.ofHom ((chains R).map f)).comp α (zero_add n))
      ((Cochain.ofHom ((chains R).map f)).comp β (zero_add m))
      ((Cochain.ofHom ((chains R).map f)).comp γ (zero_add k)) := by
  intro N w h U x
  rw [ev_pull, hγ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ev_pull, ev_pull, sub_pull, sub_pull]
end LateralTheory.E.LeafNatCupPf

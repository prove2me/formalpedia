-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.GenEq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:12:30.728582+00:00
-- url     : https://prove2.me/submissions/6437995a-aae3-485e-a08f-8c9e18761364

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Theorems.hex_7e.hex_bd.Thm_LateralTheory_E_AugBijPf_Sep_holds
import Theorems.hex_53.hex_bd.Thm_LateralTheory_E_AugBijPf_twGen_res
import Theorems.hex_dd.hex_4c.Thm_LateralTheory_E_AugBijPf_twGen_eq_of_pow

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
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution (hZ : ZarPow) : GenEq := by
  intro q U ξ ζ
  choose O a hu ha using hZ q U ξ ζ
  refine Sep_holds (ZMod q) (tw q 0) U U (fun u => (O u : Scheme.{0})) (fun u => (O u).ι) (fun u => inferInstance) ?_ _ _ ?_
  · intro t
    have ht : t ∈ Set.range (O t).ι.base := by rw [Scheme.Opens.range_ι]; exact hu t
    obtain ⟨v, hv⟩ := ht
    exact ⟨t, v, hv⟩
  · intro u
    rw [twGen_res, twGen_res]
    exact twGen_eq_of_pow _ _ (a u) (ha u)
end LateralTheory.E.AugBijPf

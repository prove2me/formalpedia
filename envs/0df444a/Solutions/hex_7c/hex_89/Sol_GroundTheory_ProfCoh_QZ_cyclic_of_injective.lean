-- Prove2me | solution 1 for GroundTheory.ProfCoh.QZ.cyclic_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:45.434579+00:00
-- url     : https://prove2.me/submissions/b313e9d6-14e7-401d-a481-c424f759c86c

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_c4.hex_18.Thm_GroundTheory_ProfCoh_QZ_addOrderOf_mk_one_div
import Theorems.hex_2d.hex_e9.Thm_GroundTheory_ProfCoh_QZ_exists_eq_nsmul_mk_one_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
open GroundTheory.ProfCoh.QZ
namespace GroundTheory.ProfCoh.QZ
theorem _root_.solution {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (Φ : X →+ Y)
    (hΦ : Function.Injective Φ) (inv : Y →+ QZ) (hinv : Function.Injective inv) {n : ℕ}
    (hn : 0 < n) (hker : ∀ x, n • inv (Φ x) = 0) (e : X) (he : inv (Φ e) = mk (1 / n)) :
    addOrderOf e = n ∧ ∀ x, ∃ m : ℤ, x = m • e := by
  have hι : Function.Injective (inv.comp Φ) := hinv.comp hΦ
  refine ⟨?_, fun x => ?_⟩
  · rw [← addOrderOf_injective (inv.comp Φ) hι e, AddMonoidHom.comp_apply, he,
      addOrderOf_mk_one_div hn]
  · obtain ⟨m, hm⟩ := exists_eq_nsmul_mk_one_div hn (hker x)
    refine ⟨m, hι ?_⟩
    rw [map_zsmul, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, he, hm, natCast_zsmul]
end GroundTheory.ProfCoh.QZ

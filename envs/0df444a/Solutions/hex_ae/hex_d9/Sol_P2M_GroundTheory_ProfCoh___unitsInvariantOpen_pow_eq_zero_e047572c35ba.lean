-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___unitsInvariantOpen_pow_eq_zero_e047572c35ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:18:12.621582+00:00
-- url     : https://prove2.me/submissions/adbfe28c-cbe0-48b4-8920-0b8f767e54db

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_5e.hex_65.Thm_GroundTheory_ProfCoh_unitsInvariantOpen_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K))
    (b : (fixedField W)ˣ) :
    (δ (kummerSeqOpen_shortExact (Ksep := Ksep) hn W) 0 1 rfl).hom
      ((H0Iso _).inv.hom (unitsInvariantOpen W (b ^ n))) = 0 := by
  refine (δ_H0Iso_inv_eq_zero_iff (kummerSeqOpen_shortExact (Ksep := Ksep) hn W) _).2
    ⟨unitsInvariantOpen W b, Subtype.ext ?_⟩
  rw [unitsInvariantOpen_pow]
  exact kummerSeqOpen_g_hom_apply n W _
end GroundTheory.ProfCoh

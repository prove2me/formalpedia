-- Prove2me | solution 1 for GlobalTheory.RingChain.MapDown.mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:32:02.858946+00:00
-- url     : https://prove2.me/submissions/b24ad374-b139-484c-962b-db0c0e99c666

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
import Theorems.hex_b2.hex_9e.Thm_GlobalTheory_RingChain_MapDown_mem_baseOf
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MapDown
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {h : ℕ}
namespace GlobalTheory.RingChain.MapDown
theorem _root_.solution {P : Submodule A (Fin h → A)} (π : A) (x y : P) :
    (Submodule.Quotient.mk x : Qt P (baseOf π h)) = Submodule.Quotient.mk y ↔ ∀ i, π ∣ x.1 i - y.1 i := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, mem_baseOf]; rfl
end GlobalTheory.RingChain.MapDown

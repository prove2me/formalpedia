-- Prove2me | solution 1 for Formalism.L2.G.Cmp.rat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:01.204699+00:00
-- url     : https://prove2.me/submissions/995d3a85-e319-4b71-8980-031c7e26f81f

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Theorems.hex_d6.hex_15.Thm_Formalism_L2_G_Cmp_exists_retr
import Theorems.hex_52.hex_05.Thm_Formalism_L2_G_Cmp_ev_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {LL Kf : Type} [Field LL] [Field Kf] (e : LL →+* Kf)
variable {V W T : Type} [AddCommGroup V] [Module LL V] [AddCommGroup W] [Module Kf W]
  (ev : T → W →ₗ[Kf] Kf) (cmp : V →+ W)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (hsep : ∀ F : W, (∀ t, ev t F = 0) → F = 0)
    (hsm : ∀ (a : LL) x, cmp (a • x) = e a • cmp x) (hval : ∀ x, IsRat e ev (cmp x))
    {F : W} (hF : F ∈ Submodule.span Kf (Set.range cmp)) (hr : IsRat e ev F) : ∃ x, cmp x = F := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hF
  obtain ⟨π, hπ, hπe⟩ := exists_retr e
  refine ⟨c.sum fun x a => π a • x, sub_eq_zero.1 (hsep _ fun t => ?_)⟩
  rw [map_sub, ev_pi e ev cmp hsm hval π hπ c t, sub_eq_zero]
  obtain ⟨r, hr⟩ := hr t
  rw [← hr, hπe]
end Formalism.L2.G.Cmp

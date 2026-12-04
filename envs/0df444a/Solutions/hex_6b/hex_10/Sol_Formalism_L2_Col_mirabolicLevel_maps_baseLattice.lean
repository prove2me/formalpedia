-- Prove2me | solution 1 for Formalism.L2.Col.mirabolicLevel_maps_baseLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:32:55.033044+00:00
-- url     : https://prove2.me/submissions/9b60f4f5-90f6-497d-8e68-94bf99986717

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_49.hex_0e.Thm_Formalism_L2_Col_mem_mirabolicLevel_iff_reduction
import Theorems.hex_80.hex_a3.Thm_Formalism_L2_Col_rll_mem_hat_base
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution {k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hk : k ∈ J0 hc n ST)
    (z : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) (hz : z ∈ Formalism.L2.Herm.hatL (F := F) (baseLb E n ST)) :
    (k : Matrix (Fin n) (Fin n) _) *ᵥ z ∈ Formalism.L2.Herm.hatL (F := F) (baseLb E n ST) := by
  obtain ⟨_, hS, hm⟩ := (mem_mirabolicLevel_iff_reduction hc n ST).1 hk
  obtain ⟨y, hy, hr⟩ := St_one_int hS
  obtain ⟨u, hu, huP⟩ := (rll_mem_hat_base n ST z).1 hz
  refine (rll_mem_hat_base n ST _).2 ⟨fun i => ∑ j, y i j * u j, fun i => ?_, fun P hP => ?_⟩
  · rw [mulVec_int_apply hy]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hu j]; rfl
  · rw [map_sum, Finset.sum_eq_single (lastIdx n)]
    · rw [map_mul, huP P hP, mul_zero]
    · intro j _ hj
      rw [map_mul, ← hr P, hm P hP j, if_neg hj, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.Col

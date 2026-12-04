-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.nlam_nilp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:57.193253+00:00
-- url     : https://prove2.me/submissions/123b07ca-cdbc-42a3-8c81-7679f72c25c7

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Theorems.hex_5c.hex_b5.Thm_Formalism_L2_SG_Pf_FibreCounting_chain_pow
import Theorems.hex_8d.hex_76.Thm_Formalism_L2_SG_Pf_mem_orth_iff_td
import Theorems.hex_2e.hex_9a.Thm_Formalism_L2_SG_Pf_xflag_zero_td


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution (hn : n ∈ NLam Λ F) : ((n : S.V →ₗ[E] S.V) - 1) ^ (2 * r + 1) = 0 := by
  ext x
  have hx : x ∈ chainC F (0 + (2 * r + 1)) := by
    unfold chainC
    rw [if_neg (by omega), Formalism.L2.SG.Pf.mem_orth_iff_td]
    intro y hy
    have e : 2 * r + 1 - (0 + (2 * r + 1)) = 0 := by omega
    rw [e, Formalism.L2.SG.Pf.xflag_zero_td, Submodule.mem_bot] at hy
    rw [hy, map_zero, LinearMap.zero_apply]
  have h := chain_pow hn (2 * r + 1) 0 x hx
  unfold chainC at h
  rw [if_pos (Nat.zero_le _), Formalism.L2.SG.Pf.xflag_zero_td, Submodule.mem_bot] at h
  rw [h, LinearMap.zero_apply]
end Formalism.L2.SG.Pf.FibreCounting

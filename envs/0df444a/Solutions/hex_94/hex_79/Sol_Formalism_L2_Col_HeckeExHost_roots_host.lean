-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.roots_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:56:36.686337+00:00
-- url     : https://prove2.me/submissions/d0fd731e-8f70-496f-a4bd-c41d9710e5a3

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
  (hE : H.EQ ≤ LL)
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hmu : H.toHostRaw.MuPM) (z : (hostFields H.toHostRaw ι LL hE).E) (hz : ∃ n : ℕ, 0 < n ∧ z ^ n = 1) :
    z = 1 ∨ z = -1 := by
  obtain ⟨T⟩ := Frame.exists H
  obtain ⟨n, hn, hzn⟩ := hz
  let z' : H.EQ := z
  have hz' : z' ^ n = 1 := hzn
  have h := hmu (T.iso.symm z') ⟨n, hn, by rw [← map_pow, hz', map_one]⟩
  have h2 : z' = 1 ∨ z' = -1 := by
    rcases h with h | h
    · left
      rw [← T.iso.apply_symm_apply z', h, map_one]
    · right
      rw [← T.iso.apply_symm_apply z', h, map_neg, map_one]
  exact h2
end Formalism.L2.Col.HeckeExHost

-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.levelIdeal_subset_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:47.437863+00:00
-- url     : https://prove2.me/submissions/8c5dded1-cb22-4037-b51a-d039654138a0

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {p N : ℕ} (h : p ∣ N) {x : 𝔸f} (hx : x ∈ levelIdeal N) :
    x ∈ levelIdeal p := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨m * t, mul_mem (natCast_mem _ m) ht, by push_cast; ring⟩
end GroundTheory.Automorphic.GL2Classical

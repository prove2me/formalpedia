-- Prove2me | solution 1 for GroundTheory.Automorphic.Whittaker.psiN_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T00:16:30.300674+00:00
-- url     : https://prove2.me/submissions/df967b13-eb36-4ffe-af92-edf0c70f060c

import Mathlib
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_70.hex_4e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_NormZpow
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Theorems.hex_1d.hex_89.Thm_GroundTheory_Automorphic_Whittaker_psiN_inv
import Theorems.hex_ce.hex_39.Thm_GroundTheory_Automorphic_Whittaker_psiN_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Matrix DoubleCoset
variable {F : Type*} [Field F] {n : ℕ}
variable (ψ₀ : AddChar F ℂ)
namespace GroundTheory.Automorphic.Whittaker
theorem _root_.solution (ψ₀ : AddChar F ℂ) {u : GL (Fin n) F} (hu : u ∈ Iwasawa.unipotent F n) :
    psiN ψ₀ (theta u) = (psiN ψ₀ u)⁻¹ := by
  rw [theta, psiN_inv ψ₀ (sigma_mem_unipotent hu), psiN_sigma]
end GroundTheory.Automorphic.Whittaker

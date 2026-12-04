-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.summable_norm_ratMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:28:59.695364+00:00
-- url     : https://prove2.me/submissions/7e7e8126-9814-46c1-9237-33649d761fe4

import Mathlib
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
import Definitions.hex_30.hex_28.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeSummable
import Theorems.hex_4d.hex_5b.Thm_GroundTheory_Automorphic_GJGlobal_exists_summable_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) (t : {r : ℝ // 0 < r}) (a b : AdelicGLn.AdelicGL K n) :
    Summable (fun ξ : Matrix (Fin n) (Fin n) K => ‖Φ (((Reduction.centralSection K n t * a :
      AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
        (b : Matrix (Fin n) (Fin n) 𝔸[K]))‖) := by
  obtain ⟨u, hu, hbd⟩ := exists_summable_bound hΦ t (isCompact_singleton (x := a))
    (isCompact_singleton (x := b))
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun ξ => hbd t le_rfl a rfl b rfl ξ)
end GroundTheory.Automorphic.GJGlobal

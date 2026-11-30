-- Prove2me | solution 1 for GroundTheory.Automorphic.GLnLocal.affineBruhat_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:08.246044+00:00
-- url     : https://prove2.me/submissions/1678f834-6061-4f56-b1a7-9338283f9bb2

import Mathlib
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Theorems.hex_69.hex_3d.Thm_GroundTheory_Automorphic_GLnLocal_exists_mem_doubleCoset_affineWeylGL
import Theorems.hex_d7.hex_d0.Thm_GroundTheory_Automorphic_GLnLocal_doubleCoset_affineWeylGL_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Matrix DoubleCoset ValuativeRel
open GroundTheory.Automorphic.GLnLocal
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ)
local notation "ϖ" => ((uniformizer F : 𝒪[F]) : F)
namespace GroundTheory.Automorphic.GLnLocal
theorem _root_.solution (g : GL (Fin n) F) :
    ∃! w : ExtendedAffineWeyl n,
      g ∈ doubleCoset (affineWeylGL F n w) (iwahori F n) (iwahori F n) := by
  obtain ⟨w, hw⟩ := exists_mem_doubleCoset_affineWeylGL F n g
  exact ⟨w, hw, fun w' hw' => (doubleCoset_affineWeylGL_injective F n hw hw').symm⟩
end GroundTheory.Automorphic.GLnLocal

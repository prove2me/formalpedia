-- Prove2me | solution 1 for GroundTheory.Automorphic.GLnLocal.iUnion_doubleCoset_affineWeylGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:17.179303+00:00
-- url     : https://prove2.me/submissions/85091305-18c4-4543-850f-8b2cc26e6cfc

import Mathlib
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Theorems.hex_69.hex_3d.Thm_GroundTheory_Automorphic_GLnLocal_exists_mem_doubleCoset_affineWeylGL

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
theorem _root_.solution :
    ⋃ w : ExtendedAffineWeyl n, doubleCoset (affineWeylGL F n w) (iwahori F n) (iwahori F n) =
      Set.univ :=
  Set.eq_univ_of_forall fun g =>
    Set.mem_iUnion.mpr (exists_mem_doubleCoset_affineWeylGL F n g)
end GroundTheory.Automorphic.GLnLocal

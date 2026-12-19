-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep_of_isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:19:05.490365+00:00
-- url     : https://prove2.me/submissions/f5255b95-431b-4e96-ad7e-6f84689accb7

import Mathlib
import Definitions.hex_82.hex_53.Def_GroundTheory_AutomorphicForms_FiniteLengthCuspidal
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Theorems.hex_b1.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_jacquetRep_parabolicInd_of_isCuspidal
import Theorems.hex_82.hex_49.Thm_GroundTheory_Automorphic_IsSubquotient_jacquetRep
import Theorems.hex_97.hex_87.Thm_GroundTheory_Automorphic_Parabolic_exists_embedding_parabolicInd
import Theorems.hex_48.hex_be.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_parabolicInd
import Theorems.hex_71.hex_b5.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_injective
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) F) V} [π.IsIrreducible] (hπ : IsSmooth π) (β : Fin n → ℕ) :
    HasFiniteLength (jacquetRep F n β π) := by
  obtain ⟨γ, U, _, _, τ, hτi, hτs, hτc, -, Φ, hΦ⟩ := exists_embedding_parabolicInd hπ
  exact hasFiniteLength_of_injective (jacquetMap F n β Φ)
    (jacquetMap_injective hπ (isSmooth_parabolicInd τ) Φ hΦ β)
    (hasFiniteLength_jacquetRep_parabolicInd_of_isCuspidal hτs hτc β)
end GroundTheory.Automorphic.Parabolic

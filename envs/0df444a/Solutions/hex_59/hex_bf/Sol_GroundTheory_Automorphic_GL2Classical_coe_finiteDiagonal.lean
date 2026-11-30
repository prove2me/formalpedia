-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.coe_finiteDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:45:51.272895+00:00
-- url     : https://prove2.me/submissions/3af050c6-1ded-4cb6-b7ed-58014649f6ee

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
variable (N : ℕ) [NeZero N]
variable (p : ℕ) [NeZero p]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (γ : GL (Fin 2) ℚ) :
    ((finiteDiagonal ℚ 2 γ : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) =
      !![algebraMap ℚ 𝔸f (γ 0 0), algebraMap ℚ 𝔸f (γ 0 1);
        algebraMap ℚ 𝔸f (γ 1 0), algebraMap ℚ 𝔸f (γ 1 1)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl
end GroundTheory.Automorphic.GL2Classical

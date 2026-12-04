-- Prove2me | solution 1 for Formalism.L2.Col.FunAt.ext_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:51.080699+00:00
-- url     : https://prove2.me/submissions/ab27c4be-95e0-4f6c-9fbf-129dfe4bf661

import Mathlib
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_81.hex_72.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_RamifiedLatticeOperatorIdentity
import Definitions.hex_a7.hex_c7.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_FourierIsometryOnNormKernel
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
  {N : Submodule (𝓞 E) (Sp E n)}
namespace Formalism.L2.Col
namespace FunAt
theorem _root_.solution {f g : Sp E n → 𝓞 E ⧸ P.asIdeal} (hf : FunAt P N f) (hg : FunAt P N g)
    (h : ∀ z ∈ N, f z = g z) : f = g := by
  funext y
  by_cases hy : y ∈ localization₂ P.asIdeal N
  · obtain ⟨s, hs, hsy⟩ := (mem_locP _ _ _).1 hy
    apply mul_left_cancel₀ (mk_ne_zero hs)
    rw [← hf.smul s y hy, ← hg.smul s y hy, h _ hsy]
  · rw [hf.off y hy, hg.off y hy]
end FunAt
end Formalism.L2.Col

-- Prove2me | solution 1 for GlobalTheory.T.mem_isotropic_flag_unipotent_iff_split_chain_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:19:18.983879+00:00
-- url     : https://prove2.me/submissions/2db2c190-4fd2-41a0-8f02-eff1ec575168

import Mathlib
import Definitions.hex_8b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagUnipotentIffSplitChainTrivial
import Mathlib
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_e8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagUnipotentIffSplitChainTrivialStatement
import Theorems.hex_3c.hex_ed.Thm_GlobalTheory_SplitFlag_mem_unip_iff_flagChain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)} (hc : Formalism.BasicNotions.CMData F E), IsCMExt F E hc.sig →
    IsHermND hc.sig V.gram → ∀ (τ : E →ₐ[F] Fv F v) (𝔉 : GlobalTheory.Cusp.IsoFlag V) (g : GlobalTheory.AdelicU.GLoc hc.sig V.gram v),
    g ∈ 𝔉.unip hc (Fv F v) ↔ ∀ j : Fin (2 * 𝔉.k + 1), ∀ u ∈ GlobalTheory.SplitFlag.flagChain 𝔉 τ j.succ,
      ((GlobalTheory.AdelicU.splitHom hc.sig V.gram τ g : GL (Fin V.rank) (Fv F v)) : Matrix (Fin V.rank) (Fin V.rank) (Fv F v)) *ᵥ u - u ∈
        GlobalTheory.SplitFlag.flagChain 𝔉 τ j.castSucc := by
  first | exact @GlobalTheory.SplitFlag.mem_unip_iff_flagChain | exact GlobalTheory.SplitFlag.mem_unip_iff_flagChain | (intros; apply GlobalTheory.SplitFlag.mem_unip_iff_flagChain <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.memLocalization_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:32:19.447135+00:00
-- url     : https://prove2.me/submissions/a2467dd8-bf16-450c-ae8f-0b873a48524c

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_83.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_int_smul_mem
import Theorems.hex_10.hex_4d.Thm_Formalism_MainNotions_BridgeLemma_cmul
import Theorems.hex_00.hex_46.Thm_Formalism_MainNotions_BridgeLemma_mul_notMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {I : FractionalIdeal (𝓞 E)⁰ E} {x y : E} (hx : atP p I x) (hy : atP p I y) : atP p I (x + y) := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, h'⟩ := hy
  refine ⟨a * b, mul_notMem ha hb, ?_⟩
  have e : algebraMap F E ((a * b : 𝓞 F) : F) * (x + y) =
      algebraMap F E (b : F) * (algebraMap F E (a : F) * x) + algebraMap F E (a : F) * (algebraMap F E (b : F) * y) := by
    rw [cmul, map_mul]; ring
  rw [e]
  exact (I : Submodule (𝓞 E) E).add_mem (int_smul_mem I b _ h) (int_smul_mem I a _ h')
end Formalism.MainNotions.BridgeLemma

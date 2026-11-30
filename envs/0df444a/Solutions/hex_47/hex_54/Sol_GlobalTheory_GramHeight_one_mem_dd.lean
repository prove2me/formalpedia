-- Prove2me | solution 1 for GlobalTheory.GramHeight.one_mem_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:40.568995+00:00
-- url     : https://prove2.me/submissions/af8c6a81-407a-4409-a12c-4e2e28822a67

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution (n : ℕ) (a : Fin n) :
    (1 : D.host.E) ∈ (ddS D ^ (-((n : ℤ) - (a : ℕ))) :
      FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
  have hlt : (a : ℕ) < n := a.2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((n : ℤ) - (a : ℕ)) = (k : ℤ) := ⟨n - a, by omega⟩
  rw [hk, _root_.zpow_neg, zpow_natCast]
  have hI : (Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F)) : Ideal (𝓞 D.host.E)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact differentIdeal_ne_bot
  have : ddS D ^ k = ((Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F)) ^ k : Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
    rw [FractionalIdeal.coeIdeal_pow]; rfl
  rw [this]
  exact FractionalIdeal.one_mem_inv_coe_ideal (pow_ne_zero _ hI)
end GlobalTheory.GramHeight

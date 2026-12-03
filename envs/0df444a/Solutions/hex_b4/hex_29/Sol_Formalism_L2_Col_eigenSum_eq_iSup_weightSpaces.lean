-- Prove2me | solution 1 for Formalism.L2.Col.eigenSum_eq_iSup_weightSpaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:04:58.080726+00:00
-- url     : https://prove2.me/submissions/f4cbc316-c2da-4a57-a371-31c990829420

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_7f.hex_e3.Thm_Formalism_L2_Col_W_pt_eq_eigAt
import Theorems.hex_03.hex_b2.Thm_Formalism_L2_Col_exists_pt_of_occurs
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
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
variable [IsLocalRing O]
namespace Formalism.L2.Col
theorem _root_.solution (hc : PairComm op)
    (hint : ∀ i μ, (op i).maxGenEigenspace μ ≠ ⊥ → μ ∈ (algebraMap O K).range)
    (hinj : Function.Injective (algebraMap O K)) (C : (I → K) → Prop) :
    eigSum op C = ⨆ (ψ : hAlg O op →ₐ[O] O) (_ : C (sysOf ψ)), W (hAlg O op) (pt ψ) := by
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    by_cases h0 : eigAt op x = ⊥
    · rw [h0]; exact bot_le
    · obtain ⟨ψ, rfl⟩ := exists_pt_of_occurs hc hint hinj h0
      rw [← W_pt_eq_eigAt hc]
      exact le_iSup₂_of_le (f := fun (ψ : hAlg O op →ₐ[O] O) (_ : C (sysOf ψ)) => W (hAlg O op) (pt ψ))
        ψ hx le_rfl
  · refine iSup₂_le fun ψ hψ => ?_
    rw [W_pt_eq_eigAt hc]
    exact eigAt_le_eigSum hψ
end Formalism.L2.Col

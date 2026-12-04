-- Prove2me | solution 1 for GlobalTheory.QPosCompare.span_image_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:18:42.741899+00:00
-- url     : https://prove2.me/submissions/f92d66a5-2514-4c89-89a9-a9af3d08a92a

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open GlobalTheory GlobalTheory.QPosCompare
variable {K X E : Type} [Field K] [AddCommGroup X] [Module K X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : K →+* ℂ} (j : X →ₛₗ[σ] E)
variable {j}
namespace GlobalTheory.QPosCompare
theorem _root_.solution {T : Submodule K X} {ι : Type} [Fintype ι] (b : Basis ι K T) :
    Submodule.span ℂ (j '' (T : Set X)) = Submodule.span ℂ (Set.range fun i => j (b i)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have : x = ∑ i, b.equivFun ⟨x, hx⟩ i • (b i : X) := by
      have := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [this, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩; exact ⟨b i, (b i).2, rfl⟩
end GlobalTheory.QPosCompare

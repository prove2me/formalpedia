-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ioBlock_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:03:20.89059+00:00
-- url     : https://prove2.me/submissions/65487609-3902-46ad-b21e-14cbf9ab5ab6

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
import Theorems.hex_ea.hex_4c.Thm_Formalism_MainNotions_ColumnSystems_Pf_aeval_mem_sub
import Theorems.hex_e3.hex_06.Thm_Formalism_MainNotions_ColumnSystems_Pf_symVar_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (K : Type) [Field K] (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m) (u : MvPolynomial (BVar (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t) K) :
    ioBlock K X.p C0 CE1 CE2 X j b u ∈ supported K (segVars X j) := by
  have hX : ∀ v, v ∈ segVars X j →
      (MvPolynomial.X v : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) K) ∈ supported K (segVars X j) :=
    fun v hv => X_mem_supported.mpr hv
  have hodd : ∀ i (β : Bool) c, ((topOdd X j i, β), c) ∈ segVars X j := fun i β c => Or.inr ⟨i, rfl⟩
  unfold ioBlock digitMon sTopMon
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
  · exact Subalgebra.prod_mem _ fun i _ => Subalgebra.prod_mem _ fun c _ =>
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hX _ (hodd i true c)) _)
        (Subalgebra.pow_mem _ (hX _ (hodd i false c)) _)
  · refine Subalgebra.prod_mem _ fun i _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hX _ (hodd i true 0)) _)
        (Subalgebra.pow_mem _ (hX _ (hodd i false 0)) _)
    · exact Subalgebra.one_mem _
  · exact aeval_mem_sub _ _ (fun v => Subalgebra.pow_mem _ (hX _ (symVar_mem C0 CE1 CE2 X j v)) _) u
end Formalism.MainNotions.ColumnSystems.Pf

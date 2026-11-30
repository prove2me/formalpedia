-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_Majorant_sqrt_le_len_65952950a6fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T04:13:41.86722+00:00
-- url     : https://prove2.me/submissions/f1a84849-83a6-4c84-9d7c-ead9cca81687

import Mathlib
import Definitions.hex_21.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_SecondCountableTopologyArchUnitary
import Definitions.hex_0a.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StLenCauchySchwarz
import Definitions.hex_83.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHermAtPlace
import Definitions.hex_38.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchInvariant
import Definitions.hex_9e.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PGramAtData
import Definitions.hex_9c.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLenSq
import Definitions.hex_bf.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantBound
import Definitions.hex_e4.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLenCauchySchwarz
import Theorems.hex_56.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenSq_re_nonneg_befb807dcc93


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix
open scoped ComplexOrder
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [NumberField F] [IsTotallyReal F] [IsTotallyComplex E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
namespace Majorant
theorem _root_.solution {h : HermitianForm F E W} {v : Basis ι E W} (M : Majorant h v)
    (y : InfinitePlace E → ι → ℂ) (w : InfinitePlace E) :
    Real.sqrt (star (y w) ⬝ᵥ (M.P w *ᵥ y w)).re ≤ M.len y := by
  unfold Majorant.len
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun w => (star (y w) ⬝ᵥ (M.P w *ᵥ y w)).re)
    (fun u _ => LenSq.re_nonneg (M.posDef u) (y u)) (Finset.mem_univ w))
end Majorant
end GroundTheory.Heights₂.Heights.FiniteCovolume

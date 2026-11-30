-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.valuation_lowest_degree_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:57:46.800468+00:00
-- url     : https://prove2.me/submissions/76aa4e07-2e4d-46d9-a95e-f8e314c7d2de

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_bf.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_SegRing
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Theorems.hex_4d.hex_5e.Thm_Formalism_MainNotions_SelectionLemmas_sDegs_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas
open Formalism.MainNotions.G
namespace Formalism.MainNotions.SelectionLemmas
theorem _root_.solution (R : Type) [CommRing R] (ι κ : Type) (f : ι → κ) (n : ℕ) [NeZero n] (LL : Letters κ) (S : Set κ)
      (A : MvPolynomial (ι × Fin n) R) (hf : Function.Injective f) :
    valS LL S (rename (fun v : ι × Fin n => (f v.1, v.2)) A) =
        valS (⟨fun i => LL.vec (f i)⟩ : Letters ι) (f ⁻¹' S) A ∧
      lam1S LL S (rename (fun v : ι × Fin n => (f v.1, v.2)) A) =
        lam1S (⟨fun i => LL.vec (f i)⟩ : Letters ι) (f ⁻¹' S) A := by
  refine ⟨?_, ?_⟩
  · unfold valS
    rw [sDegs_rename f hf]
  · unfold lam1S
    rw [sDegs_rename f hf]
end Formalism.MainNotions.SelectionLemmas

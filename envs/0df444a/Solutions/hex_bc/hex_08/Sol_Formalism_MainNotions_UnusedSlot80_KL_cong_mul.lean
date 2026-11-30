-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KL.cong_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:53:54.930005+00:00
-- url     : https://prove2.me/submissions/5586a90a-7b2f-414c-8c9b-81d49888ba46

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_18.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_KL_lA_mem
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KL
theorem _root_.solution {s : ℕ} {x y x' y' : LetA O n} (hx : x ∈ W.AΔ) (hy' : y' ∈ W.AΔ)
    (h1 : Cong W s x y) (h2 : Cong W s x' y') : Cong W s (x * x') (y * y') := by
  obtain ⟨κ1, g1, hg1, e1⟩ := h1
  obtain ⟨κ2, g2, hg2, e2⟩ := h2
  refine ⟨κ1 + κ2, lA W ^ κ1 * x * g2 + lA W ^ κ2 * y' * g1, ?_, ?_⟩
  · have hl := lA_mem W
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hl _) hx) hg2)
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hl _) hy') hg1)
  · rw [pow_add]
    linear_combination (lA W ^ κ1 * x) * e2 + (lA W ^ κ2 * y') * e1
end Formalism.MainNotions.UnusedSlot80.KL

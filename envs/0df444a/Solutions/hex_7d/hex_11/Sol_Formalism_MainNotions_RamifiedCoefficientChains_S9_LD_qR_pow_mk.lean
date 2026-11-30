-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.LD.qR_pow_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:16:20.911448+00:00
-- url     : https://prove2.me/submissions/322f799a-168a-49ae-9c71-40cbdef0ae9f

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
theorem _root_.solution (hπ : W.π₀ ∈ W.AΔ) (i : ZMod n) (h : ℕ) (a : ℕ) (x : ↥(NDl W T i)) :
    (qR W T hπ i h ^ a) (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((qN W T hπ i ^ a) x) := by
  induction a with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ a ih =>
    rw [pow_succ', pow_succ']
    change qR W T hπ i h ((qR W T hπ i h ^ a) (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (qN W T hπ i ((qN W T hπ i ^ a) x))
    rw [ih]
    rfl
end Formalism.MainNotions.RamifiedCoefficientChains.S9.LD

-- Prove2me | solution 1 for GlobalTheory.T.hermitian_lattice_covolume_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:28:05.726866+00:00
-- url     : https://prove2.me/submissions/3caf5efb-3deb-4355-b0db-84e89182bb0e

import Mathlib
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonneg
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_96.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonnegStatement
import Theorems.hex_69.hex_44.Thm_GlobalTheory_lcv_nonneg_of_integral_submodule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (K0 : Subfield K), IsCMSub K0 → ∀ v0 : InfinitePlace K, IsConjAt v0 → ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) K) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ), IsRatHerm K0 G X → ∀ N : Submodule (𝓞 K) (Fin n → K), N.FG → Formalism.HermitianLatticesTheory.IsIntegralLat (R := 𝓞 K) (hform G) N → 0 ≤ lcv X N := by
  first | exact @GlobalTheory.lcv_nonneg_of_integral_submodule | exact GlobalTheory.lcv_nonneg_of_integral_submodule | (intros; apply GlobalTheory.lcv_nonneg_of_integral_submodule <;> assumption)
end _root_.GlobalTheory.T

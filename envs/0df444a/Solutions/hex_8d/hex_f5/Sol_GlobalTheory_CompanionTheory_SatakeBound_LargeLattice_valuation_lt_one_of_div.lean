-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.valuation_lt_one_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:48.57002+00:00
-- url     : https://prove2.me/submissions/3490e7dd-8d59-4fe7-86c7-c95f2b75df6c

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
theorem _root_.solution {c : ℕ} {e t : F} (ht : t ∈ 𝒪[F])
    (he : e = (uniformizer F : F) ^ (c + 1) * t) : ValuativeRel.valuation F e < 1 := by
  have h1 : ValuativeRel.valuation F t ≤ 1 := (Valuation.mem_integer_iff _ _).1 ht
  have h2 : ValuativeRel.valuation F (uniformizer F : F) ^ (c + 1) < 1 :=
    pow_lt_one₀ zero_le' (valuation_uniformizer_lt_one F) (Nat.succ_ne_zero c)
  rw [he, map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice

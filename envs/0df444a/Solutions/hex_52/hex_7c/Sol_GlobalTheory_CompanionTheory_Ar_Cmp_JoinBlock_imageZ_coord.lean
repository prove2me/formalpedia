-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.JoinBlock.imageZ_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:00:40.402383+00:00
-- url     : https://prove2.me/submissions/94e37488-201d-4f6a-a66e-269b4e6cc9fa

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_da.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompat
import Theorems.hex_c6.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_JoinBlock_mConeMap_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.JoinBlock
namespace GlobalTheory.CompanionTheory.Ar.Cmp.JoinBlock
theorem _root_.solution {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    (κ : K → K') (v : (Σ k, ι k) → Σ k, ι' k) {Ω : Type} [Field Ω] (y : (Σ k, ι' k) → Ω)
    (hκ : Function.Injective κ) (hv : ∀ p, (v p).1 = κ p.1) :
    imageZ v (mCoordIdeal y) = mCoordIdeal (y ∘ v) := by
  ext f
  simp only [imageZ, mCoordIdeal, Ideal.mem_comap, RingHom.mem_ker]
  change mConeMap y (rename v f) = 0 ↔ _
  rw [mConeMap_rename κ v y hv f]
  exact map_eq_zero_iff _ (rename_injective κ hκ)
end GlobalTheory.CompanionTheory.Ar.Cmp.JoinBlock

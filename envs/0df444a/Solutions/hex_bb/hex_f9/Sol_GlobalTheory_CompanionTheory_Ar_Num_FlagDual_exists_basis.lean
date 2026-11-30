-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagDual.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:57.82202+00:00
-- url     : https://prove2.me/submissions/bad3213b-a9a5-4561-b40f-64e6ca992f46

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeFlagFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagDual
variable {O Ω : Type*} [CommRing O] [Field Ω] [Algebra O Ω]
variable {V V₁ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagDual
theorem _root_.solution (w : Module.Basis (Fin N) Ω V) (m : Fin N → Ω) (hm : ∀ i, m i ≠ 0)
    (e : Fin N → V) (hez : ∀ i j, i < j → w.repr (e i) j = 0) (hed : ∀ i, w.repr (e i) i = m i) :
    ∃ e' : Module.Basis (Fin N) Ω V, ∀ i, e' i = e i := by
  have hdet : IsUnit (w.det e) := by
    rw [Module.Basis.det_apply, isUnit_iff_ne_zero,
      Matrix.det_of_upperTriangular (M := w.toMatrix e)]
    · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      simpa [Module.Basis.toMatrix_apply, hed] using hm i
    · intro i j hij
      simpa [Module.Basis.toMatrix_apply] using hez j i hij
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det w).2 hdet
  exact ⟨Module.Basis.mk hli hsp.ge, fun i => by simp⟩
end GlobalTheory.CompanionTheory.Ar.Num.FlagDual

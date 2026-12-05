-- Prove2me | solution 1 for GlobalTheory.T.exists_sqrt_neg_disc_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:07:03.560357+00:00
-- url     : https://prove2.me/submissions/326992a0-7527-49ed-87ed-24e6ec9d1806

import Mathlib
import Definitions.hex_ce.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSqrtNegDiscPoint
import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_74.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSqrtNegDiscPointStatement
import Theorems.hex_c7.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_PointDet_detCond_at_point
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (L : Type) [Field L] [NumberField L] (z : Sp L ⟶ 𝔐.X), ∃ ρ : L, ρ ^ 2 = -(H.d : L) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (g : L →+* k), DetCond D 𝔐.t.act (spMap g ≫ z) (g ρ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PointDet.detCond_at_point | exact GlobalTheory.CompanionTheory.Ar.PointDet.detCond_at_point | (intros; apply GlobalTheory.CompanionTheory.Ar.PointDet.detCond_at_point <;> assumption)

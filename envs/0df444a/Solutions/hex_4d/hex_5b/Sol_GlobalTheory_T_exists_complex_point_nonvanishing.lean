-- Prove2me | solution 1 for GlobalTheory.T.exists_complex_point_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:58:23.950854+00:00
-- url     : https://prove2.me/submissions/5143a299-b0dc-43d9-8be6-8df416109730

import Mathlib
import Definitions.hex_41.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsComplexPointNonvanishing
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_cd.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsComplexPointNonvanishingStatement
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_ptOver_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (F : Type) [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (σ : F →+* ℂ) (g : MRing ι) (d : K → ℕ), OverInt y φ → IsMultiHomog g d → g ∉ mCoordIdeal y → ∃ z, PtOver y φ σ z ∧ evC z g ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.exists_ptOver_ne | exact GlobalTheory.CompanionTheory.Ar.Flat.exists_ptOver_ne | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.exists_ptOver_ne <;> assumption)
end _root_.GlobalTheory.T

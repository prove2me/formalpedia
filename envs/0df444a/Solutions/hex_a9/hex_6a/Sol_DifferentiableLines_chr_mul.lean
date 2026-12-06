-- Prove2me | solution 1 for DifferentiableLines.chr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:32.63552+00:00
-- url     : https://prove2.me/submissions/ea5b2844-d30e-481c-9dd2-1de6a32aca81

import Mathlib
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_ef.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OffZero
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_37.hex_43.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_NV
import Definitions.hex_4e.hex_97.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_ExistsChartFrBor
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt
noncomputable section
open DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
namespace DifferentiableLines
theorem _root_.solution (e : Ix D → ℤ) (t t' : Ix D → (CAt σ)ˣ) : chr e (t * t') = chr e t * chr e t' := by
  classical
  have : (∏ ix, (t * t') ix ^ e ix) = (∏ ix, t ix ^ e ix) * ∏ ix, t' ix ^ e ix := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ix _ => mul_zpow _ _ _
  exact congrArg (fun u : (CAt σ)ˣ => toC u.val) this
end DifferentiableLines

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.latticeCurve_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:18.137145+00:00
-- url     : https://prove2.me/submissions/93172754-77cd-4a2c-b9cb-179fd5800daa

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
import Theorems.hex_83.hex_f2.Thm_GlobalTheory_CompanionTheory_Published_latticeCurve_eq_weierstrassCurve
import Theorems.hex_0a.hex_ea.Thm_GlobalTheory_CompanionTheory_Published_j_eq_of_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution (L : PeriodPair) : (GlobalTheory.latticeCurve L).j = (weierstrassCurve L).j :=
  j_eq_of_eq (latticeCurve_eq_weierstrassCurve L)
end GlobalTheory.CompanionTheory.Published

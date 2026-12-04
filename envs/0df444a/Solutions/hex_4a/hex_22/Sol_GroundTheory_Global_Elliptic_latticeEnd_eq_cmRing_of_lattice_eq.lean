-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.latticeEnd_eq_cmRing_of_lattice_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:43:11.02495+00:00
-- url     : https://prove2.me/submissions/5245ac48-26dc-47ff-8154-72b77410ffcc

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Definitions.hex_8e.hex_76.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremLattice
import Theorems.hex_cf.hex_84.Thm_GroundTheory_Global_Elliptic_latticeEnd_eq_of_lattice_eq
import Theorems.hex_69.hex_60.Thm_GroundTheory_Global_Elliptic_latticeEnd_idealPeriodPair
import Theorems.hex_1b.hex_c7.Thm_GroundTheory_Global_Elliptic_lattice_idealPeriodPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ) (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {L : PeriodPair} {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : L.lattice = idealLattice σ₀ 𝔞) : latticeEnd L = cmRing σ₀ := by
  rw [latticeEnd_eq_of_lattice_eq (L' := idealPeriodPair σ₀ hK 𝔞)
    (h.trans (lattice_idealPeriodPair σ₀ hK 𝔞).symm), latticeEnd_idealPeriodPair]
end GroundTheory.Global.Elliptic

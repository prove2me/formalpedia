-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirPair.Nondeg.box_subset_of_valuation_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:11:20.800872+00:00
-- url     : https://prove2.me/submissions/9365688a-1b28-4d11-9ccb-5753a910317f

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_83.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuous
import Definitions.hex_5e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedBoxIntegralIdentity
import Definitions.hex_07.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelNonvanishingStatement
import Definitions.hex_32.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorVanishingStatement
import Definitions.hex_94.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingDepthVanishingStatement
import Definitions.hex_8b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedSmallShearStatement
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesBoxMembershipStatement
import Definitions.hex_65.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearOrbitFiniteStatement
import Definitions.hex_7f.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPairingConductorExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.MirPair.Nondeg
namespace GlobalTheory.CompanionTheory.MirPair.Nondeg
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {m : ℕ} {s t : kˣ} (h : valuation k (s : k) ≤ valuation k (t : k)) :
    (box m s : Set (Fin m → k)) ⊆ box m t := fun x hx j =>
  le_trans (show valuation k (x j) ≤ valuation k (s : k) from hx j) h
end GlobalTheory.CompanionTheory.MirPair.Nondeg

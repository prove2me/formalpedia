-- Prove2me | solution 1 for GlobalTheory.PhiTLat.seam_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:20.542678+00:00
-- url     : https://prove2.me/submissions/2484b3f9-f0d0-4073-9c1a-5f732ff8629e

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_da.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEqStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEqStatement
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsSameBadComponentsSameLocalization
import Theorems.hex_8b.hex_64.Thm_GlobalTheory_PhiTLat_mem_localization_lattice_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhiTLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X) {n : ℕ}
namespace GlobalTheory.PhiTLat
theorem _root_.solution (P : HeightOneSpectrum (𝓞 X.E)) (N N₁ : Submodule (𝓞 X.E) (Sp X.E n))
    (h : Formalism.HermitianLatticesTheory.localization₂ (seamP s P).asIdeal (s.lat N₁) = Formalism.HermitianLatticesTheory.localization₂ (seamP s P).asIdeal (s.lat N)) :
    Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N₁ = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N := by
  ext x
  rw [mem_localization_lattice_iff s P N₁ x, mem_localization_lattice_iff s P N x, h]
end GlobalTheory.PhiTLat

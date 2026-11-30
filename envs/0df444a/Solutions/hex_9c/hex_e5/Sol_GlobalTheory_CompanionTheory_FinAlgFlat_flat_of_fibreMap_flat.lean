-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinAlgFlat.flat_of_fibreMap_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:40:49.390243+00:00
-- url     : https://prove2.me/submissions/7bbea235-2dd3-4730-89e6-34cca28e9300

import Mathlib
import Definitions.hex_6a.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlatStatement
import Definitions.hex_8c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibre
import Theorems.hex_6d.hex_90.Thm_GlobalTheory_CompanionTheory_FinAlgFlat_flat_localization_of_fibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinAlgFlat
namespace GlobalTheory.CompanionTheory.FinAlgFlat
theorem _root_.solution (R P Q : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing P] [CommRing Q] [Algebra R P] [Algebra R Q] [Algebra P Q] [IsScalarTower R P Q]
    [Module.Finite R P] [Module.Finite R Q] [Module.Flat R Q]
    (h : (fibreMap R (IsLocalRing.ResidueField R) P Q).Flat) : Module.Flat P Q :=
  Module.flat_of_isLocalized_maximal Q Q (fun n _ => Localization.AtPrime n)
    (fun n _ => Algebra.linearMap Q _) (fun n _ => flat_localization_of_fibre R P Q h n)
end GlobalTheory.CompanionTheory.FinAlgFlat

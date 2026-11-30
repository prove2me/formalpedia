-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.DetNef.uZpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:10:49.666785+00:00
-- url     : https://prove2.me/submissions/d2a83a31-2c55-48db-bec1-5aa797309e30

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerDegree
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_b6.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DetLatticeFrameGen
import Definitions.hex_77.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenOfUnit
import Theorems.hex_e6.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_TensDeg_zpow_mem_of_unit
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DetNef
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : Cpt ξ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.DetNef
theorem _root_.solution {a : Ω} (ha : unitAt ξ p a) (n : ℤ) : unitAt ξ p (a ^ n) :=
  ⟨zpow_ne_zero _ ha.1, TensDeg.zpow_mem_of_unit _ ha.2.1 ha.2.2 n, by
    rw [← zpow_neg]; exact TensDeg.zpow_mem_of_unit _ ha.2.1 ha.2.2 _⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.DetNef

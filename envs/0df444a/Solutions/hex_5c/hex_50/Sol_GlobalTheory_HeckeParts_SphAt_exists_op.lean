-- Prove2me | solution 1 for GlobalTheory.HeckeParts.SphAt.exists_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:05:22.599377+00:00
-- url     : https://prove2.me/submissions/2ab1ad94-a54e-41cb-b040-b4bcdb7abe86

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEltInvDivAtSplitLab
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Theorems.hex_49.hex_90.Thm_GlobalTheory_HeckeParts_SphAt_isDC
import Theorems.hex_78.hex_55.Thm_GlobalTheory_HeckeParts_suppAt_inv
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_HeckeParts_exists_unif
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_IdemPrime_exists_isIdemAt
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_SplitPlace_suppAt_inv
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem
open Formalism.IndefR.Bridge (IsDC SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeParts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {P : HeightOneSpectrum (𝓞 D.host.E)} {e : Formalism.L2.Theta.AE D}
namespace GlobalTheory.HeckeParts
namespace SphAt
theorem _root_.solution {J : Subgroup (GA D V)} {χ : GA D V → ℂ} (h : SphAt J χ P)
    (hP : Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal ≠ P.asIdeal) {k : ℕ} (hk : k ≤ V.rank) :
    ∃ α R, IsHeckeAt V P k α ∧ IsDC J α⁻¹ R := by
  obtain ⟨e, he⟩ := GlobalTheory.MovedIdem.exists_isIdemAt P hP
  obtain ⟨ϖ, h1, h2⟩ := exists_unif P
  obtain ⟨-, hrep, hel⟩ := GlobalTheory.T.involution_spherical_hecke_anti V P e he
  obtain ⟨α, hα⟩ := (hel ϖ h1 h2).1 k hk
  obtain ⟨R, hR, hc⟩ := hrep α⁻¹ (suppAt_inv he hα.2.1)
  exact ⟨α, R, ⟨e, ϖ, he, h1, h2, hα⟩, h.isDC he (suppAt_inv he hα.2.1) hR hc⟩
end SphAt
end GlobalTheory.HeckeParts

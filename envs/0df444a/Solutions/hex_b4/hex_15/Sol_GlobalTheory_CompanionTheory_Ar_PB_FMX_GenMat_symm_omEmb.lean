-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat.symm_omEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:00.223036+00:00
-- url     : https://prove2.me/submissions/a89b90a4-2d7f-4dd3-bef3-b6f41f556242

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_65.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PB_blockEquiv_inl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} {p q : ℕ} (Ω : Type) [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
theorem _root_.solution (a : Fin q) : (blockEquiv p q).symm (omEmb p q a) = .inl a := by
  rw [← blockEquiv_inl, Equiv.symm_apply_apply]
end GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat

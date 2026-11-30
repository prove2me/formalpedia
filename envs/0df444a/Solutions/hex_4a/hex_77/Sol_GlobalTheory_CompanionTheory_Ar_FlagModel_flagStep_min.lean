-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagModel.flagStep_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:12.99521+00:00
-- url     : https://prove2.me/submissions/276f0b34-0d6f-472b-a84a-2470456641d8

import Mathlib
import Definitions.hex_d1.hex_79.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlagModelStatement
import Definitions.hex_64.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelCommonRefinementStatement
import Definitions.hex_5c.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundleStatement
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_2a.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelStatementHolds
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace GlobalTheory.CompanionTheory.Ar.FlagModel
theorem _root_.solution {r : ℕ} (b₀ : Fin r → E) (n : ℕ) : flagStep Ω b₀ (min n r) = flagStep Ω b₀ n := by
  unfold flagStep
  congr 2
  ext k
  have := k.2
  simp only [Set.mem_setOf_eq]
  omega
end GlobalTheory.CompanionTheory.Ar.FlagModel

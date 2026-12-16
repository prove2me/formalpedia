-- Prove2me | solution 1 for GlobalTheory.TorRef.asm_isPosFn_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:40:59.126434+00:00
-- url     : https://prove2.me/submissions/899c0234-1c10-4ad9-b11f-0a6dafd854c6

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletionStatement
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationExistsOfComponents
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.TorRef
theorem _root_.solution {H : Host E} {ψ φ : InvFun (𝓞 E)} (a : ℕ) {b : ℕ} (hb : 0 < b) (hψ : IsTame ψ)
    (hφ : IsPosFn H φ) : IsPosFn H (comb a ψ b φ) := by
  intro X _ _ _ _ be hbe hp
  have h1 : 0 ≤ ψ.evalZ be := hψ.2 _ _
  have h2 := hφ X be hbe hp
  show 0 < _ * ψ.evalZ be + _ * φ.evalZ be
  have : (0:ℝ) < b := by exact_mod_cast hb
  positivity
end GlobalTheory.TorRef

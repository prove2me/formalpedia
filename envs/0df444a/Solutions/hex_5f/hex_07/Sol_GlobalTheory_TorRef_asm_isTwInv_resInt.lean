-- Prove2me | solution 1 for GlobalTheory.TorRef.asm_isTwInv_resInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:28.949022+00:00
-- url     : https://prove2.me/submissions/9fa5a358-3a54-4cda-9854-a0c998ebad5e

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletionStatement
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationExistsOfComponents
import Theorems.hex_a9.hex_f3.Thm_GlobalTheory_LocM_InvFun_eval_equiv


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
theorem _root_.solution (H : Host E) (φs : InvFun ℤ) : IsTwInv H (resInt (𝓞 E) φs) := fun σ _ n B => by
  let e : (Fin n → 𝓞 E) ≃ₗ[ℤ] (Fin n → 𝓞 E) := LinearEquiv.piCongrRight fun _ => σ.toAddEquiv.toIntLinearEquiv
  exact φs.eval_equiv e B
end GlobalTheory.TorRef

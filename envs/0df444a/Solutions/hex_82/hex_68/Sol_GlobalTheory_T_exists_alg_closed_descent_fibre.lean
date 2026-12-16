-- Prove2me | solution 1 for GlobalTheory.T.exists_alg_closed_descent_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:16:07.874665+00:00
-- url     : https://prove2.me/submissions/36ec75a2-e37d-40f6-9472-018d36a9b3b4

import Mathlib
import Definitions.hex_d8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedDescentFibre
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_58.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedDescentFibreStatement
import Theorems.hex_19.hex_2c.Thm_GlobalTheory_BdDim_SiegSpec_exists_small_fibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.SiegelToroidalIntegral → ∀ (T : Formalism.L2.Pj.CDVR) (P : Out.PolAV (Sp T.V)) (σ : T.V →+* ℂ) (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (P₀ : Out.PolAV (Sp K)) (P₁ : Out.PolAV (Sp ℂ)) (φ : P₁.A.left ⟶ P.A.left) (φ₀ : P₁.A.left ⟶ P₀.A.left) (n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (r : T.V →+* k), Function.Injective σ → TrLe K n → IsPolFibre σ P P₁ φ → IsPolFibre ι P₀ P₁ φ₀ → ∃ (k₀ : Type) (_ : Field k₀) (_ : IsAlgClosed k₀) (ι₀ : k₀ →+* k) (B : Over (Sp k₀)) (_ : GrpObj B), TrLe k₀ n ∧ IsAbelianScheme B ∧ SameFibre P.A (spMap r) B (spMap ι₀) := by
  first | exact @GlobalTheory.BdDim.SiegSpec.exists_small_fibre | exact GlobalTheory.BdDim.SiegSpec.exists_small_fibre | (intros; apply GlobalTheory.BdDim.SiegSpec.exists_small_fibre <;> assumption)
end _root_.GlobalTheory.T

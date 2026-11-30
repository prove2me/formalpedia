-- Prove2me | solution 1 for GlobalTheory.ThetaFamily.mem_chart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:01:31.990185+00:00
-- url     : https://prove2.me/submissions/368354ed-6eb5-40a8-aa14-35a63d8f2355

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Topology
open Filter
open GlobalTheory GlobalTheory.ThetaFamily
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G}
variable {B : Set (Fin m → ℂ)} {y : (Fin m → ℂ) → (Sp ℂ ⟶ S)} {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)}
  {θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ}
namespace GlobalTheory.ThetaFamily
theorem _root_.solution {x : Sp ℂ ⟶ G.left} {u : Sp ℂ ⟶ S} (h : x ≫ G.hom = u) (V : S.Opens) (U : G.left.Opens) :
    ⊤ ≤ x ⁻¹ᵁ (G.hom ⁻¹ᵁ V ⊓ U) ↔ ⊤ ≤ u ⁻¹ᵁ V ∧ ⊤ ≤ x ⁻¹ᵁ U := by
  rw [top_le_preimage_inf, ← top_le_preimage_comp, h]
end GlobalTheory.ThetaFamily

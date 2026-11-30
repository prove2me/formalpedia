-- Prove2me | solution 1 for GlobalTheory.ThetaFamily.isThetaFrame_singleton_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:29:25.784719+00:00
-- url     : https://prove2.me/submissions/ff68aa05-a420-4a02-b6c1-ef48aa149121

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
namespace GlobalTheory.ThetaFamily
theorem _root_.solution {y : (Fin m → ℂ) → (Sp ℂ ⟶ S)}
    {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} {θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ} {b : Fin m → ℂ} :
    IsThetaFrame L {b} y e θ ↔ ∃ fr, IsFibreFrame L (y b) (e b) (θ b) fr := by
  constructor
  · rintro ⟨fr, h1, h2, h3, h4, h5⟩
    exact ⟨fun j z => fr j (b, z), fun j => (h1 j).comp (f := fun z => (b, z)) (by fun_prop) fun z hz => ⟨rfl, hz⟩,
      fun j z => h2 j b z rfl, fun j j' z => h3 j j' b z rfl, fun j => h4 j b rfl, h5 b rfl⟩
  · rintro ⟨fr, h1, h2, h3, h4, h5⟩
    refine ⟨fun j bz => fr j bz.2, fun j => (h1 j).comp (f := Prod.snd) (by fun_prop) ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨_, z⟩ ⟨rfl, hz⟩; exact hz
    · rintro j _ z rfl; exact h2 j z
    · rintro j j' _ z rfl; exact h3 j j' z
    · rintro j _ rfl; exact h4 j
    · rintro _ rfl; exact h5
end GlobalTheory.ThetaFamily

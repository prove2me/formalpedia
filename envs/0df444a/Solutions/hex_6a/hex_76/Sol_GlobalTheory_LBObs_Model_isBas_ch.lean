-- Prove2me | solution 1 for GlobalTheory.LBObs.Model.isBas_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:13:39.61674+00:00
-- url     : https://prove2.me/submissions/b99a23c5-551c-4a20-ad68-9484da9a313f

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
variable {X : Scheme.{0}} {C : Type} [Category.{0} C]
namespace GlobalTheory.LBObs.Model
theorem _root_.solution {L : LB X} (hL : L.IsLB) : IsBas (opOf (chG L)) := by
  have k : ∀ (x : X) (U : X.Opens), x ∈ U → ∃ t : Ch L, x ∈ opOf (chG L) t ∧ opOf (chG L) t ≤ U := fun x U hx ↦ by
    obtain ⟨m, hm⟩ := LB.mem_of_cover hL x
    obtain ⟨_, ⟨W, hW, rfl⟩, h1, h2⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ ((U ⊓ L.U m : X.Opens) : Set X) from ⟨hx, hm⟩)
        (U ⊓ L.U m).isOpen
    exact ⟨⟨(⟨W, hW⟩, m), fun y hy ↦ (h2 hy).2⟩, h1, fun y hy ↦ (h2 hy).1⟩
  refine ⟨k, fun t₁ t₂ x U hx h₁ h₂ ↦ ?_⟩
  obtain ⟨t, h1, h2⟩ := k x (opOf (chG L) t₁ ⊓ opOf (chG L) t₂ ⊓ U) ⟨⟨h₁, h₂⟩, hx⟩
  exact ⟨t, ⟨homOfLE (h2.trans (inf_le_left.trans inf_le_left))⟩, ⟨homOfLE (h2.trans (inf_le_left.trans inf_le_right))⟩,
    h1, h2.trans inf_le_right⟩
end GlobalTheory.LBObs.Model

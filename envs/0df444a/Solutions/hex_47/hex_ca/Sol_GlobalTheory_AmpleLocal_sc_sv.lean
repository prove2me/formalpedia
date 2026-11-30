-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.sc_sv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:50:50.888833+00:00
-- url     : https://prove2.me/submissions/eccb1e1c-3630-4e68-b7d6-6fa3407ebb9e

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_56.hex_fd.Thm_GlobalTheory_AmpleLocal_reg_gs
import Theorems.hex_70.hex_b8.Thm_GlobalTheory_AmpleLocal_sec_tr
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_AmpleLocal_reg_congr
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}
variable {γ : Y → P.ι} (hγ : ∀ y, y ∈ P.U (γ y))
include hγ
omit hγ
variable {ι : Type} {U : ι → Y.Opens} {G : ι → Fn Y} {N : ℕ} {κ : ι → P.ι} {c : Y → ι}
  (hκ : ∀ i, U i ≤ P.U (κ i)) (hc : ∀ y, y ∈ U (c y))
  (hg : ∀ i y, y ∈ U i → (gm (𝟙 Y) y _ (P.g (κ i) (κ (c y)))).val = G i y ^ N)
include hκ hc hg
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (s : LB.Sec P) : Sc U G ⊤ N (sv (fun y => κ (c y)) s) := fun i =>
  reg_congr (reg_mono (inf_le_right.trans (hκ i)) (reg_gs (𝟙 Y) _ (s.f (κ i)))) fun y hy => by
    rw [sec_tr s y (hκ i hy.2) (hκ _ (hc y)), hg i y hy.2]
    rfl
end GlobalTheory.AmpleLocal

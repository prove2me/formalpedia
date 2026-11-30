-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.gen_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:59:41.472036+00:00
-- url     : https://prove2.me/submissions/e2289684-85d7-4cea-b888-250097d588e1

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_85.hex_52.Thm_GlobalTheory_AmpleLocal_reg_pull
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_AmpleLocal_pb_inj
import Theorems.hex_44.hex_00.Thm_GlobalTheory_AmpleLocal_reg_mono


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
variable (h : Y ⟶ Z) [IsOpenImmersion h]
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {V : Y.Opens} {S : Set (Fn Z)} (hS : Gen V (pb h '' S)) : Gen (h ''ᵁ V) S := by
  intro F hF
  obtain ⟨b, hb, e⟩ := hS _ (reg_mono (h.preimage_image_eq V).ge (reg_pull h hF))
  rw [← RingHom.map_closure] at hb
  obtain ⟨b, hb, rfl⟩ := hb
  refine ⟨b, hb, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact pb_inj h (e y hy)
end GlobalTheory.AmpleLocal

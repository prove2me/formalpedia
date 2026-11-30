-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.Pack.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:19.524825+00:00
-- url     : https://prove2.me/submissions/f671da5b-32bf-4124-b8d6-ec40f6619990

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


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
namespace GlobalTheory.AmpleLocal
namespace Pack
theorem _root_.solution {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z} {W : Z.Opens} {S S' : Set (Fn Z)} (H : Pack U G W S)
    (hS : ∀ x ∈ S, x ∈ Subring.closure S') : Pack U G W S' := by
  obtain ⟨N, hN, M, s, D, hs, hD, cov, aff, gen⟩ := H
  refine ⟨N, hN, M, s, D, hs, hD, cov, aff, fun j => (gen j).mono ?_⟩
  rintro x (hx | hx)
  · exact ⟨x, Subring.closure_mono Set.subset_union_left (hS x hx), fun _ _ => rfl⟩
  · exact ⟨x, Subring.subset_closure (Or.inr hx), fun _ _ => rfl⟩
end Pack
end GlobalTheory.AmpleLocal

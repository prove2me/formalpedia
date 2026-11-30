-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.ev_cmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:18:22.661948+00:00
-- url     : https://prove2.me/submissions/75e557f8-caec-4616-bf98-cb151fc0d23a

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_43.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_MapPartialProd
import Theorems.hex_e3.hex_84.Thm_PositivityTheory_KB_AffineStabilizerVanishing_map_partialProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {G H K Y : Type} [Group G] [Group H] [Group K] [MulAction H Y]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (ρ : G →* H) (f : K →* G) {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) (y : Y) (z : Chn K m) :
    ev ρ F y (cmap f m z) = ev (ρ.comp f) F y z := by
  simp only [cmap, Finsupp.lmapDomain_apply, ev]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  exact Finsupp.sum_congr fun g _ => by simp [MonoidHom.comp_apply, map_partialProd]
end PositivityTheory.KB.AffineStabilizerVanishing

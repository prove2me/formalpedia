-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_ClSch_specMap_chartVal_away__cb71b8d1b955
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:17.50549+00:00
-- url     : https://prove2.me/submissions/8c5366c2-f78e-4cfe-bb11-479339afd57a

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_ea.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_awayMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {f g y : rees o x} {d e : ℕ} (hf : f ∈ grading o x d) (hd : 0 < d)
    (hg : g ∈ grading o x e) (hy : y = f * g) (hu : IsUnit (ev f)) (hv : IsUnit (ev y)) :
    Spec.map (CommRingCat.ofHom (chartVal f hu)) ≫ Proj.awayι (grading o x) f hf hd =
      Spec.map (CommRingCat.ofHom (chartVal y hv)) ≫ Proj.awayι (grading o x) y
        (hy ▸ SetLike.mul_mem_graded hf hg) (hd.trans_le (d.le_add_right e)) := by
  rw [← Proj.SpecMap_awayMap_awayι (grading o x) hf hd hg hy, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp]
  congr 3
  ext z
  exact (chartVal_awayMap hf hg hy hu hv z).symm
end GlobalTheory.CompanionTheory.Ar.ClSch

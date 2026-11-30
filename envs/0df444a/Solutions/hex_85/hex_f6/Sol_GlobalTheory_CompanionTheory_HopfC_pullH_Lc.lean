-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.pullH_Lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:13.884146+00:00
-- url     : https://prove2.me/submissions/0ef3426d-eea6-4f4e-9be4-5d14261dcb4b

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_e4.hex_1d.Thm_GlobalTheory_CompanionTheory_HopfC_HH_mk_surjective
import Theorems.hex_cf.hex_33.Thm_GlobalTheory_CompanionTheory_HopfC_Lc_mk
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_CompanionTheory_HopfC_pullback_cup1
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_CompanionTheory_HopfC_pullH_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F} {D : Type} [Category.{0} D] {G : D ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution (m : CoefMap (RingHom.id R) F G) (n : ℕ) (x : HH F 1) (z : HH F n) :
    pullH m (n + 1) (Lc F n x z) = Lc G n (pullH m 1 x) (pullH m n z) := by
  obtain ⟨x, rfl⟩ := HH.mk_surjective F 1 x
  obtain ⟨z, rfl⟩ := HH.mk_surjective F n z
  rw [Lc_mk, pullH_mk, pullH_mk, pullH_mk, Lc_mk]
  congr 1
  exact Subtype.ext (pullback_cup1 m n x.1 z.1)
end GlobalTheory.CompanionTheory.HopfC

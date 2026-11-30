-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.bv_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:22:20.759278+00:00
-- url     : https://prove2.me/submissions/05ea3927-7fbb-49f6-9381-ffe7946bc534

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_48.hex_44.Thm_GlobalTheory_CompanionTheory_HopfC_pr_apply
import Theorems.hex_ca.hex_e8.Thm_GlobalTheory_CompanionTheory_HopfC_bv_apply
import Theorems.hex_cb.hex_e9.Thm_GlobalTheory_CompanionTheory_HopfC_tmap_tmap
import Theorems.hex_2b.hex_ae.Thm_GlobalTheory_CompanionTheory_HopfC_mp_push
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp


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
variable {F}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {N N' p q : ℕ} (ρ₁ : Fin (N + 1) →o Fin (p + 1)) (ρ₂ : Fin (N + 1) →o Fin (q + 1))
    (e : Fin (N' + 1) →o Fin (N + 1)) (w : Cn (box F) N') :
    bv F ρ₁ ρ₂ (pr (box F) e w) = bv F (ρ₁.comp e) (ρ₂.comp e) w := by
  funext a b
  rw [bv_apply, bv_apply, pr_apply]
  refine (tmap_tmap _ _ _ _ (w (bichain (ρ₁.comp e) (ρ₂.comp e) a b))).trans ?_
  exact congrArg₂ (fun f g ↦ Algebra.TensorProduct.map f g (w (bichain (ρ₁.comp e) (ρ₂.comp e) a b)))
    (mp_push a _ _) (mp_push b _ _)
end GlobalTheory.CompanionTheory.HopfC

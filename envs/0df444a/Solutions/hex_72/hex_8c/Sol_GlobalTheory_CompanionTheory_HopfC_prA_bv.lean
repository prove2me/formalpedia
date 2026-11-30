-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.prA_bv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:38:18.934672+00:00
-- url     : https://prove2.me/submissions/7b674080-a145-4941-a153-49a36e69d6ed

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_ca.hex_e8.Thm_GlobalTheory_CompanionTheory_HopfC_bv_apply
import Theorems.hex_79.hex_60.Thm_GlobalTheory_CompanionTheory_HopfC_prA_apply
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
theorem _root_.solution {N p p' q : ℕ} (ρ₁ : Fin (N + 1) →o Fin (p + 1)) (ρ₂ : Fin (N + 1) →o Fin (q + 1))
    (e : Fin (p + 1) →o Fin (p' + 1)) (w : Cn (box F) N) :
    prA F e (bv F ρ₁ ρ₂ w) = bv F (e.comp ρ₁) ρ₂ w := by
  funext a b
  rw [prA_apply, bv_apply, bv_apply]
  refine (tmap_tmap _ _ _ _ (w (bichain (e.comp ρ₁) ρ₂ a b))).trans ?_
  exact congrArg₂ (fun f g ↦ Algebra.TensorProduct.map f g (w (bichain (e.comp ρ₁) ρ₂ a b)))
    (mp_push a _ _) (AlgHom.id_comp _)
end GlobalTheory.CompanionTheory.HopfC

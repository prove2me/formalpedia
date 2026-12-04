-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.not_exists_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:54:00.721794+00:00
-- url     : https://prove2.me/submissions/acb2bf35-5bc7-46de-8281-56f543ad657b

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_28.hex_15.Thm_GlobalTheory_AbLaw_LbSheafModel_bijective_app
import Theorems.hex_d9.hex_1e.Thm_GlobalTheory_AbLaw_lbSheaf_exists_iso_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution [Nonempty X] (F : X.Modules) (hF : ∀ V, Subsingleton Γ(F, V)) :
    ¬ ∃ M : LB X, M.IsLB ∧ Nonempty (lbSheaf M ≅ F) := by
  rw [lbSheaf.exists_iso_iff]
  intro h
  obtain ⟨U, hx, ⟨e⟩⟩ := h (Classical.arbitrary X)
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : Nonempty (⊤ : U.toScheme.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  have : Subsingleton Γ(F.restrict U.ι, ⊤) := hF _
  have : Subsingleton Γ(U.toScheme, ⊤) := (bijective_app e ⊤).1.subsingleton
  exact not_subsingleton _ this
end GlobalTheory.AbLaw.LbSheafModel

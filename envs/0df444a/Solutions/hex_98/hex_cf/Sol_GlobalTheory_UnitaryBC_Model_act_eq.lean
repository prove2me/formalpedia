-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.Model.act_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:16:34.081939+00:00
-- url     : https://prove2.me/submissions/73a4062f-1312-4f73-be7f-13156c8d9001

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ H W}
namespace GlobalTheory.UnitaryBC.Model
theorem _root_.solution (e : (Representation.trivial ℂ H ℂ).Equiv ρ) (g : H) (v : W) : ρ g v = v := by
  obtain ⟨c, rfl⟩ := e.toLinearEquiv.surjective v
  exact (LinearMap.congr_fun (e.isIntertwining' g) c).symm
end GlobalTheory.UnitaryBC.Model

-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.Model.cEmb_rot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:29:01.926177+00:00
-- url     : https://prove2.me/submissions/3c5b181a-3d4d-429a-acfe-6b1d4f51da4b

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_b4.hex_25.Thm_GlobalTheory_UnitaryBC_Model_coord_expU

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
namespace GlobalTheory.UnitaryBC.Model
theorem _root_.solution (τ τ' : E →+* ℂ) (θ : ℝ) :
    (cEmb τ' (rot τ θ)).val 0 0 = Complex.exp (coord τ' (atEmb τ (θ * Complex.I))) := by
  rw [← coord_expU]
  exact congrArg (coord τ') (congrArg (fun x : GL (Fin 1) (Cinf E) => x.val 0 0)
    (pInf_infGL (CG.oneByOne (expU (atEmb τ (θ * Complex.I))))))
end GlobalTheory.UnitaryBC.Model

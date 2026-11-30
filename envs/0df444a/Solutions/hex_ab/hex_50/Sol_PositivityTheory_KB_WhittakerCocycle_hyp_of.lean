-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.hyp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:50:35.345368+00:00
-- url     : https://prove2.me/submissions/e3b731ab-3342-49a6-b0a9-e64365ad6fad

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_c7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_BfDep
import Definitions.hex_19.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_EvEqLc
import Definitions.hex_f5.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivDelG
import Definitions.hex_a8.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivCongrNhds
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Definitions.hex_cc.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ActHomApply
import Theorems.hex_dc.hex_37.Thm_PositivityTheory_KB_WhittakerCocycle_actHom_inv
import Theorems.hex_11.hex_c1.Thm_PositivityTheory_KB_WhittakerCocycle_pos_open_convex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.WhittakerCocycle
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {Ht : Gp L N → ℝ} (P : PU L N Ht) : Hyp (Pos L N) (actHom L N) P.φ where
  isOpen := (pos_open_convex L N).1
  convex := (pos_open_convex L N).2
  mapsTo g _ hh := actL_pos (emb L N g) hh
  smooth := P.smooth
  locFin := by
    have e : (fun γ : Gm L N => {h : Pos L N | P.φ (actHom L N γ⁻¹ h) ≠ 0}) =
        fun γ => {h : Pos L N | P.φ (actL (emb L N γ)⁻¹ h.1) ≠ 0} := by
      funext γ
      simp only [actHom_inv]
    rw [e]
    exact P.locFin
  sum_one h hh := by
    simp only [actHom_inv]
    exact P.sum_one h hh
end PositivityTheory.KB.WhittakerCocycle

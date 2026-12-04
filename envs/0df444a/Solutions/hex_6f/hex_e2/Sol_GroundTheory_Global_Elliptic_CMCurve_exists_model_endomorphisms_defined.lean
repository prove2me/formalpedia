-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.CMCurve.exists_model_endomorphisms_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:02:19.275557+00:00
-- url     : https://prove2.me/submissions/b7b035e9-a6d3-4ed1-9d03-275d69a362d9

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Theorems.hex_02.hex_9f.Thm_GroundTheory_Global_Elliptic_exists_isogeny_map_eq_of_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
namespace CMCurve
theorem _root_.solution (E : CMCurve K) :
    ∃ (W : WeierstrassCurve K⟮E.curve.j⟯) (_ : W.IsElliptic) (C : VariableChange ℂ),
      C • W.baseChange ℂ = E.curve ∧
        ∀ ψ : Isogeny (W.baseChange ℂ) (W.baseChange ℂ),
          ∃ φ : Isogeny W W, φ.map (algebraMap K⟮E.curve.j⟯ ℂ) = ψ := by
  classical
  set W := WeierstrassCurve.ofJ (⟨E.curve.j, mem_adjoin_simple_self K _⟩ : K⟮E.curve.j⟯)
  have hj : (W.baseChange ℂ).j = E.curve.j := by
    show (W.map (algebraMap K⟮E.curve.j⟯ ℂ)).j = _
    rw [map_j, ofJ_j]
    rfl
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ hj
  refine ⟨W, inferInstance, C, hC, fun ψ ↦ ?_⟩
  exact exists_isogeny_map_eq_of_cm hK K⟮E.curve.j⟯ W ⟨(vcEndEquiv C hC).trans E.endIso.some⟩ ψ
end CMCurve
end GroundTheory.Global.Elliptic

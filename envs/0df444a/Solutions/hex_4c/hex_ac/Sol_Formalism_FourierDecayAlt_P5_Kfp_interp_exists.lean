-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.interp_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:24:31.150922+00:00
-- url     : https://prove2.me/submissions/f11b88d5-08c9-4584-b91d-784eec0c5a75

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution {ι : Type} [Fintype ι] (node : ι → ℂ) (hinj : Function.Injective node) (f : ι → ℂ)
    (hf : ∀ i, 0 < f i) (E : Finset ℂ) :
    ∃ p : Polynomial ℂ, (∀ i, p.eval (node i) = f i) ∧ ∀ μ ∈ E, 0 < p.eval μ := by
  classical
  let s : Finset ℂ := Finset.univ.image node ∪ E
  let val : ℂ → ℂ := fun μ => if h : ∃ i, node i = μ then f h.choose else 1
  refine ⟨Lagrange.interpolate s id val, ?_, ?_⟩
  · intro i
    have hi : node i ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    show Polynomial.eval (id (node i)) (Lagrange.interpolate s id val) = f i
    rw [Lagrange.eval_interpolate_at_node val (Set.injOn_id _) hi]
    have hex : ∃ j, node j = node i := ⟨i, rfl⟩
    simp only [val, id, dif_pos hex]
    rw [hinj hex.choose_spec]
  · intro μ hμ
    show 0 < Polynomial.eval (id μ) (Lagrange.interpolate s id val)
    rw [Lagrange.eval_interpolate_at_node val (Set.injOn_id _) (Finset.mem_union_right _ hμ)]
    simp only [val]
    split_ifs with h
    · exact hf _
    · exact one_pos
end Formalism.FourierDecayAlt.P5.Kfp

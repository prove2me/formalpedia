-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_standard_degree_f76fc388e840
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:41:52.764259+00:00
-- url     : https://prove2.me/submissions/fc130ac9-eb87-4cce-b3cb-37effb9242cc

import Mathlib
import Definitions.hex_fe.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ScaledExample
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSubLattice
import Definitions.hex_d6.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeBasisExists
import Definitions.hex_61.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualEmbBijective
import Definitions.hex_e9.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopLatticeChange
import Theorems.hex_66.hex_35.Thm_P2M_GroundTheory_Heights__Heights_TopDualLatticeChange_gramAt_one_single_811ed99ef761

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo NumberField Matrix
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualLatticeChange
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
namespace GroundTheory.Heights₂.Heights.TopDualLatticeChange
theorem _root_.solution : (HermLattice.standard K i).degree = 0 := by
  have hinf : (HermLattice.standard K i).lattice ⊓
      (Submodule.span K (Set.range fun j : Fin i => (Pi.single j 1 : Fin i → K))).restrictScalars (𝓞 K) =
      (HermLattice.standard K i).lattice :=
    inf_eq_left.mpr (Submodule.span_le_restrictScalars (𝓞 K) K _)
  simp only [HermLattice.degree, subDegree, hinf]
  have hstd : (HermLattice.standard K i).metric = fun _ => 1 := rfl
  simp only [hstd, gramAt_one_single, Matrix.det_one, Complex.one_re, Real.log_one,
    Finset.sum_const_zero, mul_zero, sub_zero, genIndex]
  show Real.log (((HermLattice.standard K i).lattice.toAddSubgroup.relIndex
    (HermLattice.standard K i).lattice.toAddSubgroup : ℝ) /
      ((HermLattice.standard K i).lattice.toAddSubgroup.relIndex
        (HermLattice.standard K i).lattice.toAddSubgroup : ℝ)) = 0
  simp [AddSubgroup.relIndex_self]
end GroundTheory.Heights₂.Heights.TopDualLatticeChange

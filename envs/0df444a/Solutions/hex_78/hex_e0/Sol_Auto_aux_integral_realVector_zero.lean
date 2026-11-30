-- Prove2me | solution 1 for Auto.aux_integral_realVector_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:24:27.787435+00:00
-- url     : https://prove2.me/submissions/0fc13b3e-6034-4398-aa6b-c1128cdd7709

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (f : RealVector 0 → ℝ) :
    (∫ p : RealVector 0, f p) = f default := by
  rw [integral_unique]
  have hvolume : (volume : Measure (RealVector 0)).real Set.univ = 1 := by
    rw [Measure.volume_pi_eq_dirac]
    simp
  rw [hvolume, one_smul]
  congr 1
  exact Subsingleton.elim _ _
end Auto

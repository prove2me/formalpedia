-- Prove2me | solution 1 for GlobalTheory.StabCosets.gaussAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:31.253086+00:00
-- url     : https://prove2.me/submissions/c28aabe0-6565-4d46-a670-24b88e0a2043

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_StabCosets_fmat_mulVec
import Theorems.hex_58.hex_60.Thm_GlobalTheory_StabCosets_uMat_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
variable {I}
theorem solution {γ a} (h : IsImage I γ a) (y : Fin I.n → I.E) (g : I.GA) :
    gaussAt I (γ *ᵥ y) (a * g) = gaussAt I y g := by
  have hmem : ∀ h' : I.Gf, (γ *ᵥ y ∈ lamX I (1, a.2 * h') ↔ y ∈ lamX I (1, h')) := by
    intro h'
    rw [(GlobalTheory.PointLattice.lamX_selfDual I _).1, (GlobalTheory.PointLattice.lamX_selfDual I _).1]
    have e1 : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) ((γ *ᵥ y) i)) = I.fmat a.2 *ᵥ afVec I y :=
      (fmat_mulVec h y).symm
    have e2 : I.fmat ((1, a.2 * h') : I.GA).2⁻¹ * I.fmat a.2 = I.fmat ((1, h') : I.GA).2⁻¹ := by
      show I.fmat (a.2 * h')⁻¹ * I.fmat a.2 = I.fmat h'⁻¹
      simp only [AutInst.fmat, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc,
        Subgroup.coe_inv, Units.inv_mul, Matrix.mul_one]
    rw [e1, Matrix.mulVec_mulVec, e2]
    rfl
  unfold gaussAt
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [← uMat_mulVec h y v, Prod.fst_mul, Pi.mul_apply]
    congr 2
    show ((((a.1 v * g.1 v : Formalism.REAL.UJ (I.ε v)) : (Matrix (Fin I.n) (Fin I.n) ℂ)ˣ) :
      Matrix (Fin I.n) (Fin I.n) ℂ))⁻¹ *ᵥ (uMat (a.1 v) *ᵥ infVec I v y) = (uMat (g.1 v))⁻¹ *ᵥ infVec I v y
    rw [Subgroup.coe_mul, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · by_cases hy : y ∈ lamX I (1, g.2)
    · have h1 : a.2 * g.2 ∈ {h' : I.Gf | γ *ᵥ y ∈ lamX I (1, h')} := (hmem g.2).2 hy
      have h2 : g.2 ∈ {h' : I.Gf | y ∈ lamX I (1, h')} := hy
      simp only [Prod.snd_mul, Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply]
    · have h1 : a.2 * g.2 ∉ {h' : I.Gf | γ *ᵥ y ∈ lamX I (1, h')} := fun h0 => hy ((hmem g.2).1 h0)
      have h2 : g.2 ∉ {h' : I.Gf | y ∈ lamX I (1, h')} := hy
      simp only [Prod.snd_mul, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

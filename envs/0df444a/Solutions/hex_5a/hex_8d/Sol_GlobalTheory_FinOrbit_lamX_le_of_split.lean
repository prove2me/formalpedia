-- Prove2me | solution 1 for GlobalTheory.FinOrbit.lamX_le_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:38:53.294476+00:00
-- url     : https://prove2.me/submissions/c4378aa1-0e25-438b-89c3-1cf53cf6f7f5

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_6e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbedding
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSplitUnitVectorOrthComplement
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectors
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_StabUnfold_adelicLattice_split
import Theorems.hex_bf.hex_14.Thm_GlobalTheory_StabUnfold_afVec_mulVec_eq_afMat_mulVec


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
noncomputable section
open GlobalTheory GlobalTheory.FinOrbit
variable (I : AutInst) (s : Bool) (x : Fin I.n → I.E) {m : ℕ} (A : Matrix (Fin I.n) (Fin m) I.E)
namespace GlobalTheory.FinOrbit
theorem _root_.solution (D : Sib I) (A : Matrix (Fin I.n) (Fin D.n) I.E) (xf : I.Gf) (hP : IsPerp D s x A xf)
    (jf : D.inst.Gf →* I.Gf) (hj : IsFinEmb D x A jf) (c : D.inst.Gf) (w : Fin D.n → I.E)
    (hw : w ∈ lamX D.inst (1, c)) : x ∈ lamX I (1, jf c * xf) ∧ A *ᵥ w ∈ lamX I (1, jf c * xf) := by
  have hmem := fun (y : Fin I.n → I.E) (g : I.Gf) => (GlobalTheory.PointLattice.lamX_selfDual I (1, g)).1 y

  have hfix : I.fmat (jf c)⁻¹ *ᵥ afVec I x = afVec I x := by
    have h := (hj c⁻¹).1
    rwa [map_inv] at h
  have hact : I.fmat (jf c)⁻¹ * afMat I A = afMat I A * D.inst.fmat c⁻¹ := by
    have h := (hj c⁻¹).2
    rwa [map_inv] at h
  have hsplit : ∀ z, I.fmat (jf c * xf)⁻¹ *ᵥ z = I.fmat xf⁻¹ *ᵥ (I.fmat (jf c)⁻¹ *ᵥ z) := fun z => by
    rw [_root_.mul_inv_rev, Matrix.mulVec_mulVec]
    rfl
  have hx1 : I.fmat xf⁻¹ *ᵥ afVec I x ∈ I.Lf := (hmem x xf).1 hP.2.2.2.2.1
  constructor
  · rw [hmem]
    show I.fmat (jf c * xf)⁻¹ *ᵥ afVec I x ∈ I.Lf
    rw [hsplit, hfix]
    exact hx1
  · rw [hmem]
    show I.fmat (jf c * xf)⁻¹ *ᵥ afVec I (A *ᵥ w) ∈ I.Lf
    have hw' : D.inst.fmat c⁻¹ *ᵥ afVec D.inst w ∈ D.inst.Lf :=
      ((GlobalTheory.PointLattice.lamX_selfDual D.inst (1, c)).1 w).1 hw
    rw [hsplit]
    apply (adelicLattice_split I D s x A xf hP _).2
    refine ⟨0, (IntAf I.F I.E).zero_mem, D.inst.fmat c⁻¹ *ᵥ afVec D.inst w, hw', ?_⟩
    rw [zero_smul, zero_add, afVec_mulVec_eq_afMat_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hact]
    rfl
end GlobalTheory.FinOrbit

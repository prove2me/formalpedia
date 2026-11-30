-- Prove2me | solution 1 for Formalism.L2.G.Pend.kron_inv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:50:43.975789+00:00
-- url     : https://prove2.me/submissions/add7af64-7221-4a93-bf46-3e694e51d56e

import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.L2.G.Pend Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Matrix Kronecker

theorem aux_mAt_mul {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
    (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (A B : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) :
    mAt X Kc j v s (A * B) = mAt X Kc j v s A * mAt X Kc j v s B := by
  unfold mAt
  rw [Matrix.map_mul, Matrix.submatrix_mul_equiv]

theorem aux_mAt_one {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
    (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : mAt X Kc j v s 1 = 1 := by
  unfold mAt
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.submatrix_one_equiv]

theorem aux_gl {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
    (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (g : GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) :
    mAt X Kc j v s (g : Matrix _ _ _) * mAt X Kc j v s ((g⁻¹ : GL _ _) : Matrix _ _ _) = 1 ∧
    mAt X Kc j v s ((g⁻¹ : GL _ _) : Matrix _ _ _) * mAt X Kc j v s (g : Matrix _ _ _) = 1 := by
  constructor
  · rw [← aux_mAt_mul, Units.mul_inv, aux_mAt_one]
  · rw [← aux_mAt_mul, Units.inv_mul, aux_mAt_one]

theorem aux_PP {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
    (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (φ : Frm X j La La') (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Pi Kc φ v s * Pf Kc φ v s = 1 := by
  unfold Formalism.L2.G.Pend.Pi Formalism.L2.G.Pend.Pf
  split_ifs
  · exact (aux_gl X Kc j v s (φ.g v)).1
  · rw [← Matrix.transpose_mul, (aux_gl X Kc j v s (φ.g v)).1, Matrix.transpose_one]

theorem aux_QQ {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
    (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (φ : Frm X j La La') (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    Qi Kc φ v s * Qf Kc φ v s = 1 := by
  unfold Formalism.L2.G.Pend.Qi Formalism.L2.G.Pend.Qf
  split_ifs
  · rw [← Matrix.transpose_mul, (aux_gl X Kc (j+1) v s (φ.g' v)).1, Matrix.transpose_one]
  · exact (aux_gl X Kc (j+1) v s (φ.g' v)).1

theorem aux_kron {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
    (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (φ : Frm X j La La') (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (Pi Kc φ v s ⊗ₖ Qi Kc φ v s) * (Pf Kc φ v s ⊗ₖ Qf Kc φ v s) = 1 := by
  rw [← Matrix.mul_kronecker_mul, aux_PP, aux_QQ, Matrix.one_kronecker_one]

theorem aux_comp {σ K τ : Type} [Fintype σ] [DecidableEq σ] [Field K] (a : σ → MvPowerSeries τ K) (ha : MvPowerSeries.HasSubst a)
    (c : σ → K) : MvPowerSeries.subst a (∑ y, MvPowerSeries.C (c y) * MvPowerSeries.X y) = ∑ y, MvPowerSeries.C (c y) * a y := by
  rw [← MvPowerSeries.coe_substAlgHom ha, map_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul, MvPowerSeries.coe_substAlgHom ha, MvPowerSeries.subst_X ha]
  congr 1
  rw [← MvPowerSeries.coe_substAlgHom ha, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
  rfl
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
variable {X : Sys p} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ} {La : X.Lt j}
  {La' : X.Lt (j + 1)} (φ : Frm X j La La')
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (Pi Kc φ v s ⊗ₖ Qi Kc φ v s) * (Pf Kc φ v s ⊗ₖ Qf Kc φ v s) = 1  := by
  exact aux_kron X Kc j _ _ φ v s


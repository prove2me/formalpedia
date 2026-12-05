-- Prove2me | solution 1 for GlobalTheory.TopSpan.avg_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:41:36.039176+00:00
-- url     : https://prove2.me/submissions/63640d45-ba51-49c7-bf55-e32a6e9b2d69

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_ce.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AvgLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.TopSpan
open Classical
theorem solution (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (G : Type) [Group G]
    (r : Representation K G V) (P : Subgroup G) [Fintype P] (ψ : P →* Kˣ) (f : V) (h : P) :
    r h ((Nat.card P : K)⁻¹ • ∑ p : P, ((ψ p⁻¹ : Kˣ) : K) • r p f) =
      ((ψ h : Kˣ) : K) • ((Nat.card P : K)⁻¹ • ∑ p : P, ((ψ p⁻¹ : Kˣ) : K) • r p f) := by
  have key : ∑ p : P, ((ψ p⁻¹ : Kˣ) : K) • r h (r p f) = ((ψ h : Kˣ) : K) • ∑ p : P, ((ψ p⁻¹ : Kˣ) : K) • r p f := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun p => ?_
    simp only [Equiv.coe_mulLeft, smul_smul, ← Module.End.mul_apply, ← map_mul]
    congr 1
    rw [_root_.mul_inv_rev, map_mul, map_inv, map_inv, ← Units.val_mul]
    congr 1
    rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  rw [map_smul, map_sum, smul_comm]
  simp only [map_smul]
  rw [key]

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Frame.det_frame_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:41.863436+00:00
-- url     : https://prove2.me/submissions/6d6b0fd5-f84a-4688-a1e5-ae78f682d47a

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective
import Definitions.hex_f0.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSymplecticBasisLagrangianBetween
import Definitions.hex_45.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticUnipotentShape
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Theorems.hex_3a.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_exists_seq
import Theorems.hex_69.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_T_fix
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open Filter Topology Matrix Metric GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Frame
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Frame
theorem _root_.solution (L : LogPeriods n a g Λ) (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (Q : PeriodPolydisc n a g) (A T0 : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball 0 1)) (hT0 : Q.IsTau0Ext T0)
    (hTa : ∀ i k, L.T i (bas (.inl k)) = bas (.inl k))
    (hTb : ∀ i j, L.T i (bas (.inr j)) = bas (.inr j) + ∑ k, Q.B i j k • bas (.inl k))
    (hAP : ∀ w ∈ logCover L.a_le, ∀ i k, L.P w (bas (.inl i)) k = A (expCover a w) i k)
    (hQP : ∀ w ∈ logCover L.a_le, ∀ j,
      L.P w (bas (.inr j)) = ∑ k, Q.τ w j k • L.P w (bas (.inl k))) :
    (A 0).det ≠ 0 := by
  obtain ⟨u, hu, hlim⟩ := exists_seq L.a_le
  have h0 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) 1 := mem_ball_self one_pos
  have hAc : ∀ i j, ContinuousAt (fun z => A z i j) 0 := fun i j =>
    (hA i j).continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
  have hTc : ∀ i j, ContinuousAt (fun z => T0 z i j) 0 := fun i j =>
    (hT0.1 i j 0 h0).continuousAt
  have key : ∀ x : L.W, ∃ c : Fin g → ℂ, L.s x 0 = c ᵥ* A 0 := by
    intro x
    set cu : Fin g → ℤ := fun i => bas.repr x (.inl i) with hcu
    set cv : Fin g → ℤ := fun j => bas.repr x (.inr j) with hcv
    have hx : (x : Λ) = ∑ i, cu i • bas (.inl i) + ∑ j, cv j • bas (.inr j) := by
      conv_lhs => rw [← bas.sum_repr (x : Λ)]
      rw [Fintype.sum_sum_type]
    have hBv : ∀ i k, ∑ j, cv j * Q.B i j k = 0 := by
      intro i k
      have h := T_fix L i x
      rw [hx] at h
      simp only [map_add, map_sum, map_zsmul, hTa, hTb, smul_add, Finset.sum_add_distrib] at h
      have h' : ∑ j, cv j • ∑ l, Q.B i j l • bas (.inl l) = 0 := by
        exact add_eq_left.1 (add_left_cancel h)
      have h2 := congrArg (bas.coord (.inl k)) h'
      simpa [Finsupp.single_apply, Module.Basis.coord_apply] using h2
    have hpt : ∀ w ∈ logCover L.a_le, ∀ m, L.s x (expCover a w) m =
        ∑ k, ((cu k : ℂ) + ∑ j, (cv j : ℂ) * T0 (expCover a w) j k) * A (expCover a w) k m := by
      intro w hw m
      have e2 : ∀ k, ∑ j, (cv j : ℂ) * T0 (expCover a w) j k = ∑ j, (cv j : ℂ) * Q.τ w j k := by
        intro k
        have hj : ∀ j, T0 (expCover a w) j k = Q.τ w j k -
            ∑ i : Fin a, (w (Fin.castLE Q.a_le i) / (2 * Real.pi * Complex.I)) * (Q.B i j k : ℂ) := by
          intro j
          rw [← hT0.2 w hw]
          simp [PeriodPolydisc.tau0, Matrix.sub_apply, Matrix.sum_apply]
        simp only [hj, mul_sub, Finset.sum_sub_distrib]
        rw [sub_eq_self]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h3 : (∑ j, (cv j : ℂ) * (Q.B i j k : ℂ)) = 0 := by exact_mod_cast hBv i k
        calc _ = (w (Fin.castLE Q.a_le i) / (2 * Real.pi * Complex.I)) *
              ∑ j, (cv j : ℂ) * (Q.B i j k : ℂ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [h3, mul_zero]
      have e1 : L.P w (x : Λ) = ∑ i, cu i • L.P w (bas (.inl i)) +
          ∑ j, cv j • ∑ k, Q.τ w j k • L.P w (bas (.inl k)) := by
        conv_lhs => rw [hx]
        simp only [map_add, map_sum, map_zsmul, hQP w hw]
      rw [L.s_eq x w hw, e1]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, hAP w hw,
        Pi.mul_apply, Pi.intCast_apply, add_mul, Finset.sum_add_distrib, e2, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨fun k => (cu k : ℂ) + ∑ j, (cv j : ℂ) * T0 0 j k, ?_⟩
    funext m
    have hF : ContinuousAt (fun z => ∑ k, ((cu k : ℂ) + ∑ j, (cv j : ℂ) * T0 z j k) * A z k m) 0 :=
      tendsto_finset_sum _ fun k _ => ContinuousAt.mul
        (continuousAt_const.add (tendsto_finset_sum _ fun j _ => continuousAt_const.mul (hTc j k)))
        (hAc k m)
    have hs : ContinuousAt (fun z => L.s x z m) 0 :=
      (differentiableOn_pi.1 (L.s_hol x) m).continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
    have t1 := hs.tendsto.comp hlim
    have t2 := hF.tendsto.comp hlim
    have h := tendsto_nhds_unique t1 (t2.congr fun t => (hpt (u t) (hu t) m).symm)
    simpa [vecMul, dotProduct] using h
  have hspan : Submodule.span ℂ (Set.range fun x => L.s x 0) ≤ LinearMap.range (A 0).vecMulLinear := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := key x
    exact ⟨c, hc.symm⟩
  rw [L.span] at hspan
  have hsurj : Function.Surjective fun v : Fin g → ℂ => v ᵥ* A 0 := by
    intro y
    obtain ⟨c, hc⟩ := hspan (Submodule.mem_top (x := y))
    exact ⟨c, hc⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.vecMul_surjective_iff_isUnit.1 hsurj)).ne_zero
end GlobalTheory.CompanionTheory.Ar.Flat.Frame

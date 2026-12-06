-- Prove2me | solution 1 for GlobalTheory.T.localFockIntertwiner_adjoint_exchangedPair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:36:12.464941+00:00
-- url     : https://prove2.me/submissions/71e226d3-2105-450a-b240-b9fef030ca07

import Mathlib
import Definitions.hex_8a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPair
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_df.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPairStatement
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH
import Theorems.hex_73.hex_78.Thm_CCRuleCW_lie_smul
import Theorems.hex_50.hex_bb.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_exp_split
import Theorems.hex_5a.hex_b3.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_rep_one
import Theorems.hex_12.hex_74.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_mul
import Theorems.hex_d2.hex_7f.Thm_GlobalTheory_AdjLocIt_conj_trace_of_lie
import Theorems.hex_31.hex_9f.Thm_GlobalTheory_AdjLocIt_cont_rep_exp
import Theorems.hex_48.hex_16.Thm_GlobalTheory_AdjLocIt_continuous_of_adj
import Theorems.hex_94.hex_b1.Thm_GlobalTheory_AdjLocIt_exists_adj
import Theorems.hex_8d.hex_70.Thm_GlobalTheory_AdjLocIt_gram_det_ne
import Theorems.hex_8a.hex_d8.Thm_GlobalTheory_AdjLocIt_inner_rep_exp
import Theorems.hex_b7.hex_9f.Thm_GlobalTheory_AdjLocIt_locS_add
import Theorems.hex_52.hex_86.Thm_GlobalTheory_AdjLocIt_locS_neg
import Theorems.hex_c5.hex_49.Thm_GlobalTheory_AdjLocIt_locS_smul
import Theorems.hex_b1.hex_d7.Thm_GlobalTheory_AdjLocIt_locT_neg
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AdjLocIt_neg_mem_lie
import Theorems.hex_95.hex_1d.Thm_GlobalTheory_AdjLocIt_weak_deriv
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_HolDict_ModelRep_model_rep
import Theorems.hex_72.hex_d3.Thm_GlobalTheory_SmoothCrit_contDiff_expM
import Theorems.hex_b6.hex_a0.Thm_GlobalTheory_SmoothCrit_contDiff_init
import Theorems.hex_42.hex_37.Thm_GlobalTheory_SmoothCrit_v_expand
import Theorems.hex_db.hex_2b.Thm_GlobalTheory_T_fock_sign_transpose_exchanges_local_gl_actions
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_UnitarySmVec_det_unit
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_UnitarySmVec_lie_conj
import Theorems.hex_3b.hex_f9.Thm_PI_UnitaryGroupMassFormula_JCC_Ck_partials_continuous_differentiable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
section GvPairSec
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
end GvPairSec
end Formalism.IndefR.SchurOrthogonalityAlt
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitarySmVec
open Filter Topology
section Lin
variable {n : ℕ} {Hm : Mt n}
end Lin
end GlobalTheory.UnitarySmVec
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitarySmVec
open Filter Topology
section Lin
variable {n : ℕ} {Hm : Mt n}
end Lin
end GlobalTheory.UnitarySmVec
end
end
section
open Matrix
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.SmoothCrit
open GlobalTheory.UnitarySmVec GlobalTheory.HolDict
section Mat
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
theorem contDiff_pr : ∀ {k : ℕ} (Xs : Fin k → Matrix (Fin n) (Fin n) ℂ), ContDiff ℝ ∞ (pr Xs)
  | 0, Xs => by
    have e : pr Xs = fun _ => 1 := funext (pr_zero Xs)
    rw [e]
    exact contDiff_const
  | k + 1, Xs => by
    have e : pr Xs = fun t => pr (Fin.init Xs) (Fin.init t) * NormedSpace.exp (t (Fin.last k) • Xs (Fin.last k)) :=
      funext (pr_succ Xs)
    rw [e]
    exact ((contDiff_pr (Fin.init Xs)).comp contDiff_init).mul
      (contDiff_expM.comp ((contDiff_apply ℝ ℝ (Fin.last k)).smul contDiff_const))
end Mat
end GlobalTheory.SmoothCrit
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitarySmVec
open Filter Topology
section Lin
variable {n : ℕ} {Hm : Mt n}
end Lin
end GlobalTheory.UnitarySmVec
end
end
section
open Matrix
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.SmoothCrit
open GlobalTheory.UnitarySmVec GlobalTheory.HolDict
section Mat
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
theorem coord {Hm : Matrix (Fin n) (Fin n) ℂ} (hu : IsUnit Hm.det) : ∀ {k : ℕ} (Xs : Fin k → Matrix (Fin n) (Fin n) ℂ),
    (∀ j, Xs j ∈ lieH Hm) → ∀ m : Fin k, ∃ Y : (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℂ, ContDiff ℝ ∞ Y ∧
      (∀ t, Y t ∈ lieH Hm) ∧
      ∀ (t : Fin k → ℝ) (s : ℝ), pr Xs (t + s • Pi.single m 1) = pr Xs t * NormedSpace.exp (s • Y t)
  | 0, _, _, m => m.elim0
  | k + 1, Xs, hX, m => by
    refine Fin.lastCases ?_ (fun m' => ?_) m
    · refine ⟨fun _ => Xs (Fin.last k), contDiff_const, fun _ => hX _, fun t s => ?_⟩
      have e1 : Fin.init (t + s • Pi.single (Fin.last k) (1:ℝ)) = Fin.init t := by
        funext j
        simp [Fin.init, Pi.single_apply, Fin.castSucc_ne_last]
      have e2 : (t + s • Pi.single (Fin.last k) (1:ℝ) : Fin (k + 1) → ℝ) (Fin.last k) = t (Fin.last k) + s := by simp
      rw [pr_succ, pr_succ Xs t, e1, e2, add_smul,
        Matrix.exp_add_of_commute _ _ (((Commute.refl (Xs (Fin.last k))).smul_left _).smul_right _), mul_assoc]
    · obtain ⟨Y', hY', hYl, hYe⟩ := coord hu (Fin.init Xs) (fun j => hX _) m'
      refine ⟨fun t => NormedSpace.exp (-(t (Fin.last k) • Xs (Fin.last k))) * Y' (Fin.init t) *
        NormedSpace.exp (t (Fin.last k) • Xs (Fin.last k)), ?_, ?_, ?_⟩
      · have hl : ContDiff ℝ ∞ fun t : Fin (k+1) → ℝ => t (Fin.last k) • Xs (Fin.last k) :=
          (contDiff_apply ℝ ℝ (Fin.last k)).smul contDiff_const
        exact ((contDiff_expM.comp hl.neg).mul (hY'.comp contDiff_init)).mul (contDiff_expM.comp hl)
      · intro t
        have hg := exp_mem hu (hX (Fin.last k)) (t (Fin.last k))
        have := lie_conj hu (hYl (Fin.init t)) hg
        simpa only [Matrix.exp_neg] using this
      · intro t s
        have e1 : Fin.init (t + s • Pi.single (Fin.castSucc m') (1:ℝ)) = Fin.init t + s • Pi.single m' 1 := by
          funext j
          simp [Fin.init, Pi.single_apply]
        have e2 : (t + s • Pi.single (Fin.castSucc m') (1:ℝ) : Fin (k + 1) → ℝ) (Fin.last k) = t (Fin.last k) := by
          simp [Pi.single_apply, (Fin.castSucc_lt_last m').ne']
        rw [pr_succ, pr_succ Xs t, e1, e2, hYe]
        beta_reduce
        rw [Matrix.exp_neg]
        have hgd : IsUnit (NormedSpace.exp (t (Fin.last k) • Xs (Fin.last k))).det :=
          det_unit hu (exp_mem hu (hX (Fin.last k)) (t (Fin.last k)))
        have hgu : IsUnit (NormedSpace.exp (t (Fin.last k) • Xs (Fin.last k))) := (isUnit_iff_isUnit_det _).2 hgd
        set g := NormedSpace.exp (t (Fin.last k) • Xs (Fin.last k))
        rw [show s • (g⁻¹ * Y' (Fin.init t) * g) = g⁻¹ * (s • Y' (Fin.init t)) * g by
            rw [Matrix.mul_smul, Matrix.smul_mul], Matrix.exp_conj' _ _ hgu, mul_assoc, mul_assoc, mul_assoc,
          ← mul_assoc g, mul_nonsing_inv _ hgd, one_mul]
end Mat
end GlobalTheory.SmoothCrit
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitarySmVec
open Filter Topology
section Lin
variable {n : ℕ} {Hm : Mt n}
end Lin
end GlobalTheory.UnitarySmVec
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitarySmVec
open Filter Topology
section Lin
variable {n : ℕ} {Hm : Mt n}
end Lin
end GlobalTheory.UnitarySmVec
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitarySmVec
open Filter Topology
section Lin
variable {n : ℕ} {Hm : Mt n}
end Lin
end GlobalTheory.UnitarySmVec
end
end
section
open Matrix
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.SmoothCrit
open GlobalTheory.UnitarySmVec GlobalTheory.HolDict
section Main
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {Hm : Matrix (Fin n) (Fin n) ℂ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : Type} {v : ι → H} {δ : Matrix (Fin n) (Fin n) ℂ → ι → ι}
theorem crit_nat (hu : IsUnit Hm.det) (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ)
    (ha : ∀ i X Y, v (δ (X + Y) i) = v (δ X i) + v (δ Y i))
    (hs : ∀ i (c : ℝ) X, v (δ ((c : ℂ) • X) i) = (c : ℂ) • v (δ X i))
    (hd : ∀ X, Xᴴ * Hm + Hm * X = 0 → ∀ i, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp (t • X)) (v i)) (v (δ X i)) 0)
    {k : ℕ} (Xs : Fin k → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ j, Xs j ∈ lieH Hm) (N : ℕ) :
    ∀ i, ContDiff ℝ N fun t => σ (pr Xs t) (v i) := by
  choose Y hY hYl hYe using coord hu Xs hX
  induction N with
  | zero =>
    intro i
    simp only [Nat.cast_zero, contDiff_zero]
    exact (hσ.2.2 (v i)).comp_continuous (contDiff_pr Xs).continuous fun t => pr_mem hu Xs hX t
  | succ N ih =>
    intro i
    let D : Fin k → (Fin k → ℝ) → H := fun m t => ∑ a, ∑ c,
      ((Y m t a c).re • σ (pr Xs t) (v (δ (single a c 1) i)) +
        (Y m t a c).im • σ (pr Xs t) (v (δ (Complex.I • single a c 1) i)))
    have hD : ∀ m, ContDiff ℝ N (D m) := by
      intro m
      have he : ∀ a c, ContDiff ℝ ∞ fun t => Y m t a c := fun a c =>
        (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a c)).contDiff.comp (hY m)
      refine ContDiff.sum fun a _ => ContDiff.sum fun c _ => ?_
      exact ((contDiff_infty.1 (Complex.reCLM.contDiff.comp (he a c)) N).smul (ih _)).add
        ((contDiff_infty.1 (Complex.imCLM.contDiff.comp (he a c)) N).smul (ih _))
    have hpart : ∀ y m, HasDerivAt (fun s : ℝ => σ (pr Xs (y + s • Pi.single m (1:ℝ))) (v i)) (D m y) 0 := by
      intro y m
      have e : (fun s : ℝ => σ (pr Xs (y + s • Pi.single m (1:ℝ))) (v i)) =
          fun s => σ (pr Xs y) (σ (NormedSpace.exp (s • Y m y)) (v i)) := by
        funext s
        rw [hYe, hσ.1.2 _ (pr_mem hu Xs hX y) _ (exp_mem hu (hYl m y) s)]
        rfl
      rw [e]
      have h1 : HasDerivAt (fun s : ℝ => σ (pr Xs y) (σ (NormedSpace.exp (s • Y m y)) (v i)))
          (σ (pr Xs y) (v (δ (Y m y) i))) 0 :=
        ((σ (pr Xs y)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd _ (hYl m y) i)
      convert h1 using 1
      show _ = σ (pr Xs y) (v (δ (Y m y) i))
      rw [v_expand ha hs (Y m y) i, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun y => ∑ m, (ContinuousLinearMap.proj m : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (D m y), ?_, fun y => ?_⟩
    · exact ContDiff.sum fun m _ => contDiff_const.smulRight (hD m)
    · exact PI.UnitaryGroupMassFormula.JCC.Ck.partials_continuous_differentiable k H Set.univ _ D isOpen_univ (fun m => (hD m).continuous.continuousOn)
        (fun y _ m => hpart y m) y trivial
end Main
end GlobalTheory.SmoothCrit
end
end
section
open Matrix
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.SmoothCrit
open GlobalTheory.UnitarySmVec GlobalTheory.HolDict
theorem smoothVec_of_closed_family : ∀ (n : ℕ) (Hm : Matrix (Fin n) (Fin n) ℂ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (ι : Type) (v : ι → H) (δ : Matrix (Fin n) (Fin n) ℂ → ι → ι), Hm.det ≠ 0 → Formalism.MainNotions.S.IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ → (∀ i X Y, v (δ (X + Y) i) = v (δ X i) + v (δ Y i)) → (∀ i (c : ℝ) X, v (δ ((c : ℂ) • X) i) = (c : ℂ) • v (δ X i)) → (∀ X, Xᴴ * Hm + Hm * X = 0 → ∀ i, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp (t • X)) (v i)) (v (δ X i)) 0) → ∀ i, Formalism.L2.Theta.SmoothVec {X | Xᴴ * Hm + Hm * X = 0} σ (v i) := by
  intro n Hm H _ _ σ ι v δ hdet hσ ha hs hd i k Xs hX
  have hu : IsUnit Hm.det := isUnit_iff_ne_zero.2 hdet
  exact contDiff_infty.2 fun N => crit_nat hu hσ ha hs hd Xs hX N i
end GlobalTheory.SmoothCrit
end
end
section
open Matrix
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.smoothVectors_of_lie_closed_family : ∀ (n : ℕ) (Hm : Matrix (Fin n) (Fin n) ℂ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (ι : Type) (v : ι → H) (δ : Matrix (Fin n) (Fin n) ℂ → ι → ι), Hm.det ≠ 0 → Formalism.MainNotions.S.IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ → (∀ i X Y, v (δ (X + Y) i) = v (δ X i) + v (δ Y i)) → (∀ i (c : ℝ) X, v (δ ((c : ℂ) • X) i) = (c : ℂ) • v (δ X i)) → (∀ X, Xᴴ * Hm + Hm * X = 0 → ∀ i, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp (t • X)) (v i)) (v (δ X i)) 0) → ∀ i, Formalism.L2.Theta.SmoothVec {X | Xᴴ * Hm + Hm * X = 0} σ (v i) := by
  first | exact @GlobalTheory.SmoothCrit.smoothVec_of_closed_family | exact GlobalTheory.SmoothCrit.smoothVec_of_closed_family | (intros; apply GlobalTheory.SmoothCrit.smoothVec_of_closed_family <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AdjLocIt
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem adj_locIt : ∀ (D : D7) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (τ : D.what₂.Tau) (aS aT : ℚ) (A : LPol W.rank V.rank →ₗ[ℂ] M'.H τ →ₗ[ℂ] M.H τ), LocIt M M' τ aS aT A → ∃ A' : LPol V.rank W.rank →ₗ[ℂ] M.H τ →ₗ[ℂ] M'.H τ, LocIt M' M τ aT aS A' := by
  intro D V W S S' M M' τ aS aT A hA
  obtain ⟨j, hjc, hj⟩ := GlobalTheory.T.fock_sign_transpose_exchanges_local_gl_actions V.rank W.rank (M.ε τ) (M'.ε τ)
  obtain ⟨A', hA'⟩ := exists_adj A j hjc hA.adj
  haveI := (GlobalTheory.HolDict.ModelRep.model_rep D V S M τ).1
  haveI := (GlobalTheory.HolDict.ModelRep.model_rep D W S' M' τ).1
  have hA'r : ∀ Q w y, ⟪y, A' Q w⟫_ℂ = ⟪A (j.symm Q) y, w⟫_ℂ := fun Q w y => by
    rw [← inner_conj_symm, hA' Q w y, inner_conj_symm]
  have hcont : ∀ Q, Continuous (A' Q) := fun Q =>
    continuous_of_adj (A' Q) fun y => ⟨A (j.symm Q) y, fun x => hA'r Q x y⟩
  have hcq : ∀ q : ℚ, starRingEnd ℂ (q : ℂ) = q := fun q => map_ratCast (starRingEnd ℂ) q

  have hsrc : ∀ Y ∈ lieAt W τ, ∀ Q w, HasDerivAt (fun t : ℝ => M'.rep τ (NormedSpace.exp (t • Y)) (A' Q w))
      (A' (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q) w) 0 := by
    intro Y hY Q w
    set Q₂ := locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q
      with hQ₂
    set P₂ := locT (M.ε τ) (M'.ε τ) (M'.fr τ * Y * (M'.fr τ)⁻¹) (j.symm Q) + ((aS : ℂ) * Y.trace) • j.symm Q with hP₂
    have hjP : j P₂ = Q₂ := by
      have hc : starRingEnd ℂ ((aS : ℂ) * Y.trace) = -((aS : ℂ) * Y.trace) := by
        rw [map_mul, hcq, conj_trace_of_lie (gram_det_ne M' τ) hY, mul_neg]
      rw [hP₂, hQ₂, map_add, (hj _).1, hjc, AddEquiv.apply_symm_apply, hc, neg_smul, ← sub_eq_add_neg]
    have hg : Continuous fun t : ℝ => M'.rep τ (NormedSpace.exp (t • Y)) (A' Q₂ w) := cont_rep_exp M' τ hY _
    have hw : ∀ (y : M'.H τ) (t₀ : ℝ), HasDerivAt (fun s : ℝ => ⟪y, M'.rep τ (NormedSpace.exp (s • Y)) (A' Q w)⟫_ℂ)
        ⟪y, M'.rep τ (NormedSpace.exp (t₀ • Y)) (A' Q₂ w)⟫_ℂ t₀ := by
      intro y t₀
      have e : (fun s : ℝ => ⟪y, M'.rep τ (NormedSpace.exp (s • Y)) (A' Q w)⟫_ℂ) =
          fun s : ℝ => ⟪A (j.symm Q) (M'.rep τ (NormedSpace.exp ((-s) • Y)) y), w⟫_ℂ :=
        funext fun s => by rw [inner_rep_exp M' τ hY, hA'r]
      rw [e]
      set y₀ := M'.rep τ (NormedSpace.exp ((-t₀) • Y)) y with hy₀
      have h1 := hA.tgt (-Y) (neg_mem_lie hY) (j.symm Q) y₀
      have hv : -A (locT (M.ε τ) (M'.ε τ) (M'.fr τ * -Y * (M'.fr τ)⁻¹) (j.symm Q) + ((aS : ℂ) * (-Y).trace) • j.symm Q) y₀ =
          A P₂ y₀ := by
        rw [Matrix.mul_neg, Matrix.neg_mul, locT_neg, Matrix.trace_neg, mul_neg, neg_smul, LinearMap.neg_apply, ← neg_add,
          map_neg, LinearMap.neg_apply, neg_neg]
      rw [hv] at h1
      have h2 : HasDerivAt (fun s : ℝ => A (j.symm Q) (M'.rep τ (NormedSpace.exp ((-s) • Y)) y)) (A P₂ y₀) t₀ := by
        have h3 : HasDerivAt (fun s : ℝ => A (j.symm Q) (M'.rep τ (NormedSpace.exp ((s - t₀) • -Y)) y₀)) (A P₂ y₀) t₀ :=
          HasDerivAt.comp_sub_const t₀ t₀ (by rw [sub_self]; exact h1)
        refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        show A (j.symm Q) (M'.rep τ (NormedSpace.exp ((-s) • Y)) y) = A (j.symm Q) (M'.rep τ (NormedSpace.exp ((s - t₀) • -Y)) y₀)
        rw [hy₀, ← ContinuousLinearMap.comp_apply, ← SchurOrthogonalityAlt.rep_mul M' τ (SchurOrthogonalityAlt.gp_exp_mem τ (neg_mem_lie hY) _)
          (SchurOrthogonalityAlt.gp_exp_mem τ hY _)]
        have e2 : NormedSpace.exp ((s - t₀) • -Y) * NormedSpace.exp ((-t₀) • Y) = NormedSpace.exp ((-s) • Y) := by
          rw [smul_neg, ← neg_smul, ← SchurOrthogonalityAlt.gp_exp_split]
          congr 2
          ring
        rw [e2]
      have h4 := h2.inner ℂ (hasDerivAt_const t₀ w)
      simp only [inner_zero_right, zero_add] at h4
      refine h4.congr_deriv ?_
      rw [inner_rep_exp M' τ hY t₀, ← hjP, hA'r, AddEquiv.symm_apply_apply]
    have h5 := weak_deriv (M'.H τ) _ _ hg hw 0
    simpa only [zero_smul, NormedSpace.exp_zero, SchurOrthogonalityAlt.gp_rep_one, ContinuousLinearMap.one_apply] using h5

  have htgt : ∀ X ∈ lieAt V τ, ∀ Q w, HasDerivAt (fun t : ℝ => A' Q (M.rep τ (NormedSpace.exp (t • X)) w))
      (-A' (locT (M'.ε τ) (M.ε τ) (M.fr τ * X * (M.fr τ)⁻¹) Q + ((aT : ℂ) * X.trace) • Q) w) 0 := by
    intro X hX Q w
    set Q₁ := locT (M'.ε τ) (M.ε τ) (M.fr τ * X * (M.fr τ)⁻¹) Q + ((aT : ℂ) * X.trace) • Q with hQ₁
    set P₁ := locS (M.ε τ) (M'.ε τ) ((M.fr τ * X * (M.fr τ)⁻¹).map (starRingEnd ℂ)) (j.symm Q) -
      ((aT : ℂ) * X.trace) • j.symm Q with hP₁
    have hjP : j P₁ = Q₁ := by
      have hc : starRingEnd ℂ ((aT : ℂ) * X.trace) = -((aT : ℂ) * X.trace) := by
        rw [map_mul, hcq, conj_trace_of_lie (gram_det_ne M τ) hX, mul_neg]
      rw [hP₁, hQ₁, map_sub, (hj _).2, hjc, AddEquiv.apply_symm_apply, hc, neg_smul, sub_neg_eq_add]
    have hg : Continuous fun t : ℝ => -A' Q₁ (M.rep τ (NormedSpace.exp (t • X)) w) :=
      ((hcont Q₁).comp (cont_rep_exp M τ hX w)).neg
    have hw : ∀ (y : M'.H τ) (t₀ : ℝ), HasDerivAt (fun s : ℝ => ⟪y, A' Q (M.rep τ (NormedSpace.exp (s • X)) w)⟫_ℂ)
        ⟪y, -A' Q₁ (M.rep τ (NormedSpace.exp (t₀ • X)) w)⟫_ℂ t₀ := by
      intro y t₀
      have e : (fun s : ℝ => ⟪y, A' Q (M.rep τ (NormedSpace.exp (s • X)) w)⟫_ℂ) =
          fun s : ℝ => ⟪M.rep τ (NormedSpace.exp ((-s) • X)) (A (j.symm Q) y), w⟫_ℂ :=
        funext fun s => by rw [hA'r, inner_rep_exp M τ hX]
      rw [e]
      have h1 := hA.src (-X) (neg_mem_lie hX) (j.symm Q) y
      have hv : A (locS (M.ε τ) (M'.ε τ) ((M.fr τ * -X * (M.fr τ)⁻¹).map (starRingEnd ℂ)) (j.symm Q) -
          ((aT : ℂ) * (-X).trace) • j.symm Q) y = -A P₁ y := by
        have em : (M.fr τ * -X * (M.fr τ)⁻¹).map (starRingEnd ℂ) = -(M.fr τ * X * (M.fr τ)⁻¹).map (starRingEnd ℂ) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.map_neg _ (map_neg _)]
        rw [em, locS_neg, Matrix.trace_neg, mul_neg, neg_smul, LinearMap.neg_apply, hP₁]
        simp only [map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply]
        abel
      rw [hv] at h1
      have h2 : HasDerivAt (fun s : ℝ => M.rep τ (NormedSpace.exp ((-s) • X)) (A (j.symm Q) y))
          (M.rep τ (NormedSpace.exp ((-t₀) • X)) (-A P₁ y)) t₀ := by
        have h3 : HasDerivAt (fun s : ℝ => M.rep τ (NormedSpace.exp ((s - t₀) • -X)) (A (j.symm Q) y)) (-A P₁ y) t₀ :=
          HasDerivAt.comp_sub_const t₀ t₀ (by rw [sub_self]; exact h1)
        have h4 := ((M.rep τ (NormedSpace.exp ((-t₀) • X))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ h3
        refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        show M.rep τ (NormedSpace.exp ((-s) • X)) (A (j.symm Q) y) =
          M.rep τ (NormedSpace.exp ((-t₀) • X)) (M.rep τ (NormedSpace.exp ((s - t₀) • -X)) (A (j.symm Q) y))
        rw [← ContinuousLinearMap.comp_apply, ← SchurOrthogonalityAlt.rep_mul M τ (SchurOrthogonalityAlt.gp_exp_mem τ hX _)
          (SchurOrthogonalityAlt.gp_exp_mem τ (neg_mem_lie hX) _)]
        have e2 : NormedSpace.exp ((-t₀) • X) * NormedSpace.exp ((s - t₀) • -X) = NormedSpace.exp ((-s) • X) := by
          rw [smul_neg, ← neg_smul, ← SchurOrthogonalityAlt.gp_exp_split]
          congr 2
          ring
        rw [e2]
      have h4 := h2.inner ℂ (hasDerivAt_const t₀ w)
      simp only [inner_zero_right, zero_add] at h4
      refine h4.congr_deriv ?_
      rw [inner_neg_right, ← hjP, hA'r, AddEquiv.symm_apply_apply, inner_rep_exp M τ hX t₀, map_neg, inner_neg_left]
    have h5 := weak_deriv (M'.H τ) _ _ hg hw 0
    simpa only [zero_smul, NormedSpace.exp_zero, SchurOrthogonalityAlt.gp_rep_one, ContinuousLinearMap.one_apply] using h5

  have hsm : ∀ Q w, A' Q w ∈ M'.sm τ := by
    intro Q w
    refine Submodule.subset_span ?_
    let δ : Matrix (Fin W.rank) (Fin W.rank) ℂ → LPol V.rank W.rank → LPol V.rank W.rank := fun Y Q =>
      locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q
    have hadd : ∀ Q Y₁ Y₂, A' (δ (Y₁ + Y₂) Q) w = A' (δ Y₁ Q) w + A' (δ Y₂ Q) w := by
      intro Q Y₁ Y₂
      have em : (M'.fr τ * (Y₁ + Y₂) * (M'.fr τ)⁻¹).map (starRingEnd ℂ) =
          (M'.fr τ * Y₁ * (M'.fr τ)⁻¹).map (starRingEnd ℂ) + (M'.fr τ * Y₂ * (M'.fr τ)⁻¹).map (starRingEnd ℂ) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.map_add _ (map_add _)]
      have e : δ (Y₁ + Y₂) Q = δ Y₁ Q + δ Y₂ Q := by
        show locS (M'.ε τ) (M.ε τ) ((M'.fr τ * (Y₁ + Y₂) * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * (Y₁ + Y₂).trace) • Q =
          (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y₁ * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y₁.trace) • Q) +
          (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y₂ * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y₂.trace) • Q)
        rw [em, locS_add, LinearMap.add_apply, Matrix.trace_add, mul_add, add_smul]
        abel
      rw [e, map_add, LinearMap.add_apply]
    have hsmul : ∀ Q (c : ℝ) Y, A' (δ ((c : ℂ) • Y) Q) w = (c : ℂ) • A' (δ Y Q) w := by
      intro Q c Y
      have em : (M'.fr τ * ((c : ℂ) • Y) * (M'.fr τ)⁻¹).map (starRingEnd ℂ) =
          (c : ℂ) • (M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        ext i k
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      have e : δ ((c : ℂ) • Y) Q = (c : ℂ) • δ Y Q := by
        show locS (M'.ε τ) (M.ε τ) ((M'.fr τ * ((c : ℂ) • Y) * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q -
            ((aS : ℂ) * ((c : ℂ) • Y).trace) • Q =
          (c : ℂ) • (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q)
        rw [em, locS_smul, LinearMap.smul_apply, Matrix.trace_smul, smul_sub, smul_smul, smul_eq_mul, mul_left_comm]
      rw [e, map_smul, LinearMap.smul_apply]
    exact GlobalTheory.T.smoothVectors_of_lie_closed_family W.rank (gramAt D W τ) (M'.H τ) (M'.rep τ) (LPol V.rank W.rank) (fun Q => A' Q w) δ
      (gram_det_ne M' τ) (GlobalTheory.HolDict.ModelRep.model_rep D W S' M' τ).2.1 hadd hsmul (fun Y hY Q => hsrc Y hY Q w) Q
  refine ⟨A', hsm, ?_, fun Q y => ⟨A (j.symm Q) y, fun w => hA'r Q w y⟩, hsrc, htgt⟩
  obtain ⟨P, y, -, hne⟩ := hA.ne
  refine ⟨j P, A P y, hA.sm P y, fun h0 => hne ?_⟩
  have h1 := hA'r (j P) (A P y) y
  rw [h0, inner_zero_right, AddEquiv.symm_apply_apply] at h1
  exact inner_self_eq_zero.1 h1.symm
end GlobalTheory.AdjLocIt
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (τ : D.what₂.Tau) (aS aT : ℚ) (A : LPol W.rank V.rank →ₗ[ℂ] M'.H τ →ₗ[ℂ] M.H τ), LocIt M M' τ aS aT A → ∃ A' : LPol V.rank W.rank →ₗ[ℂ] M.H τ →ₗ[ℂ] M'.H τ, LocIt M' M τ aT aS A' := by
  first | exact @GlobalTheory.AdjLocIt.adj_locIt | exact GlobalTheory.AdjLocIt.adj_locIt | (intros; apply GlobalTheory.AdjLocIt.adj_locIt <;> assumption)

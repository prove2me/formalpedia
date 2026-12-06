-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.z_only
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:21:51.73296+00:00
-- url     : https://prove2.me/submissions/038001a2-be40-408b-b622-9e9911dba877

import Definitions.hex_7d.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfLeviCurve
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
import Definitions.hex_15.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnly
import Theorems.hex_31.hex_3a.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_Dmin_pull
import Theorems.hex_59.hex_39.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_foldr_pull
import Theorems.hex_ac.hex_5f.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_isOpen_inv
import Theorems.hex_7a.hex_4c.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_linOf_eq
import Theorems.hex_2b.hex_07.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_linOf_par
import Theorems.hex_d8.hex_66.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_top_pull
import Theorems.hex_80.hex_44.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_Aform
import Theorems.hex_05.hex_d7.Thm_Formalism_FourierDecayAlt_P_hermitian_part_levi
import Theorems.hex_95.hex_09.Thm_Formalism_FourierDecayAlt_P_levi_curve
import Theorems.hex_80.hex_db.Thm_Formalism_FourierDecayAlt_P_right_derivative_operator_class
import Theorems.hex_5f.hex_d7.Thm_Formalism_FourierDecayAlt_P_wirtinger_slice_smooth
import Theorems.hex_41.hex_4a.Thm_Formalism_FourierDecayAlt_P_xiMem_statement
import Theorems.hex_ae.hex_84.Thm_Formalism_FourierDecayAlt_P_xi_coefficient
import Theorems.hex_4a.hex_cd.Thm_Formalism_FourierDecayAlt_P_xi_coefficient_vector
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_xi_smooth
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
section transfer
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
theorem forall₂_ofFn {α β : Type*} (R : α → β → Prop) : ∀ (n : ℕ) (F : Fin n → α) (G : Fin n → β),
    (∀ i, R (F i) (G i)) → List.Forall₂ R (List.ofFn F) (List.ofFn G)
  | 0, _, _, _ => by simp
  | n + 1, F, G, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (forall₂_ofFn R n _ _ (fun i => h i.succ))
end transfer
end Formalism.FourierDecayAlt.P.WirtingerOperators
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
section transfer
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
theorem qmin_pull (hC : CurveLevi) (hH : HpartLevi) {t : ℕ} (a b : Fin t → Fin (2 * r + k + 1)) (u : ℂ)
    (hab : ∀ (σ : Equiv.Perm (Fin t)) (i : Fin t), Good k r j (a (σ i)) (b i)) (f : Q.Mx k r → E) (Z : MJ j) :
    qminorOp (EabH (Hpk k r)) a b u f (x0 k r j hj Z τ γ) =
      qminG (EopZ k r j) a b u (fun Z' => f (x0 k r j hj Z' τ γ)) Z := by
  unfold qminorOp qminG
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  congr 1
  refine foldr_pull hj τ γ _ _ ?_ f Z
  exact forall₂_ofFn (Rel (E := E) hj τ γ) t _ _ (fun i f' Z' => top_pull hj τ γ hC hH _ _ _ (hab σ i) f' Z')
end transfer
end Formalism.FourierDecayAlt.P.WirtingerOperators
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
section transfer
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
theorem AAop_pull (hC : CurveLevi) (hH : HpartLevi) (hXC : XiCoef) (m : ℕ) (hm : m ≤ r) (hmj : m ≤ j) (u : ℂ)
    (f : Q.Mx k r → E) (Z : MJ j) :
    C3.AAop k r m hm u f (x0 k r j hj Z τ γ) = AZ k r j m hm hmj u (fun Z' => f (x0 k r j hj Z' τ γ)) Z := by
  classical
  unfold C3.AAop AZ
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs with hc
  · have hcoef : (Matrix.of fun a l : Fin m =>
        herm (Hpk k r) (x0 k r j hj Z τ γ *ᵥ bvec (c l)) (bvec (eI k r (Fin.castLE hm a)))) =
        Matrix.of fun a l => cZ Z (c l) (Fin.castLE hmj a) := by
      ext a l
      exact hXC k r j hj Z τ γ (Fin.castLE hmj a) (c l)
    rw [hcoef]
    by_cases hall : ∀ l, (c l).val < j
    · rw [qmin_pull hj τ γ hC hH]
      intro σ i
      left
      exact ⟨by simp [C3.xR, eI]; omega, hall i⟩
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      rw [Matrix.det_eq_zero_of_column_eq_zero l (fun a => by simp [cZ]; omega)]
      simp
  · rfl
end transfer
end Formalism.FourierDecayAlt.P.WirtingerOperators
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
section transfer
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
theorem AAvop_pull (hC : CurveLevi) (hH : HpartLevi) (hXV : XiCoefV) (m : ℕ) (hm : m ≤ r) (hmj : m ≤ j)
    (ell : ℂ) (f : Q.Mx k r → E) (Z : MJ j) (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) (hγ : γ ∈ B.GV k (r - (j + 1))) :
    C3.AAvop k r m hm ell f (x0 k r j hj Z τ γ) = AvZ k r j m hm hmj ell (fun Z' => f (x0 k r j hj Z' τ γ)) Z := by
  classical
  unfold C3.AAvop AvZ
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs with hc
  · have hcoef : (Matrix.of fun a l : Fin m =>
        ((x0 k r j hj Z τ γ)⁻¹ *ᵥ bvec (eI k r (Fin.castLE hm a))) (c l)) =
        Matrix.of fun a l => cvZ k r Z (c l) (Fin.castLE hmj a) := by
      ext a l
      exact hXV k r j hj Z τ γ hZ hτ hγ (Fin.castLE hmj a) (c l)
    rw [hcoef]
    by_cases hall : ∀ l, 2 * r + k < (c l).val + j
    · rw [qmin_pull hj τ γ hC hH]
      intro σ i
      right
      have := i.isLt
      exact ⟨hall (σ i), by simp [C3.sR, esI]; omega⟩
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      rw [Matrix.det_eq_zero_of_column_eq_zero l (fun a => by simp [cvZ]; omega)]
      simp
  · rfl
end transfer
end Formalism.FourierDecayAlt.P.WirtingerOperators
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
section transfer
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
theorem vLet_pull (hC : CurveLevi) (hH : HpartLevi) (hXC : XiCoef) (hXV : XiCoefV)
    (z z' : Fin (2 * r + k + 1) → ℂ) (l : C.Letter) (e : Fin 2) (Φ : Q.Mx k r → E) (Z : MJ j)
    (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) (hγ : γ ∈ B.GV k (r - (j + 1))) :
    D.vLet k r z z' j (by omega) l e Φ (x0 k r j hj Z τ γ) =
      Aform k r j hj l e (fun Z' => Φ (x0 k r j hj Z' τ γ)) Z := by
  unfold D.vLet Aform
  split_ifs
  · rfl
  · rw [Dmin_pull hj τ γ hXC, AAop_pull hj τ γ hC hH hXC]
  · rw [Dmin_pull hj τ γ hXC, AAvop_pull hj τ γ hC hH hXV _ _ _ _ _ Z hZ hτ hγ]
end transfer
end Formalism.FourierDecayAlt.P.WirtingerOperators
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem zOnly_of_parts (hC : CurveLevi) (hH : HpartLevi) (hXC : XiCoef) (hXV : XiCoefV) (hXM : XiMem)
    (hXS : XiSmooth) (hR : ZOpRd) (hD : DzSlice) : ZOnly := by
  intro k r j hj z z' E _ _ l e _ _
  refine ⟨linOf (zop_Aform (E := E) hR k r j hj l e), linOf_par hD _, ?_⟩
  intro Dm Φ _ _ hsm Z τ γ hZ hτ hγ hmem
  rw [vLet_pull hj τ γ hC hH hXC hXV z z' l e Φ Z hZ hτ hγ]
  refine (linOf_eq _ hZ ?_).symm
  obtain ⟨UF, F, hUF, hgUF, hF, hΦF⟩ := hsm _ ⟨hXM k r j hj Z τ γ hZ hτ hγ, hmem⟩
  have hcont := (hXS k r j hj τ γ).continuousOn
  refine ⟨{Z' | Z'.det ≠ 0} ∩ (fun Z' => x0 k r j hj Z' τ γ) ⁻¹' UF,
    hcont.isOpen_inter_preimage isOpen_inv hUF, ⟨hZ, hgUF⟩, ?_⟩
  refine (hF.comp ((hXS k r j hj τ γ).mono Set.inter_subset_left) (fun _ h => h.2)).congr ?_
  intro Z' hZ'
  exact hΦF _ hZ'.2 (hXM k r j hj Z' τ γ hZ'.1 hτ hγ)
end Formalism.FourierDecayAlt.P.WirtingerOperators
end
end
section
namespace Formalism.FourierDecayAlt.P
theorem z_only_of_levi_curve (hC : WirtingerOperators.CurveLevi) (hH : WirtingerOperators.HpartLevi) : LevelPointCoordinates.ZOnly :=
  WirtingerOperators.zOnly_of_parts hC hH xi_coefficient xi_coefficient_vector xiMem_statement xi_smooth
    right_derivative_operator_class wirtinger_slice_smooth
end Formalism.FourierDecayAlt.P
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : LevelPointCoordinates.ZOnly := by
  exact z_only_of_levi_curve levi_curve hermitian_part_levi

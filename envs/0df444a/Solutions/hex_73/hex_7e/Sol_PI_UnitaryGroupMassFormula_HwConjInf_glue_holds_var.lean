-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.glue_holds_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:32:05.2246+00:00
-- url     : https://prove2.me/submissions/2ceb0691-cd77-4a1e-809b-116f128e6cbb

import Definitions.hex_79.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ChangeOfDens
import Definitions.hex_cc.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStepSubstitution
import Theorems.hex_2e.hex_7b.Thm_PI_UnitaryGroupMassFormula_HwConjInf_eval_subT
import Theorems.hex_87.hex_9e.Thm_PI_UnitaryGroupMassFormula_HwConjInf_change_of_dens
import Theorems.hex_e7.hex_68.Thm_PI_UnitaryGroupMassFormula_HwConjInf_evPt_mul
import Theorems.hex_cb.hex_cf.Thm_PI_UnitaryGroupMassFormula_HwConjInf_eval_aeval_eq
import Theorems.hex_42.hex_b2.Thm_PI_UnitaryGroupMassFormula_HwConjInf_inV_evPt
import Theorems.hex_9f.hex_30.Thm_PI_UnitaryGroupMassFormula_HwConjInf_inV_ratPt
import Theorems.hex_1f.hex_d0.Thm_PI_UnitaryGroupMassFormula_HwConjInf_inV_trivAt
import Theorems.hex_95.hex_36.Thm_PI_UnitaryGroupMassFormula_HwConjInf_mult_of_dens
import Theorems.hex_fb.hex_90.Thm_PI_UnitaryGroupMassFormula_HwConjInf_ratPt_split
import Theorems.hex_f9.hex_df.Thm_PI_UnitaryGroupMassFormula_HwConjInf_span_orbit
import Theorems.hex_7b.hex_c2.Thm_PI_UnitaryGroupMassFormula_HwConjInf_toGQ_mul
import Theorems.hex_de.hex_c5.Thm_PI_UnitaryGroupMassFormula_HwConjInf_toGQ_surj
import Theorems.hex_cd.hex_45.Thm_PI_UnitaryGroupMassFormula_HwConjInf_toGQ_val
import Theorems.hex_58.hex_03.Thm_PI_UnitaryGroupMassFormula_HwConjInf_trivAt_conj
import Theorems.hex_f1.hex_2c.Thm_PI_UnitaryGroupMassFormula_HwConjInf_trivAt_tau
import Theorems.hex_b7.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_vmul_comm_evPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution : GlueStep := by
  intro hd hg L _ _ _ n a τ lam mu h1 h2
  obtain ⟨ι, hι, hdι, b, P, hP, v, hv0, hv⟩ := h1
  obtain ⟨ι', hι', hdι', b', P', hP', u, hu0, hu⟩ := h2
  have ratM : ∀ (γ₀ : GL (Fin n) L) (hγ : γ₀ ∈ GQ0 L n),
      evM P (ratPt (γ₀ : Matrix (Fin n) (Fin n) L)) = LinearMap.toMatrix b b (a.ρ (toGQ γ₀ hγ)) :=
    fun γ₀ hγ => by rw [hP _ γ₀ (toGQ_val γ₀ hγ)]; rfl
  have ratM' : ∀ (γ₀ : GL (Fin n) L) (hγ : γ₀ ∈ GQ0 L n),
      evM P' (ratPt (γ₀ : Matrix (Fin n) (Fin n) L)) = LinearMap.toMatrix b' b' (a.ρ (toGQ γ₀ hγ)) :=
    fun γ₀ hγ => by rw [hP' _ γ₀ (toGQ_val γ₀ hγ)]; rfl
  have multP : ∀ y z, InV y → InV z → evM P (vmul y z) = evM P y * evM P z :=
    mult_of_dens hd P (fun γ₀ hγ δ₀ hδ => by
      rw [ratM _ (Subgroup.mul_mem _ hγ hδ), ratM γ₀ hγ, ratM δ₀ hδ, toGQ_mul, map_mul, LinearMap.toMatrix_mul])
  have changeP : ∀ y, InV y → evM P y = b.toMatrix b' * evM P' y * b'.toMatrix b :=
    change_of_dens hd P P' _ _ (fun γ₀ hγ => by
      rw [ratM γ₀ hγ, ratM' γ₀ hγ]
      exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' b b' _).symm)
  let R : GL (Fin n) ℂ → Matrix ι ι ℂ := fun g => evM P (evPt τ g)
  let Q : ι → ι → MvPolynomial (Bool × Fin n × Fin n) ℂ := fun i j => MvPolynomial.aeval (subT τ) (P i j)
  have hRQ : ∀ g i j, R g i j = MvPolynomial.eval (gPt g) (Q i j) := by
    intro g i j
    simp only [R, Q, evM, Matrix.of_apply, eval_aeval_eq, eval_subT]
  have hRmul : ∀ g h, R (g * h) = R g * R h := by
    intro g h
    simp only [R]
    rw [evPt_mul]
    exact multP _ _ (inV_evPt τ g) (inV_evPt τ h)
  let S : Set (Matrix ι ι ℂ) := {s | ∃ y, InV y ∧
    (∀ i j, y (τ, i, j) = (if i = j then 1 else 0) ∧ y (ComplexEmbedding.conjugate τ, i, j) = (if i = j then 1 else 0)) ∧
    s = evM P y}
  have hS : ∀ s ∈ S, ∀ g, s * R g = R g * s := by
    rintro s ⟨y, hy, hy1, rfl⟩ g
    simp only [R]
    rw [← multP _ _ hy (inV_evPt τ g), ← multP _ _ (inV_evPt τ g) hy, vmul_comm_evPt τ y hy1 g]
  have hspan : ∀ x : a.W, x ≠ 0 → Submodule.span ℂ
      {w | ∃ s ∈ S, ∃ g, w = Matrix.mulVec s (Matrix.mulVec (R g) (b.equivFun x))} = ⊤ := by
    intro x hx
    rw [eq_top_iff, ← span_orbit a b x hx]
    apply Submodule.span_mono
    rintro w ⟨γ, rfl⟩
    obtain ⟨γ₀, hγ, rfl⟩ := toGQ_surj γ
    refine ⟨evM P (trivAt τ (ratPt (γ₀ : Matrix (Fin n) (Fin n) L))),
      ⟨_, inV_trivAt τ _ (inV_ratPt γ₀ hγ), fun i j => ⟨trivAt_tau τ _ i j, trivAt_conj τ _ i j⟩, rfl⟩,
      Matrix.GeneralLinearGroup.map τ γ₀, ?_⟩
    rw [Matrix.mulVec_mulVec, ← ratM γ₀ hγ]
    simp only [R]
    rw [← multP _ _ (inV_trivAt τ _ (inV_ratPt γ₀ hγ)) (inV_evPt τ _), ← ratPt_split τ γ₀ hγ]
  let x' : a.W := b'.equivFun.symm u
  have hx' : x' ≠ 0 := by
    intro h
    apply hu0
    rw [← b'.equivFun.apply_symm_apply u]
    change b'.equivFun x' = 0
    rw [h, map_zero]
  have hxu : b.equivFun x' = Matrix.mulVec (b.toMatrix b') u := by
    have h3 := LinearMap.toMatrix_mulVec_repr b' b LinearMap.id x'
    rw [LinearMap.toMatrix_id_eq_basis_toMatrix, LinearMap.id_apply] at h3
    rw [Module.Basis.equivFun_apply, ← h3]
    congr 1
    exact b'.equivFun.apply_symm_apply u
  have hv' : b.equivFun (b.equivFun.symm v) = v := b.equivFun.apply_symm_apply v
  have hvx : b.equivFun.symm v ≠ 0 := by
    intro h; apply hv0; rw [← hv', h, map_zero]
  have hũ0 : Matrix.mulVec (b.toMatrix b') u ≠ 0 := by
    rw [← hxu]; intro h; exact hx' (b.equivFun.injective (by rw [h, map_zero]))
  have huB : ∀ B : GL (Fin n) ℂ, B.val.BlockTriangular id →
      Matrix.mulVec (R B) (Matrix.mulVec (b.toMatrix b') u) = (∏ i, B.val i i ^ mu i) • Matrix.mulVec (b.toMatrix b') u := by
    intro B hB
    have hc := changeP _ (inV_evPt τ B)
    simp only [R]
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_assoc, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    have hu' := hu B hB
    change Matrix.mulVec (evM P' (evPt τ B)) u = _ at hu'
    rw [hu', Matrix.mulVec_smul]
  have spv := hspan _ hvx
  rw [hv'] at spv
  have spu := hspan _ hx'
  rw [hxu] at spu
  exact hg n ι R Q hRQ hRmul S hS v _ lam mu (fun B hB => hv B hB) huB spv spu hv0 hũ0
end PI.UnitaryGroupMassFormula.HwConjInf

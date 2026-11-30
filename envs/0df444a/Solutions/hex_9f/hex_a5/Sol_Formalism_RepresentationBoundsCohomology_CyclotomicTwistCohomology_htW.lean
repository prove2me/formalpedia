-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.htW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:21:28.45574+00:00
-- url     : https://prove2.me/submissions/81501f71-64b4-4687-bc54-5de8280cda59

import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Theorems.hex_7a.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_Vi_apply
import Theorems.hex_55.hex_90.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gXI_coe
import Theorems.hex_da.hex_d3.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gmI_apply
import Theorems.hex_75.hex_de.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gmI_smul
import Theorems.hex_a5.hex_fc.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_pr_zsmul
import Theorems.hex_db.hex_1c.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_ht_kill
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (Tt : TateTr ℓ) {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatHTW := by
  intro ℓ _ Tt r Vm w U htf ⟨N, B, B', u, hu, _, hB'B, hrel⟩ hinj i
  set al := algebraMap Tt.Om Tt.Oi with hal
  let Bm : Matrix (Fin r) (Fin r) Tt.Om := fun k t => Tt.pr (B k t)
  let Bm' : Matrix (Fin r) (Fin r) Tt.Om := fun k t => Tt.pr (B' k t)

  have R2 : ∀ k t, ∑ q, Vm q t * Bm k q = ((w ^ (-(u k)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • Bm k t := by
    intro k t
    have := congrArg Tt.pr (hrel k t)
    rw [map_sum, pr_zsmul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm (Tt.g0 (B k q)), ← Algebra.smul_def, map_smul, Tt.pr_comp_g_zero, smul_eq_mul]

  have hB : ∀ k t, B k t = al (Bm k t) := by
    intro k
    let v : Fin r → Tt.Xm := fun t => ⟨B k t - al (Bm k t), by
      show Tt.pr (B k t - al (Bm k t)) = 0
      rw [map_sub, Tt.pr_alg, sub_self]⟩
    have hv : Tt.gXI Vm w (u k) v = v := by
      funext t
      apply Subtype.ext
      rw [gXI_coe]
      show ∑ q, Tt.Vi Vm w (u k) t q • Tt.g0 (B k q - al (Bm k q)) = B k t - al (Bm k t)
      have e1 : ∀ q, Tt.Vi Vm w (u k) t q • Tt.g0 (B k q - al (Bm k q))
          = ((w ^ (u k) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (Tt.g0 (B k q) * al (Vm q t) - al (Vm q t * Bm k q)) := by
        intro q
        rw [Vi_apply, map_sub, AlgHom.commutes, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul]
        ring
      rw [Finset.sum_congr rfl fun q _ => e1 q, ← Finset.smul_sum, Finset.sum_sub_distrib, hrel k t,
        ← map_sum, R2 k t]
      have e2 : al (((w ^ (-(u k)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • Bm k t)
          = ((w ^ (-(u k)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • al (Bm k t) := by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      rw [e2, ← smul_sub, smul_smul, ← Units.val_mul, ← _root_.zpow_add]
      simp
    have h0 := hinj (u k) (hu k) v hv
    intro t
    have := congrArg (fun z : Tt.Xm => (z : Tt.Oi)) (congrFun h0 t)
    exact sub_eq_zero.mp this

  have h1 : Bm' * Bm = ((ℓ : Tt.Om) ^ N) • (1 : Matrix (Fin r) (Fin r) Tt.Om) := by
    ext k t
    have := congrArg Tt.pr (congrFun (congrFun hB'B k) t)
    rw [Matrix.mul_apply, map_sum] at this
    rw [Matrix.mul_apply]
    have e3 : ∀ q, Tt.pr (B' k q * B q t) = Bm' k q * Bm q t := by
      intro q
      rw [hB q t, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun q _ => e3 q] at this
    rw [this]
    have e4 : (((ℓ : Tt.Oi) ^ N) • (1 : Matrix (Fin r) (Fin r) Tt.Oi)) k t
        = al ((((ℓ : Tt.Om) ^ N) • (1 : Matrix (Fin r) (Fin r) Tt.Om)) k t) := by
      by_cases h : k = t <;> simp [Matrix.one_apply, h, hal]
    rw [e4, Tt.pr_alg]

  have heig : ∀ k, Tt.gmI Vm w i (Bm k) = ((w ^ (i - u k) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • Bm k := by
    intro k
    rw [gmI_apply]
    funext t
    have e5 : ∀ q, Tt.Vi Vm w i t q * Bm k q
        = algebraMap ℤ_[ℓ] Tt.Om ((w ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (Vm q t * Bm k q) := by
      intro q
      rw [Vi_apply, mul_assoc]
    rw [Finset.sum_congr rfl fun q _ => e5 q, ← Finset.mul_sum, R2 k t, ← Algebra.smul_def, smul_smul,
      ← Units.val_mul, ← _root_.zpow_add, Pi.smul_apply, sub_eq_add_neg]

  apply LinearMap.ext
  intro v
  set P := aeval (Tt.gmI Vm w i) (HTpoly ℓ w U i) with hP
  have hdec : ((ℓ : ℤ_[ℓ]) ^ N) • v = ∑ k, (v ᵥ* Bm') k • Bm k := by
    rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul, h1, Matrix.vecMul_smul, Matrix.vecMul_one]
    funext t
    simp [Algebra.smul_def]
  have hz : ((ℓ : ℤ_[ℓ]) ^ N) • P v = 0 := by
    rw [← map_smul, hdec, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    apply ht_kill _ w U i (u k) (hu k)
    rw [gmI_smul, heig k, smul_comm]
  have tf : ∀ (n : ℕ) (y : Fin r → Tt.Om), ((ℓ : ℤ_[ℓ]) ^ n) • y = 0 → y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      apply ih
      rw [pow_succ', mul_smul] at hy
      funext t
      exact htf _ (congrFun hy t)
  exact tf N _ hz
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology

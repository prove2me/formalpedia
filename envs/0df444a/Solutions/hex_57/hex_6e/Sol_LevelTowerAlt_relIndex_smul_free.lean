-- Prove2me | solution 1 for LevelTowerAlt.relIndex_smul_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:44.35514+00:00
-- url     : https://prove2.me/submissions/d9f4c786-7f2e-47fc-b612-b97de1297e7b

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Theorems.hex_70.hex_93.Thm_LevelTowerAlt_pow_mul_detIdeal_le
import Theorems.hex_47.hex_df.Thm_P2M_GroundTheory_Heights__Heights_card_quotient_eq_absNorm_detIdeal_e8554bb5dd16
import Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K]
namespace LevelTowerAlt
theorem _root_.solution {n : ℕ} (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) (E : Submodule (𝓞 K) (Fin n → 𝓞 K))
    (d : 𝓞 K) (hd : d ≠ 0) (hE : ∀ x, d • x ∈ E) :
    (𝔞 • E).toAddSubgroup.relIndex E.toAddSubgroup ≠ 0 ∧
      (𝔞 • E).toAddSubgroup.relIndex E.toAddSubgroup ≤ Ideal.absNorm 𝔞 ^ n := by
  classical
  have hD : detIdeal E ≠ ⊥ := by
    have h := det_mem_detIdeal E (fun i => d • Pi.single i 1) fun i => hE _
    have e : (Matrix.of fun i : Fin n => d • (Pi.single i 1 : Fin n → 𝓞 K)) = d • (1 : Matrix (Fin n) (Fin n) (𝓞 K)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e, Matrix.det_smul, Matrix.det_one, mul_one] at h
    intro h0
    rw [h0, Ideal.mem_bot] at h
    exact pow_ne_zero _ hd h
  have h1 : E.toAddSubgroup.index = Ideal.absNorm (detIdeal E) := card_quotient_eq_absNorm_detIdeal n E
  have h2 : (𝔞 • E).toAddSubgroup.index = Ideal.absNorm (detIdeal (𝔞 • E)) :=
    card_quotient_eq_absNorm_detIdeal n (𝔞 • E)
  have h3 := AddSubgroup.relIndex_mul_index (H := (𝔞 • E).toAddSubgroup) (K := E.toAddSubgroup)
    (fun x hx => (Submodule.smul_le_right (I := 𝔞) (N := E)) hx)
  have h4 := Ideal.absNorm_dvd_absNorm_of_le (pow_mul_detIdeal_le 𝔞 E)
  rw [map_mul, map_pow, ← h2, ← h3, h1] at h4
  have hN : Ideal.absNorm (detIdeal E) ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 hD
  have hA : Ideal.absNorm 𝔞 ^ n ≠ 0 := pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 h𝔞)
  have h5 := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hN) h4
  exact ⟨ne_zero_of_dvd_ne_zero hA h5, Nat.le_of_dvd (Nat.pos_of_ne_zero hA) h5⟩
end LevelTowerAlt

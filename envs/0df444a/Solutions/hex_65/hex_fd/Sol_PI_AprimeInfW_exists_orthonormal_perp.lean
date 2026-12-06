-- Prove2me | solution 1 for PI.AprimeInfW.exists_orthonormal_perp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:20:22.563734+00:00
-- url     : https://prove2.me/submissions/87f45197-f744-40be-a95e-846caf47d31f

import Mathlib
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Definitions.hex_41.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PerpPosV
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_2e.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianDiagonalization_ExistsOrthogonalFamily
import Definitions.hex_27.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExistsOrthonormalPerp
import Theorems.hex_22.hex_21.Thm_PI_AprimeInfW_BJ_herm
import Theorems.hex_e1.hex_c7.Thm_PI_AprimeInfW_BJ_self_real
import Theorems.hex_50.hex_0d.Thm_PI_UnitaryGroupMassFormula_HermConj_exists_orthogonal_family
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open Matrix Finset
variable {n : ℕ} (ε : Fin n → Bool)
theorem solution {m k : ℕ} (hn : n = m + k) (w : Fin m → Fin n → ℂ)
    (hpos : ∀ z : Fin n → ℂ, z ≠ 0 → (∀ b, BJ ε (w b) z = 0) → 0 < (BJ ε z z).re) :
    ∃ u : Fin k → Fin n → ℂ, (∀ j b, BJ ε (w b) (u j) = 0) ∧ ∀ i j, BJ ε (u i) (u j) = if i = j then 1 else 0 := by
  classical
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun b => BJ ε (w b)
  have hW : k ≤ Module.finrank ℂ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.range L) ≤ m := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    simp only [Module.finrank_fin_fun] at h1
    omega
  have hker : ∀ (x : LinearMap.ker L) b, BJ ε (w b) (x : Fin n → ℂ) = 0 := by
    intro x b
    have hx := x.2
    rw [LinearMap.mem_ker] at hx
    exact congrFun hx b
  obtain ⟨v, hvli, hvo⟩ := PI.UnitaryGroupMassFormula.HermConj.exists_orthogonal_family (starRingEnd ℂ)
    (Module.finrank ℂ (LinearMap.ker L)) (LinearMap.ker L) rfl
    (fun x y => BJ ε (x : Fin n → ℂ) (y : Fin n → ℂ))
    ⟨fun x y z => by simp, fun x a y => by simp, fun x y => by rw [starRingEnd_apply, BJ_herm]⟩
  refine ⟨fun j => ((Real.sqrt (BJ ε (v (Fin.castLE hW j)) (v (Fin.castLE hW j))).re)⁻¹ : ℂ) •
    ((v (Fin.castLE hW j) : LinearMap.ker L) : Fin n → ℂ), ?_, ?_⟩
  · intro j b
    rw [map_smul, hker, smul_zero]
  · intro i j
    dsimp only
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs with hij
    · subst hij
      set z := ((v (Fin.castLE hW i) : LinearMap.ker L) : Fin n → ℂ) with hzdef
      have hz : z ≠ 0 := fun h => hvli.ne_zero _ (Submodule.coe_eq_zero.mp h)
      have hp : 0 < (BJ ε z z).re := hpos z hz (fun b => hker _ b)
      have hb : BJ ε z z = ((BJ ε z z).re : ℂ) := (BJ_self_real ε z).symm
      set r := (BJ ε z z).re with hr
      rw [hb]
      have key : (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
      rw [map_inv₀, Complex.conj_ofReal]
      exact_mod_cast key
    · have hne : Fin.castLE hW i ≠ Fin.castLE hW j := fun h => hij (Fin.castLE_injective hW h)
      have h0 := hvo _ _ hne
      rw [h0]
      simp

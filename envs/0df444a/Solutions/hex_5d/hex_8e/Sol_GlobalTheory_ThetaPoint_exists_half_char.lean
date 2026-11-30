-- Prove2me | solution 1 for GlobalTheory.ThetaPoint.exists_half_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:43.931583+00:00
-- url     : https://prove2.me/submissions/0c1ffa7f-daa2-4468-8280-9d38c34d3499

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_b6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MulVecOfRealVecAddMemSpanPeriodLattice
import Definitions.hex_fd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfThetaTranslateEqUnitMul
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_61.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHalfOfSqEqOne
import Theorems.hex_c2.hex_de.Thm_GlobalTheory_ThetaPoint_exists_half_of_sq_eq_one
import Theorems.hex_f1.hex_5a.Thm_GlobalTheory_CanTh_canTh_add_period
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open Complex Matrix Filter Topology ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.ThetaPoint
open CanTh
variable {g : ℕ}
namespace GlobalTheory.ThetaPoint
theorem _root_.solution {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ)) (Hm : Matrix (Fin d) (Fin d) ℂ) (χ : Λ → ℂ)
    (Φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef)
    (hform : ∀ z w, hermForm Hm (Φ z) (Φ w) = hermForm (imInv τ) z w)
    (hΛ : ∀ z, Φ z ∈ Λ ↔ ∃ m n : Fin g → ℤ, z = (fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ))
    (hχ : ∀ l, χ l ^ 2 = 1)
    (hc : ∀ (l m : Λ) z, χ (l + m) * cexp (π * hermForm Hm z (l + m : Λ) + π / 2 * hermForm Hm (l + m : Λ) (l + m : Λ)) =
      χ l * cexp (π * hermForm Hm (z + m) l + π / 2 * hermForm Hm l l) *
        (χ m * cexp (π * hermForm Hm z m + π / 2 * hermForm Hm m m))) :
    ∃ a b : Fin g → ℝ, (∀ k, a k = 0 ∨ a k = 1 / 2) ∧ (∀ k, b k = 0 ∨ b k = 1 / 2) ∧
      ∀ (l : Λ) z, canTh τ a b (Φ.symm (z + l)) =
        χ l * cexp (π * hermForm Hm z l + π / 2 * hermForm Hm l l) * canTh τ a b (Φ.symm z) := by
  have hsingle : ∀ j : Fin g, (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j (1 : ℂ) := by
    intro j
    ext i
    by_cases hij : i = j <;> simp [Pi.single_apply, hij]
  have hzero : (fun i => (((0 : Fin g → ℤ) i : ℤ) : ℂ)) = 0 := by ext i; simp
  let e : Fin g → Λ := fun i => ⟨Φ (Pi.single i 1), (hΛ _).2 ⟨Pi.single i 1, 0, by
    rw [hsingle, hzero, mulVec_zero, add_zero]⟩⟩
  let f : Fin g → Λ := fun i => ⟨Φ (τ *ᵥ Pi.single i 1), (hΛ _).2 ⟨0, Pi.single i 1, by
    rw [hsingle, hzero, zero_add]⟩⟩
  choose a ha ha' _ using fun i => exists_half_of_sq_eq_one (hχ (e i))
  choose b hb _ hb' using fun i => exists_half_of_sq_eq_one (hχ (f i))
  refine ⟨a, b, ha, hb, fun l => ?_⟩
  let S := lawSubgroup Λ.subtype.toAddMonoidHom
    (fun l z => χ l * cexp (π * hermForm Hm z l + π / 2 * hermForm Hm l l))
    (fun l z => mul_ne_zero (fun h => by simpa [h] using hχ l) (Complex.exp_ne_zero _)) hc
    (fun z => canTh τ a b (Φ.symm z))
  have key : ∀ (l : Λ) (m n : Fin g → ℤ), (l : Fin d → ℂ) = Φ ((fun i => (m i : ℂ)) + τ *ᵥ fun i => (n i : ℂ)) →
      canMult a b m n = χ l → l ∈ S := fun l m n hl hm z => by
    obtain ⟨z, rfl⟩ := Φ.surjective z
    change canTh τ a b (Φ.symm (Φ z + l)) = χ l * cexp (π * hermForm Hm (Φ z) l + π / 2 * hermForm Hm l l) *
      canTh τ a b (Φ.symm (Φ z))
    rw [hl, ← map_add, Φ.symm_apply_apply, Φ.symm_apply_apply, hform, hform,
      canTh_add_period hs hp a b m n rfl, hm]
  have he : ∀ i, e i ∈ S := fun i => key _ (Pi.single i 1) 0
    (by rw [hsingle, hzero, mulVec_zero, add_zero]) (by
      rw [← ha', canMult]
      congr 1
      simp [dotProduct, Pi.single_apply])
  have hf : ∀ i, f i ∈ S := fun i => key _ 0 (Pi.single i 1)
    (by rw [hsingle, hzero, zero_add]) (by
      rw [← hb', canMult]
      congr 1
      simp [dotProduct, Pi.single_apply])
  obtain ⟨m, n, hmn⟩ := (hΛ (Φ.symm l)).1 (by rw [Φ.apply_symm_apply]; exact l.2)
  have hl : l = ∑ i, m i • e i + ∑ i, n i • f i := by
    apply Subtype.ext
    have h1 : ∀ m : Fin g → ℤ, (fun i => (m i : ℂ)) = ∑ i, m i • (Pi.single i 1 : Fin g → ℂ) := by
      intro m; ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [← Φ.apply_symm_apply l, hmn, h1 m, h1 n]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_add, map_sum, map_zsmul, e, f]
    simp
  have : l ∈ S := hl ▸ S.add_mem (S.sum_mem fun i _ => S.zsmul_mem (he i) _)
    (S.sum_mem fun i _ => S.zsmul_mem (hf i) _)
  exact this
end GlobalTheory.ThetaPoint

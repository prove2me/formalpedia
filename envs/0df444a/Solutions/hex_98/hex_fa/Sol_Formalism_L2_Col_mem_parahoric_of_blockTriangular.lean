-- Prove2me | solution 1 for Formalism.L2.Col.mem_parahoric_of_blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:54:54.20866+00:00
-- url     : https://prove2.me/submissions/2c921f1d-5700-4fa8-ab0a-d72834d1f50d

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_e5.hex_f5.Thm_Formalism_L2_Col_reducedMatrix_mul
import Theorems.hex_c8.hex_91.Thm_Formalism_L2_Col_reducedMatrix_one
import Theorems.hex_ee.hex_cf.Thm_Formalism_L2_Col_blockTriangular_maps_flag
import Theorems.hex_10.hex_b6.Thm_Formalism_L2_Col_stdBasis_flag_submodule_of_blockTriangular
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_ChainCounts_mem_flagU_iff
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hrN : r ≤ n + c) {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1))
    (hB : (ob2M P q κ).BlockTriangular fun l => betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n l.1))
    (hD : ∀ l : Fin (n + c), LocE.fPos k₀ c n l.1 < r → ob2M P q κ l l = 1)
    (hC : ∀ l l' : Fin (n + c), LocE.fPos k₀ c n l.1 < k₀ → LocE.fPos k₀ c n l'.1 = k₀ + rS → ob2M P q κ l l' = 0) :
    κ ∈ LocE.JGsym P q k₀ rS r t n c := by
  have hq0 := ciQ_ne_zero hu
  have hκi : κ⁻¹ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1) := Subgroup.inv_mem _ hκ
  have h1 : ob2M P q κ * ob2M P q κ⁻¹ = 1 := by rw [← reducedMatrix_mul hq0 hκ hκi, mul_inv_cancel, reducedMatrix_one]
  have h1' : ob2M P q κ⁻¹ * ob2M P q κ = 1 := by rw [← reducedMatrix_mul hq0 hκi hκ, inv_mul_cancel, reducedMatrix_one]
  let _ : Invertible (ob2M P q κ) := ⟨ob2M P q κ⁻¹, h1', h1⟩
  have hinv : (ob2M P q κ)⁻¹ = ob2M P q κ⁻¹ := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    rfl
  have hBi : (ob2M P q κ⁻¹).BlockTriangular fun l => betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n l.1) := by
    rw [← hinv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hB
  have stab : ∀ s, (s < r ∨ ∃ i, s = r + i * t) → κ ∈ stabL E (n + c) (LocE.flagS P q k₀ rS n c s) := by
    intro s hs x
    refine ⟨fun hx => ?_, fun hx => blockTriangular_maps_flag hq hu hr hs hκ hB hx⟩
    have h2 := blockTriangular_maps_flag hq hu hr hs hκi hBi hx
    rwa [show κ⁻¹ (κ x) = x from κ.symm_apply_apply x] at h2
  exact Subgroup.mem_inf.2 ⟨hκ, ChainCounts.mem_flagU_iff.2 ⟨fun s hs => stab s (Or.inr hs),
    fun s hs => ⟨stab s (Or.inl hs), stdBasis_flag_submodule_of_blockTriangular hq hu hk hr hrN hκ hB hD hC hs⟩⟩⟩
end Formalism.L2.Col

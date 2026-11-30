-- Prove2me | solution 1 for GlobalTheory.Harm.fg_Ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:46:40.110988+00:00
-- url     : https://prove2.me/submissions/272bdf90-5a39-4572-90ad-765e2e33be61

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_67.hex_4c.Thm_GlobalTheory_Harm_pow_smul_mem_Ha
import Theorems.hex_32.hex_3d.Thm_GlobalTheory_Harm_exists_zsmul_le
import Theorems.hex_7b.hex_cb.Thm_GlobalTheory_Harm_span_pi_one_eq_top
import Theorems.hex_ba.hex_f6.Thm_GlobalTheory_Harm_Ha_pi_one_eq_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
variable [NumberField K]
variable [Fintype T]
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution (hΛ : Λ.FG) : (Ha τ c c' Λ).FG := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_le hΛ (span_pi_one_eq_top (E := E))
  have h₀ : (Ha τ c c' (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E))).FG := by
    rw [Ha_pi_one_eq_map]
    exact (Module.Finite.iff_fg.1 inferInstance).map _
  have hd : (N : 𝓞 K) ^ typeDegree c c' ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hN)
  refine Submodule.fg_of_fg_map_injective
    (LinearMap.lsmul (𝓞 K) (Poly K T p q (Fin n)) ((N : 𝓞 K) ^ typeDegree c c'))
    (LinearMap.lsmul_injective hd) (h₀.of_le ?_)
  rintro _ ⟨P, hP, rfl⟩
  exact pow_smul_mem_Ha τ h hP
end GlobalTheory.Harm

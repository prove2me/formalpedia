-- Prove2me | solution 1 for GlobalTheory.Harm.Ha_pi_one_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:09.758416+00:00
-- url     : https://prove2.me/submissions/749c0745-2771-4c09-b57c-97f404895d5d

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_Harm_mem_Ha
import Theorems.hex_c7.hex_b4.Thm_GlobalTheory_Harm_symO_pi_one
import Theorems.hex_31.hex_db.Thm_GlobalTheory_Harm_map_mem_rowHighest
import Theorems.hex_8d.hex_f4.Thm_GlobalTheory_Harm_map_mem_rowHighest_iff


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
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution :
    Ha τ c c' (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) =
      (rowHighest (𝓞 K) c c').map
        (mapAlgHom (σ := Var T p q (Fin n)) (Algebra.ofId (𝓞 K) K)).toLinearMap := by
  ext P
  rw [mem_Ha, symO_pi_one]
  constructor
  · rintro ⟨hP, Q, rfl⟩
    exact ⟨Q, (map_mem_rowHighest_iff (FaithfulSMul.algebraMap_injective (𝓞 K) K)).1 hP, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨map_mem_rowHighest (algebraMap (𝓞 K) K) hQ, Q, rfl⟩
end GlobalTheory.Harm

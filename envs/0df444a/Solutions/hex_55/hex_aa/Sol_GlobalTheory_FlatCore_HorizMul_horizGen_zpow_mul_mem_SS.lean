-- Prove2me | solution 1 for GlobalTheory.FlatCore.HorizMul.horizGen_zpow_mul_mem_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:57:17.518233+00:00
-- url     : https://prove2.me/submissions/c7d70fc7-2c47-4c49-b162-a7545ac730c0

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_fa.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecMulAndConstTermMul
import Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizGenZpowMulMemSS
import Theorems.hex_41.hex_f9.Thm_GlobalTheory_FlatCore_HorizMul_isBddSec_horizGen_zpow
import Theorems.hex_3f.hex_48.Thm_GlobalTheory_FlatCore_HorizMul_chi_zsmul_modelFlat
import Theorems.hex_ef.hex_3c.Thm_GlobalTheory_bddSec_mul_and_constTerm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCore GlobalTheory.FlatCore.HorizMul
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FlatCore.HorizMul
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (τ : X.Ψ)
    (la : Wt X.Ψ r) (m : ℤ), (∀ γ ∈ X.Γ, (γ : Matrix (Fin r) (Fin r) E).det = 1) →
    (∀ γ ∈ X.Γ, X.χ (la + m • modelFlat r τ) γ = X.χ la γ) →
    ∀ P ∈ X.SS la, (fun y => horizGen τ y ^ m * P y) ∈ X.SS (la + m • modelFlat r τ) := by
  intro E _ _ _ r X τ la m hdet hχ P hP
  have hQ := isBddSec_horizGen_zpow X τ m hdet (chi_zsmul_modelFlat X τ la m hχ)
  obtain ⟨hb, hfj⟩ := GlobalTheory.bddSec_mul_and_constTerm_mul E r X la _ P _ hP.1 hQ
  have e : (fun y => horizGen τ y ^ m * P y) = P * fun y => horizGen τ y ^ m := funext fun y => mul_comm _ _
  rw [e]
  refine ⟨hb, fun ξ hξ x hx => ?_⟩
  rw [hfj ξ hξ x hx, hP.2 ξ hξ x hx, zero_mul]
end GlobalTheory.FlatCore.HorizMul

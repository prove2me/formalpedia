-- Prove2me | solution 1 for GlobalTheory.T.strict_indep_pow_of_regular_pair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:50:59.414911+00:00
-- url     : https://prove2.me/submissions/26ec29a5-b97d-4884-aea0-66471219d511

import Mathlib
import Definitions.hex_62.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPair
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_95.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPairStatement
import Theorems.hex_eb.hex_b6.Thm_GlobalTheory_BSP_strict_indep_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (S A : Type) [CommRing S] [CommRing A] (s : S →+* A) (p q : S) (ι : Type) (b : ι → A), (∀ x : A, s p * x = 0 → x = 0) → (∀ x : A, s p ∣ s q * x → s p ∣ x) → (∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ (Ideal.span {p} ⊔ Ideal.span {q}).map s → ∀ i, a i ∈ Ideal.span {p} ⊔ Ideal.span {q}) → ∀ n : ℕ, ∃ m : ℕ, ∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ ((Ideal.span {p} ⊔ Ideal.span {q}) ^ m).map s → ∀ i, a i ∈ (Ideal.span {p} ⊔ Ideal.span {q}) ^ n := by
  first | exact @GlobalTheory.BSP.strict_indep_pow | exact GlobalTheory.BSP.strict_indep_pow | (intros; apply GlobalTheory.BSP.strict_indep_pow <;> assumption)

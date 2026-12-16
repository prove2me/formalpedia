-- Prove2me | solution 1 for GlobalTheory.LatJet.ProdZero.prod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:27:19.021987+00:00
-- url     : https://prove2.me/submissions/2090678f-6c2f-43ce-9b8e-e630ec940b7c

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_81.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqZeroOfLong
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatJet
open scoped Classical
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.ProdZero
theorem solution {R : Type} [CommRing R] {I : Type} [Fintype I] {n : ℕ}
    (J : JetRing R I n) (l : List I) (h : n + 1 < l.length) :
    (l.map J.t).prod = 0 := by
  have key : ∀ ν : Idx I n, n + 1 < (∑ i, (ν : I → ℕ) i) + l.length →
      J.b ν * (l.map J.t).prod = 0 := by
    clear h
    intro ν hν
    induction l generalizing ν with
    | nil =>
      exfalso
      have := ν.2
      simp only [List.length_nil, add_zero] at hν
      omega
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, JetRing.t, J.mul]
      split_ifs with h
      · rw [smul_mul_assoc, ih ⟨_, h⟩ ?_, smul_zero]
        simp only [List.length_cons] at hν
        have key : ∑ j, ((⟨_, h⟩ : Idx I n) : I → ℕ) j = ∑ j, (ν : I → ℕ) j + 1 := by
          simp [Finset.sum_add_distrib]
        rw [key]
        omega
      · rw [zero_mul]
  have := key ⟨0, by simp⟩ (by simpa using h)
  rwa [J.one, one_mul] at this

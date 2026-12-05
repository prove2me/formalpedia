-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.orth_bq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:33.126751+00:00
-- url     : https://prove2.me/submissions/595e7c9a-4ab6-4d68-8ee9-99348237b546

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_52.hex_08.Thm_Formalism_L2_KerInert_MMOnb_hYY_bq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
theorem solution {m : ℕ} (e : Fin m → Matrix (Fin 1) (Fin 1) D.host.E) (n dn : Fin m → ℕ)
    (Q : Fin m → Matrix (Fin 4) (Fin 4) ℤ) (hn0 : ∀ i, n i ≠ 0) (hd0 : ∀ i, dn i ≠ 0)
    (hQ : ∀ i k l, ∑ j, Q i k j * Q i l j = ((n i * dn i : ℕ) : ℤ) * if k = l then 1 else 0)
    (horth : ∀ i j, i ≠ j → hYY D (e i) (e j) = 0)
    (hval : ∀ i, hYY D (e i) (e i) = (((n i : ℚ) / (dn i : ℚ) : ℚ) : D.host.K)) (ik jl : Fin m × Fin 4) :
    hYY D (bq e n Q ik) (bq e n Q jl) = if ik = jl then 1 else 0 := by
  obtain ⟨i, k⟩ := ik
  obtain ⟨i', l⟩ := jl
  rw [hYY_bq]
  by_cases hi : i = i'
  · subst hi
    rw [hval, ← Rat.cast_mul]
    have hs : (∑ j, (Q i k j : ℚ) * (Q i l j : ℚ)) = (((n i * dn i : ℕ) : ℤ) : ℚ) * if k = l then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ℚ) (hQ i k l)
      push_cast at this ⊢
      rw [← this]
    have hn : (n i : ℚ) ≠ 0 := by exact_mod_cast hn0 i
    have hd : (dn i : ℚ) ≠ 0 := by exact_mod_cast hd0 i
    simp only [hs]
    by_cases hkl : k = l
    · subst hkl
      have hq : ((((n i * dn i : ℕ) : ℤ) : ℚ) * 1 / ((n i : ℚ) * (n i : ℚ)) * ((n i : ℚ) / (dn i : ℚ))) = 1 := by
        push_cast; field_simp
      rw [if_pos rfl, if_pos rfl, hq, Rat.cast_one]
    · have hne : (i, k) ≠ (i, l) := fun h => hkl (congrArg Prod.snd h)
      rw [if_neg hkl, if_neg hne]
      simp
  · have hne : (i, k) ≠ (i', l) := fun h => hi (congrArg Prod.fst h)
    rw [horth i i' hi, mul_zero, if_neg hne]

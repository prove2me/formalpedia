-- Prove2me | solution 1 for BoundedPrimeGap.zhangTheorem2_smooth_modulus_distribution
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T13:42:42.848608+00:00
-- url     : https://prove2.me/submissions/5640b6aa-f63d-417d-a8b3-b0256d279214
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface
import Theorems.hex_1b.hex_26.Thm_BoundedPrimeGap_zhangTheorem2_BV_combination
import Theorems.hex_1d.hex_16.Thm_BoundedPrimeGap_zhangTheorem2_TypeI_II
import Theorems.hex_2a.hex_21.Thm_BoundedPrimeGap_zhangTheorem2_TypeIII

open Filter
open BoundedPrimeGap

theorem solution {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) (A : ℝ) :
    ∃ C_T2 : ℝ, 0 < C_T2 ∧
    ∀ᶠ x : ℕ in atTop,
      zhangError x h ≤ C_T2 * (x : ℝ) / (Real.log x) ^ A := by
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [zhangTheorem2_BV_combination hh A,
                  zhangTheorem2_TypeI_II hh A,
                  zhangTheorem2_TypeIII hh A] with x hBV h12 h3
  rcases hBV with ⟨γ12s, γ3s, h12s, h3s, hxE⟩
  have hs12 := h12 γ12s h12s
  have hs3 := h3 γ3s h3s
  let T : ℝ := (x : ℝ) / (Real.log x) ^ A
  have hxE' :
      zhangError x h ≤ T / 3 +
        (γ12s.map (fun γ => zhangDeltaSum x h γ)).sum +
        (γ3s.map (fun γ => zhangDeltaSum x h γ)).sum := by
    dsimp [T]
    convert hxE using 1 <;> ring
  have hs12' : (γ12s.map (fun γ => zhangDeltaSum x h γ)).sum ≤ T / 3 := by
    dsimp [T]
    convert hs12 using 1 <;> ring
  have hs3' : (γ3s.map (fun γ => zhangDeltaSum x h γ)).sum ≤ T / 3 := by
    dsimp [T]
    convert hs3 using 1 <;> ring
  have hT : zhangError x h ≤ T := by linarith
  simpa [T] using hT


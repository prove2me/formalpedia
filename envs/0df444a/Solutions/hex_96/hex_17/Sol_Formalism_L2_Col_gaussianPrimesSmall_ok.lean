-- Prove2me | solution 1 for Formalism.L2.Col.gaussianPrimesSmall_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:11:10.729526+00:00
-- url     : https://prove2.me/submissions/7c713159-aeb4-4c28-91eb-08a5f9e646db

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Theorems.hex_8f.hex_b0.Thm_Formalism_L2_Col_prime_fourteen_billion_example
import Theorems.hex_2c.hex_21.Thm_Formalism_L2_Col_Primes_PiGCong_g_cong
import Theorems.hex_a8.hex_7a.Thm_Formalism_L2_Col_card_divs_of_norm
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_Col_conj_norm
import Theorems.hex_21.hex_c3.Thm_Formalism_L2_Col_gauss_Kq
import Theorems.hex_5a.hex_a4.Thm_Formalism_L2_Col_gauss_f
import Theorems.hex_69.hex_48.Thm_Formalism_L2_Col_gauss_rank
import Theorems.hex_13.hex_a6.Thm_Formalism_L2_Col_gz_cop
import Theorems.hex_e0.hex_1e.Thm_Formalism_L2_Col_gz_norm
import Theorems.hex_83.hex_e4.Thm_Formalism_L2_Col_norm_divs_of_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution : (gaussianPrimesSmall ι LL hE).Ok := by
  have n0 := gz_norm ι LL hE 5 2 29 (by norm_num)
  have n1 := gz_norm ι LL hE 2 1 5 (by norm_num)
  have nT := gz_norm ι LL hE 84101 84100 14145788201 (by norm_num)
  have p0 : Nat.Prime 29 := by norm_num
  have p1 : Nat.Prime 5 := by norm_num
  have hr := gauss_rank ι LL hE
  have hf := gauss_f ι LL hE
  exact
    { g_prime := Fin.forall_fin_two.2 ⟨p0, p1⟩
      piG_Kq := fun _ => gauss_Kq ι LL hE _
      piG_norm := Fin.forall_fin_two.2 ⟨n0, n1⟩
      piG_cop := Fin.forall_fin_two.2 ⟨gz_cop ι LL hE 5 2 3 (-1) (by norm_num), gz_cop ι LL hE 2 1 (-1) 1 (by norm_num)⟩
      vG_card := Fin.forall_fin_two.2
        ⟨(card_divs_of_norm _ hr p0 (conj_norm _ n0)).trans hf.symm, (card_divs_of_norm _ hr p1 (conj_norm _ n1)).trans hf.symm⟩
      vG_norm := Fin.forall_fin_two.2
        ⟨norm_divs_of_norm _ hr p0 (conj_norm _ n0), norm_divs_of_norm _ hr p1 (conj_norm _ n1)⟩
      g_cong := Fin.forall_fin_two.2 ⟨(by decide : 29 ≡ 1 [MOD 4]), (by decide : 5 ≡ 1 [MOD 4])⟩
      g_ne := (by decide : (29 : ℕ) ≠ 5)
      T_prime := fun _ => prime_fourteen_billion_example
      piT_Kq := fun _ => gauss_Kq ι LL hE _
      piT_norm := fun _ => nT
      piT_cop := fun _ => gz_cop ι LL hE 84101 84100 (-84100) 1 (by norm_num)
      vT_card := fun _ => (card_divs_of_norm _ hr prime_fourteen_billion_example nT).trans hf.symm
      vT_norm := fun _ => norm_divs_of_norm _ hr prime_fourteen_billion_example nT
      piT_cong := fun _ => by
        have e : (gaussianPrimesSmall ι LL hE).cond * ((gaussianPrimesSmall ι LL hE).g 0 * (gaussianPrimesSmall ι LL hE).g 1) ^ 2 = 84100 := by
          show 4 * (29 * 5) ^ 2 = 84100
          norm_num
        rw [e]
        refine ⟨gz ι LL hE 1 1, ?_⟩
        show gz ι LL hE 84101 84100 - 1 = _
        unfold gz
        push_cast
        ring
      T_ne_g := fun _ => Fin.forall_fin_two.2 ⟨(by norm_num : (14145788201 : ℕ) ≠ 29), (by norm_num : (14145788201 : ℕ) ≠ 5)⟩ }
end Formalism.L2.Col

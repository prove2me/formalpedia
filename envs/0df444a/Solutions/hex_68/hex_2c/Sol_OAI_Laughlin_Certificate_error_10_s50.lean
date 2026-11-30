-- Prove2me | solution 1 for OAI.Laughlin.Certificate.error_10_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T12:44:00.428206+00:00
-- url     : https://prove2.me/submissions/bed01fff-26bc-47e2-b1e2-21a9860e9464

import Mathlib
import Definitions.hex_01.hex_e5.Def_OAIQ050L010
import Theorems.hex_b1.hex_0c.Thm_OAI_Laughlin_Certificate_source_error_10_1_1_s50
import Theorems.hex_bb.hex_1e.Thm_OAI_Laughlin_Certificate_source_error_10_1_5_s50
import Theorems.hex_6e.hex_16.Thm_OAI_Laughlin_Certificate_source_error_10_1_9_s50
import Theorems.hex_22.hex_60.Thm_OAI_Laughlin_Certificate_source_error_10_3_1_s50
import Theorems.hex_4c.hex_d8.Thm_OAI_Laughlin_Certificate_source_error_10_3_7_s50
import Theorems.hex_6d.hex_6c.Thm_OAI_Laughlin_Certificate_source_error_10_3_9_s50
import Theorems.hex_fe.hex_c2.Thm_OAI_Laughlin_Certificate_source_error_10_5_1_s50
import Theorems.hex_09.hex_4a.Thm_OAI_Laughlin_Certificate_source_error_10_5_3_s50
import Theorems.hex_aa.hex_df.Thm_OAI_Laughlin_Certificate_source_error_10_5_5_s50
import Theorems.hex_a0.hex_33.Thm_OAI_Laughlin_Certificate_source_error_10_5_9_s50
import Theorems.hex_76.hex_20.Thm_OAI_Laughlin_Certificate_source_error_10_7_1_s50
import Theorems.hex_d0.hex_da.Thm_OAI_Laughlin_Certificate_source_error_10_7_3_s50
import Theorems.hex_da.hex_c3.Thm_OAI_Laughlin_Certificate_source_error_10_7_5_s50
import Theorems.hex_fc.hex_5a.Thm_OAI_Laughlin_Certificate_source_error_10_7_7_s50
import Theorems.hex_34.hex_7e.Thm_OAI_Laughlin_Certificate_source_error_10_7_9_s50
import Theorems.hex_36.hex_f3.Thm_OAI_Laughlin_Certificate_source_error_10_9_1_s50
import Theorems.hex_e4.hex_ec.Thm_OAI_Laughlin_Certificate_source_error_10_9_3_s50
import Theorems.hex_66.hex_fd.Thm_OAI_Laughlin_Certificate_source_error_10_9_5_s50
import Theorems.hex_d8.hex_85.Thm_OAI_Laughlin_Certificate_source_error_10_9_7_s50
import Theorems.hex_ed.hex_28.Thm_OAI_Laughlin_Certificate_source_error_10_9_9_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeRow10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_10_1_3_0 : RowCompute.yRowIntegralFast 10 1 3 (RowCompute.rows[0]!) =
    (1179481577503315176048684874875584303760921381646526054400000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_3_1 : RowCompute.yRowIntegralFast 10 1 3 (RowCompute.rows[1]!) =
    (3808580079510807494525154505240713601525223965222502400000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_3_2 : RowCompute.yRowIntegralFast 10 1 3 (RowCompute.rows[2]!) =
    (3047114270145231300254030795779897789688217886779663974400000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_3_3 : RowCompute.yRowIntegralFast 10 1 3 (RowCompute.rows[3]!) =
    (3174378540690214028515344677157200059548804260560896000000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_3_4 : RowCompute.yRowIntegralFast 10 1 3 (RowCompute.rows[4]!) =
    (10831745845708605030561628151940631317774179790697267200000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_3_5 : RowCompute.yRowIntegralFast 10 1 3 (RowCompute.rows[5]!) =
    (779445443057431724243852853685752120258652309668495360000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_3_6 : RowCompute.yRowIntegralFast 10 1 3 (RowCompute.rows[6]!) =
    (127409654331645329346642758441524269306809355148984320000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_7_0 : RowCompute.yRowIntegralFast 10 1 7 (RowCompute.rows[0]!) =
    (8889277710280167816966690895860773693806705928586028646400000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_7_1 : RowCompute.yRowIntegralFast 10 1 7 (RowCompute.rows[1]!) =
    (6961368902067217870814701128129671531436543954439372800000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_7_2 : RowCompute.yRowIntegralFast 10 1 7 (RowCompute.rows[2]!) =
    (3355947006278983502579592582432628605355585983260865331200000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_7_3 : RowCompute.yRowIntegralFast 10 1 7 (RowCompute.rows[3]!) =
    (2575824189323123164128005605276043836778377513447037337600000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_7_4 : RowCompute.yRowIntegralFast 10 1 7 (RowCompute.rows[4]!) =
    (-177365567883273131227503767679961232590004790443271782400000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_7_5 : RowCompute.yRowIntegralFast 10 1 7 (RowCompute.rows[5]!) =
    (1218779542424888373371772368873817728220987002198163456000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_1_7_6 : RowCompute.yRowIntegralFast 10 1 7 (RowCompute.rows[6]!) =
    (70439854730702621271743007361230820099116070467325132800000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeRow102
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_10_3_3_0 : RowCompute.yRowIntegralFast 10 3 3 (RowCompute.rows[0]!) =
    (375436119532883651035692137601181650560056611134295244800000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_3_1 : RowCompute.yRowIntegralFast 10 3 3 (RowCompute.rows[1]!) =
    (-419819387803002322044839157944723965725653255533363200000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_3_2 : RowCompute.yRowIntegralFast 10 3 3 (RowCompute.rows[2]!) =
    (-1171996605828807486929619444190410224618081368112784998400000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_3_3 : RowCompute.yRowIntegralFast 10 3 3 (RowCompute.rows[3]!) =
    (-837135394266418075492252231435681113586931728714511155200000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_3_4 : RowCompute.yRowIntegralFast 10 3 3 (RowCompute.rows[4]!) =
    (61575831224330915417907879717655912277565799674150912000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_3_5 : RowCompute.yRowIntegralFast 10 3 3 (RowCompute.rows[5]!) =
    (3411632341474926049557095268483256268306550665458483200000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_3_6 : RowCompute.yRowIntegralFast 10 3 3 (RowCompute.rows[6]!) =
    (-62484212688761792192672009220482890123267689891967795200000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_5_0 : RowCompute.yRowIntegralFast 10 3 5 (RowCompute.rows[0]!) =
    (785087747643110085317826568920274614519296809494380544000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_5_1 : RowCompute.yRowIntegralFast 10 3 5 (RowCompute.rows[1]!) =
    (190681242273948569158418475500825533837809102618624000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_5_2 : RowCompute.yRowIntegralFast 10 3 5 (RowCompute.rows[2]!) =
    (711137955871359072309613005090566697873018462991810560000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_5_3 : RowCompute.yRowIntegralFast 10 3 5 (RowCompute.rows[3]!) =
    (350692429224228994729601048816271473106160261917573120000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_5_4 : RowCompute.yRowIntegralFast 10 3 5 (RowCompute.rows[4]!) =
    (7211448379848369230177589829073891407084995502669824000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_5_5 : RowCompute.yRowIntegralFast 10 3 5 (RowCompute.rows[5]!) =
    (30906469836729970035282498304064865040300729316671488000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_3_5_6 : RowCompute.yRowIntegralFast 10 3 5 (RowCompute.rows[6]!) =
    (5122288052030436543112161768849174808266983470006272000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeRow103
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem computeRow_10_5_7_0 : RowCompute.yRowIntegralFast 10 5 7 (RowCompute.rows[0]!) =
    (1068075642404633103309673045448614116469774732832538624000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_5_7_1 : RowCompute.yRowIntegralFast 10 5 7 (RowCompute.rows[1]!) =
    (710338515902074020583843274623359396787089504731136000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_5_7_2 : RowCompute.yRowIntegralFast 10 5 7 (RowCompute.rows[2]!) =
    (580375085627931402664502362371822022827658257817927680000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_5_7_3 : RowCompute.yRowIntegralFast 10 5 7 (RowCompute.rows[3]!) =
    (115410589008732114243165504037203344187865671709753344000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_5_7_4 : RowCompute.yRowIntegralFast 10 5 7 (RowCompute.rows[4]!) =
    (-24590825319318657985152669249215334102538812691316736000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_5_7_5 : RowCompute.yRowIntegralFast 10 5 7 (RowCompute.rows[5]!) =
    (310934676282294843181586937263810699605073744917168128000000 : ℤ) := by
  decide +kernel

theorem computeRow_10_5_7_6 : RowCompute.yRowIntegralFast 10 5 7 (RowCompute.rows[6]!) =
    (16097630928421841009712597837011611601920848109240320000000 : ℤ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
open scoped BigOperators Matrix

theorem Y_expand (D r s : ℕ) : Y D r s =
    -(yRow D r s (rows[0]!) + (yRow D r s (rows[1]!) +
      (yRow D r s (rows[2]!) + (yRow D r s (rows[3]!) +
        (yRow D r s (rows[4]!) + (yRow D r s (rows[5]!) +
          (yRow D r s (rows[6]!) + 0))))))) / (10^14 : ℚ) := by rfl

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_Integral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem yEntry_eq_integral (D r s t : ℕ) (e f : ℕ × ℕ × ℤ)
    (ht : t ≤ 16) (hT : e.1 + e.2.1 + (f.1 + f.2.1 - t) ≤ 24) :
    yEntry D r s t e f = (yEntryIntegral D r s t e f : ℚ) / arithmeticScale := by
  rcases e with ⟨p,j,a⟩
  rcases f with ⟨q,l,b⟩
  dsimp at hT
  let T := p+j+(q+l-t)
  let z : ℤ := 1-2*((p : ℤ)+(j : ℤ)+(q+l-t : ℕ))+(p : ℤ)+(q : ℤ)-(t : ℤ)+((r : ℤ)+(s : ℤ))/2
  have hz : 0 ≤ 64+z := by dsimp [z,T]; omega
  have hexp : 65-2*((p : ℤ)+(j : ℤ)+(q+l-t : ℕ))+(p : ℤ)+(q : ℤ)-(t : ℤ)+((r : ℤ)+(s : ℤ))/2 = 64+z := by dsimp [z]; ring
  have hp : (2 : ℚ)^((64+z).toNat) = (2 : ℚ)^64 * (2 : ℚ)^z := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hz, zpow_add₀ (by norm_num)]
    norm_num
  have hTD : T-D ≤ 24 := by dsimp [T]; omega
  have hf : ((T-D).factorial : ℚ) * ((24 : ℕ).descFactorial (24-(T-D)) : ℚ) = (Nat.factorial 24 : ℚ) := by
    have hn := Nat.factorial_mul_descFactorial (n := 24) (k := 24-(T-D)) (by omega)
    rw [Nat.sub_sub_self hTD] at hn
    exact_mod_cast hn
  dsimp [yEntry, yEntryIntegral]
  split_ifs with hd
  · change _ = _ / arithmeticScale
    rw [hexp]
    push_cast
    rw [hp]
    change _ = _ / ((2 : ℚ)^64 * (Nat.factorial 24 : ℚ))
    rw [← hf]
    have hn : ((T-D).factorial : ℚ) ≠ 0 := by positivity
    have hm : ((24 : ℕ).descFactorial (24-(T-D)) : ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hf
      exact (ne_of_gt (show (0 : ℚ) < (Nat.factorial 24 : ℚ) by positivity)) hf.symm
    change _ = _ / ((2 : ℚ)^64 * (((T-D).factorial : ℚ) * ((24 : ℕ).descFactorial (24-(T-D)) : ℚ)))
    field_simp
    ring
  · simp

private theorem sum_integral {Element : Type*} (xs : List Element) (f : Element → ℤ) (c : ℚ) :
    (xs.map (fun x => (f x : ℚ)/c)).sum = ((xs.map f).sum : ℚ)/c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_div]

theorem yRow_eq_integral (D r s : ℕ) (row : ℕ × ℤ × List (ℕ × ℕ × ℤ))
    (ht : row.1 ≤ 16)
    (hT : ∀ e ∈ row.2.2, ∀ f ∈ row.2.2,
      e.1 + e.2.1 + (f.1 + f.2.1 - row.1) ≤ 24) :
    yRow D r s row = (yRowIntegral D r s row : ℚ) / arithmeticScale := by
  unfold yRow yRowIntegral
  calc
    _ = (row.2.2.map (fun e => (row.2.2.map (fun f =>
        (yEntryIntegral D r s row.1 e f : ℚ)/arithmeticScale)).sum)).sum := by
      congr 1
      apply List.map_congr_left
      intro e he
      congr 1
      apply List.map_congr_left
      intro f hf
      exact yEntry_eq_integral D r s row.1 e f ht (hT e he f hf)
    _ = _ := by simp_rw [sum_integral]

theorem rows_integral_bounds : ∀ row ∈ rows, row.1 ≤ 16 ∧
    ∀ e ∈ row.2.2, ∀ f ∈ row.2.2,
      e.1 + e.2.1 + (f.1 + f.2.1 - row.1) ≤ 24 := by
  decide +kernel

theorem source_yRow_eq_integral (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (yRowIntegral D r s (rows[n]!) : ℚ) / arithmeticScale := by
  have hm : rows[n]! ∈ rows := by
    interval_cases n <;> decide +kernel
  exact yRow_eq_integral D r s _ (rows_integral_bounds _ hm).1 (rows_integral_bounds _ hm).2

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_FastChoose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem U_eq_fast (c z T p : ℕ) : U c z T p = UFast c z T p := by
  simp only [U, UFast, Nat.choose_eq_fast_choose]

theorem V_eq_fast (r D T p j k : ℕ) : V r D T p j k = VFast r D T p j k := by
  simp only [V, VFast, U_eq_fast]

theorem yEntryIntegral_eq_fast (D r s t : ℕ) (e f : ℕ × ℕ × ℤ) :
    yEntryIntegral D r s t e f = yEntryIntegralFast D r s t e f := by
  simp only [yEntryIntegral, yEntryIntegralFast, V_eq_fast]

theorem yRowIntegral_eq_fast (D r s : ℕ) (row : ℕ × ℤ × List (ℕ × ℕ × ℤ)) :
    yRowIntegral D r s row = yRowIntegralFast D r s row := by
  simp only [yRowIntegral, yRowIntegralFast, yEntryIntegral_eq_fast]

theorem source_yRow_eq_fastIntegral (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (yRowIntegralFast D r s (rows[n]!) : ℚ) / arithmeticScale := by
  rw [source_yRow_eq_integral D r s n hn, yRowIntegral_eq_fast]

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_RowBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_yRow_eq_rowCompute (D r s n : ℕ) (hn : n < 7) :
    yRow D r s (rows[n]!) = (RowCompute.yRowIntegralFast D r s (RowCompute.rows[n]!) : ℚ) / arithmeticScale := by
  exact source_yRow_eq_fastIntegral D r s n hn

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_error_10_1_3 : Y 10 1 3 = (-1219963203744052188572919/167772160000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 10 1 3 0 (by decide),
    source_yRow_eq_rowCompute 10 1 3 1 (by decide),
    source_yRow_eq_rowCompute 10 1 3 2 (by decide),
    source_yRow_eq_rowCompute 10 1 3 3 (by decide),
    source_yRow_eq_rowCompute 10 1 3 4 (by decide),
    source_yRow_eq_rowCompute 10 1 3 5 (by decide),
    source_yRow_eq_rowCompute 10 1 3 6 (by decide),
    computeRow_10_1_3_0, computeRow_10_1_3_1, computeRow_10_1_3_2, computeRow_10_1_3_3, computeRow_10_1_3_4, computeRow_10_1_3_5, computeRow_10_1_3_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_10_1_7 : Y 10 1 7 = (-4673143458544379455879083/335544320000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 10 1 7 0 (by decide),
    source_yRow_eq_rowCompute 10 1 7 1 (by decide),
    source_yRow_eq_rowCompute 10 1 7 2 (by decide),
    source_yRow_eq_rowCompute 10 1 7 3 (by decide),
    source_yRow_eq_rowCompute 10 1 7 4 (by decide),
    source_yRow_eq_rowCompute 10 1 7 5 (by decide),
    source_yRow_eq_rowCompute 10 1 7 6 (by decide),
    computeRow_10_1_7_0, computeRow_10_1_7_1, computeRow_10_1_7_2, computeRow_10_1_7_3, computeRow_10_1_7_4, computeRow_10_1_7_5, computeRow_10_1_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_10_3_3 : Y 10 3 3 = (23917264894764854794377/16777216000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 10 3 3 0 (by decide),
    source_yRow_eq_rowCompute 10 3 3 1 (by decide),
    source_yRow_eq_rowCompute 10 3 3 2 (by decide),
    source_yRow_eq_rowCompute 10 3 3 3 (by decide),
    source_yRow_eq_rowCompute 10 3 3 4 (by decide),
    source_yRow_eq_rowCompute 10 3 3 5 (by decide),
    source_yRow_eq_rowCompute 10 3 3 6 (by decide),
    computeRow_10_3_3_0, computeRow_10_3_3_1, computeRow_10_3_3_2, computeRow_10_3_3_3, computeRow_10_3_3_4, computeRow_10_3_3_5, computeRow_10_3_3_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_10_3_5 : Y 10 3 5 = (-13854999171694482915831/8388608000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 10 3 5 0 (by decide),
    source_yRow_eq_rowCompute 10 3 5 1 (by decide),
    source_yRow_eq_rowCompute 10 3 5 2 (by decide),
    source_yRow_eq_rowCompute 10 3 5 3 (by decide),
    source_yRow_eq_rowCompute 10 3 5 4 (by decide),
    source_yRow_eq_rowCompute 10 3 5 5 (by decide),
    source_yRow_eq_rowCompute 10 3 5 6 (by decide),
    computeRow_10_3_5_0, computeRow_10_3_5_1, computeRow_10_3_5_2, computeRow_10_3_5_3, computeRow_10_3_5_4, computeRow_10_3_5_5, computeRow_10_3_5_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem source_error_10_5_7 : Y 10 5 7 = (-121198635809384297528619/67108864000000000000 : ℚ) := by
  rw [Y_expand, source_yRow_eq_rowCompute 10 5 7 0 (by decide),
    source_yRow_eq_rowCompute 10 5 7 1 (by decide),
    source_yRow_eq_rowCompute 10 5 7 2 (by decide),
    source_yRow_eq_rowCompute 10 5 7 3 (by decide),
    source_yRow_eq_rowCompute 10 5 7 4 (by decide),
    source_yRow_eq_rowCompute 10 5 7 5 (by decide),
    source_yRow_eq_rowCompute 10 5 7 6 (by decide),
    computeRow_10_5_7_0, computeRow_10_5_7_1, computeRow_10_5_7_2, computeRow_10_5_7_3, computeRow_10_5_7_4, computeRow_10_5_7_5, computeRow_10_5_7_6]
  norm_num [arithmeticScale, Nat.factorial]

theorem error_10_s50_oai : errorRational 10 = candidateY_10 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact source_error_10_1_1_s50
  · exact source_error_10_1_3
  · exact source_error_10_1_5_s50
  · exact source_error_10_1_7
  · exact source_error_10_1_9_s50
  · exact source_error_10_3_1_s50
  · exact source_error_10_3_3
  · exact source_error_10_3_5
  · exact source_error_10_3_7_s50
  · exact source_error_10_3_9_s50
  · exact source_error_10_5_1_s50
  · exact source_error_10_5_3_s50
  · exact source_error_10_5_5_s50
  · exact source_error_10_5_7
  · exact source_error_10_5_9_s50
  · exact source_error_10_7_1_s50
  · exact source_error_10_7_3_s50
  · exact source_error_10_7_5_s50
  · exact source_error_10_7_7_s50
  · exact source_error_10_7_9_s50
  · exact source_error_10_9_1_s50
  · exact source_error_10_9_3_s50
  · exact source_error_10_9_5_s50
  · exact source_error_10_9_7_s50
  · exact source_error_10_9_9_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.error_10_s50_oai := @OAI.Laughlin.Certificate.error_10_s50_oai

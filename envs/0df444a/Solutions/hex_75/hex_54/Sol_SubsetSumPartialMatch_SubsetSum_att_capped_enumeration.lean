-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.att_capped_enumeration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:26:15.436813+00:00
-- url     : https://prove2.me/submissions/9bf6943a-ab51-4b7e-835e-f9c562146601

import Definitions.hex_df.hex_66.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_MA
import Definitions.hex_4f.hex_3c.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_N
import Definitions.hex_86.hex_55.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_MB
import Definitions.hex_55.hex_9a.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_M
import Definitions.hex_2f.hex_ac.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_T
import Definitions.hex_cc.hex_97.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_K
import Definitions.hex_ed.hex_c3.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_W
import Mathlib.Data.Nat.Choose.Bounds
import Definitions.hex_3d.hex_68.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_AA
import Theorems.hex_d6.hex_a9.Thm_SubsetSumPartialMatch_SubsetSum_att_split_program
set_option maxHeartbeats 1000000
namespace SubsetSumPartialMatch.SubsetSum
namespace VM
section MAIN4
variable {K Wb : ℕ} {low : ℕ → ℤ}

def o13 : List Op := [.mul 21 2 2, .mul 21 21 20, .mul 22 4 5, .mul 22 21 22, .div 22 22 3,
  .mul 23 6 7, .mul 23 23 8, .mul 23 23 9, .mul 23 21 23, .div 23 23 3,
  .mul 24 16 6, .mul 25 16 7, .mul 26 5 12, .mul 27 25 12, .sub 28 44 17, .mul 29 17 19,
  .add 29 29 18]

def L13 : List (ℕ × ℕ) := [(2, 5), (3, 60), (4, 67), (5, 68), (6, 69), (7, 71), (8, 72), (9, 74),
  (16, 17), (17, 8), (18, 9), (19, 10)]

def St13 : List (ℕ × ℕ) := [(22, 15), (23, 16), (24, 75), (25, 76), (26, 77), (27, 78), (28, 79),
  (29, 80)]

def P13S : Stm := phS [(20, 16)] L13 St13 (.ops o13)

theorem Sem_P13 (n' t a1 a2 b1 b2 pw bn nt α β V : ℕ) (τ : ℤ) (σ : St) (hR : RegK σ)
    (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = n') (h60 : σ 19 60 = t) (h67 : σ 19 67 = a1) (h68 : σ 19 68 = a2)
    (h69 : σ 19 69 = b1) (h71 : σ 19 71 = b2) (h72 : σ 19 72 = pw) (h74 : σ 19 74 = bn)
    (h17 : σ 19 17 = nt) (h8 : σ 19 8 = α) (h9 : σ 19 9 = β) (h10 : σ 19 10 = τ)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : n' * n' * 16 + a1 * a2 + n' * n' * 16 * (a1 * a2) + b1 * b2 + b1 * b2 * pw +
      b1 * b2 * pw * bn + n' * n' * 16 * (b1 * b2 * pw * bn) + nt * b1 + nt * b2 * 2 + a2 * 2 +
      α + β + n' + t + a1 + a2 + b1 + b2 + pw + bn + nt + 100 ≤ V)
    (hτ0 : |τ| ≤ V) (hτ1 : |(α : ℤ) * τ| + β ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P13S σ (fun y => Keep σ y [] [15, 16, 75, 76, 77, 78, 79, 80] ∧
      y 19 15 = ((n' * n' * 16 * (a1 * a2) / t : ℕ) : ℤ) ∧
      y 19 16 = ((n' * n' * 16 * (b1 * b2 * pw * bn) / t : ℕ) : ℤ) ∧
      y 19 75 = ((nt * b1 : ℕ) : ℤ) ∧ y 19 76 = ((nt * b2 : ℕ) : ℤ) ∧
      y 19 77 = ((a2 * 2 : ℕ) : ℤ) ∧ y 19 78 = ((nt * b2 * 2 : ℕ) : ℤ) ∧
      y 19 79 = -(α : ℤ) ∧ y 19 80 = (α : ℤ) * τ + β)
      (((60 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hab : |(α : ℤ) * τ| ≤ V := by have := abs_nonneg ((α : ℤ) * τ); linarith
  set v : ℕ → ℤ := fun i => if i = 15 then ((n' * n' * 16 * (a1 * a2) / t : ℕ) : ℤ) else
    if i = 16 then ((n' * n' * 16 * (b1 * b2 * pw * bn) / t : ℕ) : ℤ) else
    if i = 75 then ((nt * b1 : ℕ) : ℤ) else if i = 76 then ((nt * b2 : ℕ) : ℤ) else
    if i = 77 then ((a2 * 2 : ℕ) : ℤ) else if i = 78 then ((nt * b2 * 2 : ℕ) : ℤ) else
    if i = 79 then -(α : ℤ) else (α : ℤ) * τ + β with hv
  have hd1 : n' * n' * 16 * (a1 * a2) / t ≤ n' * n' * 16 * (a1 * a2) := Nat.div_le_self _ _
  have hd2 : n' * n' * 16 * (b1 * b2 * pw * bn) / t ≤ n' * n' * 16 * (b1 * b2 * pw * bn) :=
    Nat.div_le_self _ _
  refine Sem.mono _ _ _ _ _ _ (Sem_phase [(20, 16)] L13 St13 (.ops o13) []
    (fun _ => True) v V σ (((17 : ℕ) : ℝ) * U K Wb) hR h99 hK hVW hPFV (by omega) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; norm_num <;> omega)
    (by intro p hp; simp only [L13, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by omega, by simp, by omega⟩)
    (by decide) (fun _ _ _ _ => trivial) ?_
    (by intro s hs; simp only [St13, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by norm_num, by omega, ?_⟩ <;> simp only [hv, Nat.reduceEqDiff, ↓reduceIte]
        all_goals first
          | (rw [abs_neg, Nat.abs_cast]; norm_cast; omega)
          | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; omega)
          | omega
          | (calc |(α : ℤ) * τ + β| ≤ |(α : ℤ) * τ| + |(β : ℤ)| := abs_add_le _ _
              _ ≤ V := by rw [Nat.abs_cast]; exact hτ1))
    (by decide)) (fun y h => ⟨h.1, h.2.1 (22, 15) (by simp [St13]), h.2.1 (23, 16) (by simp [St13]),
      h.2.1 (24, 75) (by simp [St13]), h.2.1 (25, 76) (by simp [St13]),
      h.2.1 (26, 77) (by simp [St13]), h.2.1 (27, 78) (by simp [St13]),
      h.2.1 (28, 79) (by simp [St13]), h.2.1 (29, 80) (by simp [St13])⟩) ?_
  · intro x hS hL g hf
    have xl : ∀ p ∈ L13, x 1 p.1 = σ 19 p.2 := hL
    have x2 : x 1 2 = n' := by rw [xl (2, 5) (by simp [L13]), h5]
    have x3 : x 1 3 = t := by rw [xl (3, 60) (by simp [L13]), h60]
    have x4 : x 1 4 = a1 := by rw [xl (4, 67) (by simp [L13]), h67]
    have x5 : x 1 5 = a2 := by rw [xl (5, 68) (by simp [L13]), h68]
    have x6 : x 1 6 = b1 := by rw [xl (6, 69) (by simp [L13]), h69]
    have x7 : x 1 7 = b2 := by rw [xl (7, 71) (by simp [L13]), h71]
    have x8 : x 1 8 = pw := by rw [xl (8, 72) (by simp [L13]), h72]
    have x9 : x 1 9 = bn := by rw [xl (9, 74) (by simp [L13]), h74]
    have x16 : x 1 16 = nt := by rw [xl (16, 17) (by simp [L13]), h17]
    have x17 : x 1 17 = α := by rw [xl (17, 8) (by simp [L13]), h8]
    have x18 : x 1 18 = β := by rw [xl (18, 9) (by simp [L13]), h9]
    have x19 : x 1 19 = τ := by rw [xl (19, 10) (by simp [L13]), h10]
    have x20 : x 1 20 = 16 := hS (20, 16) (by simp)
    have x12 : x 1 12 = 2 := by rw [g 12 (by simp), hR.2.1]
    have x44 : x 1 44 = 0 := by rw [g 44 (by simp), hR.2.2.2]
    refine Sem_opsI _ _ _ _ (by simp [o13, Op.regs]) ?_ ⟨?_, ?_, ?_, trivial⟩ (by norm_num [o13])
    · simp only [o13, okOps, Op.ok, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
        and_true, false_and, and_false, x2, x3, x4, x5, x6, x7, x8, x9, x16, x17, x18, x19, x20,
        x12, x44]
      clear * - hV hτ0 hτ1 hab hd1 hd2 hVW hK
      repeat' (first | apply And.intro | exact trivial)
      all_goals apply wlV hVW
      all_goals first
        | assumption
        | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; omega)
        | (norm_num; omega)
        | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; push_cast [Int.natCast_div]; omega)
    · intro s hs; simp only [St13, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hv, o13, runOps, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
          and_true, false_and, and_false, x2, x3, x4, x5, x6, x7, x8, x9, x16, x17, x18,
          x19, x20, x12, x44] <;> push_cast <;> ring
    · intro t' i ht _; simp [o13, runOps, Op.sem, vupd_apply, ht]
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [o13, runOps, Op.sem, vupd_apply]
  · rw [show L13.length = 12 from rfl, show St13.length = 8 from rfl]; norm_num; linarith

end MAIN4
end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

section MAIN6
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem.bud {a b : Stm} {σ : St} {R₁ R : St → Prop} {c₁ c : ℝ}
    (ha : Sem K Wb low a σ R₁ c₁) (hb : ∀ σ₁, R₁ σ₁ → Sem K Wb low b σ₁ R (c - c₁)) :
    Sem K Wb low (.seq a b) σ R c := by
  have := Sem.seq' ha hb; simpa using this

theorem keep_PFV {σ y : St} {fr idx : List ℕ} {V : ℕ} (hk : Keep σ y fr idx)
    (hσ : ∀ i, |σ 19 i| ≤ V) (hy : ∀ i ∈ idx, |y 19 i| ≤ V) : ∀ i, |y 19 i| ≤ V := fun i => by
  by_cases h : i ∈ idx
  · exact hy i h
  · rw [hk.2.2.1 i h]; exact hσ i

def c1S : Stm := phS [(5, 0), (7, 19), (8, 144), (9, 17), (1, 0), (6, 3)] [] [] cpS
def c2S : Stm := phS [(5, 0), (7, 3), (8, 0), (9, 17), (1, 3)] [(6, 145)] [] cpS
def c3S : Stm := phS [(5, 0), (7, 19), (8, 140), (9, 17), (6, 4)] [(1, 151)] [] cpS
def c4S : Stm := phS [(5, 0), (7, 15), (8, 0), (9, 17)] [(1, 147), (6, 148)] [] cpS
def c5S : Stm := phS [(5, 0), (7, 16), (8, 0), (9, 17)] [(1, 149), (6, 150)] [] cpS
def finS : Stm := .seq (.ops (ldOps [(31, 144)])) (.ops [.add 98 31 44, .set 99 17])

def P16N : Stm := .seq P16a (.seq c1S (.seq c2S (.seq c3S (.seq c4S (.seq c5S finS)))))

def abortS : Stm := .ops [.set 2 17, .set 3 0, .set 4 1, .wr 2 3 4, .set 3 1, .set 4 (-1),
  .wr 2 3 4, .set 98 0, .set 99 17]

def P16S : Stm := .ite 0 abortS P16N

theorem Sem_abort (V : ℕ) (σ : St) (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 20 ≤ V) :
    Sem K Wb low abortS σ (fun y => y 1 98 = 0 ∧ y 1 99 = 17 ∧ y 17 0 = 1 ∧ y 17 1 = -1 ∧
      ∀ j, 2 ≤ j → y 17 j = σ 17 j) (((9 : ℕ) : ℝ) * U K Wb) := by
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hW1 : 1 ≤ Wb := le_trans (by unfold wordLen; omega) hVW
  refine Sem_opsI _ _ _ _ (by simp [abortS, Op.regs]) ?_ ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩
    (by norm_num [abortS])
  · simp only [abortS, okOps, Op.ok, Op.sem, vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and,
      and_true, false_and, and_false]
    repeat' (first | apply And.intro | exact trivial)
    all_goals first | omega | exact hW1 | (apply hb; norm_num; omega) | norm_num
  all_goals simp [abortS, runOps, Op.sem, vupd_apply]
  omega

theorem Sem_P16N (n' w ℓ A B V : ℕ) (τ : ℤ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = n') (h10 : σ 19 10 = τ) (h7 : σ 19 7 = w) (h12 : σ 19 12 = ℓ)
    (h118 : σ 19 118 = A) (h138 : σ 19 138 = B) (h17 : ∀ j, σ 17 j = 0)
    (h3 : ∀ j, |σ 3 j| ≤ V) (h15 : ∀ j, |σ 15 j| ≤ V) (h16 : ∀ j, |σ 16 j| ≤ V)
    (hK : 20 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : A * n' + B * n' + n' + w + ℓ + A + B + 200 ≤ V) (hτ : |τ| ≤ V)
    (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P16N σ (fun y => y 1 98 = ((n' + 6 + (A + B) * n' : ℕ) : ℤ) ∧ y 1 99 = 17 ∧
      y 17 0 = ((n' + 6 + (A + B) * n' : ℕ) : ℤ) ∧ y 17 1 = n' ∧ y 17 2 = τ ∧
      (∀ j < n', y 17 (3 + j) = σ 3 j) ∧ y 17 (n' + 3) = w ∧ y 17 (n' + 4) = ℓ ∧
      y 17 (n' + 5) = A ∧ y 17 (n' + 6) = B ∧
      (∀ i < A * n', y 17 (n' + 7 + i) = σ 15 i) ∧
      (∀ i < B * n', y 17 (n' + 7 + A * n' + i) = σ 16 i) ∧ (∀ j, |y 17 j| ≤ V))
      (((7 * (n' + A * n' + B * n') + 200 : ℕ) : ℝ) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have e1 : (n' + 6 + (A + B) * n') = A * n' + B * n' + n' + 6 := by ring
  unfold P16N
  refine Sem.bud (c₁ := ((60 : ℕ) : ℝ) * U K Wb)
    (Sem_P16a n' w ℓ A B V τ σ hR h99 h5 h10 h7 h12 h118 h138 hK hVW hV hτ hPFV) ?_
  rintro y1 ⟨k1, a140, a141, a142, a143, a144, a145, a146, a147, a148, a149, a150, a151⟩
  have P1 : ∀ i, |y1 19 i| ≤ V := keep_PFV k1 hPFV (by
    intro i hi; simp only [St16a, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [a140, a141, a142, a143, a144, a145, a146, a147, a148, a149, a150, a151] <;>
      first | exact hτ | (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; rw [e1]; clear * - hV; omega) |
        (rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; norm_cast; clear * - hV; omega))
  have y1f : ∀ t i, t ≠ 1 → t ≠ 19 → y1 t i = σ t i := fun t i h1 h2 => k1.2.2.2 t i h1 h2 (by simp)

  refine Sem.bud (c₁ := ((6 + 2 * 0 + 7 * 3 + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 19), (8, 144), (9, 17), (1, 0), (6, 3)] [] 19 144 17 0 3
      V y1 k1.1 k1.2.1 hK hVW P1 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by simp) (by decide)
      (fun x hS _ => ⟨hS (5, 0) (by simp), hS (6, 3) (by simp), hS (7, 19) (by simp),
        hS (8, 144) (by simp), hS (9, 17) (by simp), hS (1, 0) (by simp)⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => P1 _) (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y2 ⟨k2, e2⟩
  have P2 : ∀ i, |y2 19 i| ≤ V := keep_PFV k2 P1 (by simp)
  have y2p : ∀ i, y2 19 i = y1 19 i := fun i => k2.2.2.1 i (by simp)
  have y2f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y2 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k2.2.2.2 t i h1 h2 (by simpa using h3), y1f t i h1 h2]

  refine Sem.bud (c₁ := ((5 + 2 * 1 + 7 * n' + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 3), (8, 0), (9, 17), (1, 3)] [(6, 145)] 3 0 17 3 n'
      V y2 k2.1 k2.2.1 hK hVW P2 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), by rw [hL (6, 145) (by simp), y2p, a145],
        hS (7, 3) (by simp), hS (8, 0) (by simp), hS (9, 17) (by simp), hS (1, 3) (by simp)⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => by rw [y2f 3 _ (by norm_num) (by norm_num) (by norm_num)]; exact h3 _)
      (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y3 ⟨k3, e3⟩
  have P3 : ∀ i, |y3 19 i| ≤ V := keep_PFV k3 P2 (by simp)
  have y3p : ∀ i, y3 19 i = y1 19 i := fun i => by rw [k3.2.2.1 i (by simp), y2p]
  have y3f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y3 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k3.2.2.2 t i h1 h2 (by simpa using h3), y2f t i h1 h2 h3]

  refine Sem.bud (c₁ := ((5 + 2 * 1 + 7 * 4 + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 19), (8, 140), (9, 17), (6, 4)] [(1, 151)] 19 140 17
      (n' + 3) 4 V y3 k3.1 k3.2.1 hK hVW P3 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), hS (6, 4) (by simp), hS (7, 19) (by simp),
        hS (8, 140) (by simp), hS (9, 17) (by simp), by rw [hL (1, 151) (by simp), y3p, a151]⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => P3 _) (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y4 ⟨k4, e4⟩
  have P4 : ∀ i, |y4 19 i| ≤ V := keep_PFV k4 P3 (by simp)
  have y4p : ∀ i, y4 19 i = y1 19 i := fun i => by rw [k4.2.2.1 i (by simp), y3p]
  have y4f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y4 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k4.2.2.2 t i h1 h2 (by simpa using h3), y3f t i h1 h2 h3]

  refine Sem.bud (c₁ := ((4 + 2 * 2 + 7 * (A * n') + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 15), (8, 0), (9, 17)] [(1, 147), (6, 148)] 15 0 17
      (n' + 7) (A * n') V y4 k4.1 k4.2.1 hK hVW P4 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), by rw [hL (6, 148) (by simp), y4p, a148],
        hS (7, 15) (by simp), hS (8, 0) (by simp), hS (9, 17) (by simp),
        by rw [hL (1, 147) (by simp), y4p, a147]⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => by rw [y4f 15 _ (by norm_num) (by norm_num) (by norm_num)]; exact h15 _)
      (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y5 ⟨k5, e5⟩
  have P5 : ∀ i, |y5 19 i| ≤ V := keep_PFV k5 P4 (by simp)
  have y5p : ∀ i, y5 19 i = y1 19 i := fun i => by rw [k5.2.2.1 i (by simp), y4p]
  have y5f : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 17 → y5 t i = σ t i := fun t i h1 h2 h3 => by
    rw [k5.2.2.2 t i h1 h2 (by simpa using h3), y4f t i h1 h2 h3]

  refine Sem.bud (c₁ := ((4 + 2 * 2 + 7 * (B * n') + 7 : ℕ) : ℝ) * U K Wb)
    (Sem.cost_mono (Sem_cpPh [(5, 0), (7, 16), (8, 0), (9, 17)] [(1, 149), (6, 150)] 16 0 17
      (n' + 7 + A * n') (B * n') V y5 k5.1 k5.2.1 hK hVW P5 (by omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact ⟨by omega, by simp, by omega⟩)
      (by decide)
      (fun x hS hL => ⟨hS (5, 0) (by simp), by rw [hL (6, 150) (by simp), y5p, a150],
        hS (7, 16) (by simp), hS (8, 0) (by simp), hS (9, 17) (by simp),
        by rw [hL (1, 149) (by simp), y5p, a149]⟩)
      (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (fun i _ => by rw [y5f 16 _ (by norm_num) (by norm_num) (by norm_num)]; exact h16 _)
      (by omega)) (le_of_eq (by simp; ring))) ?_
  rintro y6 ⟨k6, e6⟩
  have y6p : ∀ i, y6 19 i = y1 19 i := fun i => by rw [k6.2.2.1 i (by simp), y5p]

  have F : ∀ j, y6 17 j = if n' + 7 + A * n' ≤ j ∧ j < n' + 7 + A * n' + B * n' then
      σ 16 (j - (n' + 7 + A * n')) else if n' + 7 ≤ j ∧ j < n' + 7 + A * n' then
      σ 15 (j - (n' + 7)) else if n' + 3 ≤ j ∧ j < n' + 3 + 4 then y1 19 (140 + (j - (n' + 3)))
      else if 3 ≤ j ∧ j < 3 + n' then σ 3 (j - 3) else if j < 3 then y1 19 (144 + j) else 0 := by
    intro j
    rw [e6, y5f 16 _ (by norm_num) (by norm_num) (by norm_num), e5,
      y4f 15 _ (by norm_num) (by norm_num) (by norm_num), e4, y3p, e3,
      y2f 3 _ (by norm_num) (by norm_num) (by norm_num), e2, y1f 17 _ (by norm_num) (by norm_num),
      h17]
    simp only [zero_add, Nat.zero_le, true_and, Nat.sub_zero]
  have r140 : ∀ k, k < 4 → y1 19 (140 + k) = [(w : ℤ), ℓ, A, B].getD k 0 := by
    intro k hk; interval_cases k <;> simp [a140, a141, a142, a143]

  refine Sem.bud (c₁ := ((2 : ℕ) : ℝ) * U K Wb) (Sem_slK 19 V [] [(31, 144)] y6 _ (by norm_num) (by omega) hVW (by omega)
    k6.2.1 (by simp) (by simp) (by simp) (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by omega, by rw [y6p]; exact P1 _⟩) (by norm_num)) ?_
  rintro x ⟨-, hLx, hrx, hfx⟩
  have x31 : x 1 31 = ((n' + 6 + (A + B) * n' : ℕ) : ℤ) := by
    rw [hLx (31, 144) (by simp), y6p, a144]
  have x44 : x 1 44 = 0 := by
    rw [hrx 44 (by omega) (by simp) (by simp), k6.1.2.2.2]
  have hW1 : 1 ≤ Wb := le_trans (by unfold wordLen; omega) hVW
  refine Sem.cost_mono (c := ((2 : ℕ) : ℝ) * U K Wb) (Sem_opsI _ _ _ _ (by simp [Op.regs]) ?_
    ⟨?_, ?_, ?_⟩ (by norm_num)) ?_
  · simp only [okOps, Op.ok, Op.sem, vupd_apply, x31, x44]
    refine ⟨⟨wlV hVW (by rw [abs_of_nonneg (by positivity)]; norm_cast; rw [e1]; omega),
      wlV hVW (by simp)⟩, wlV hVW (by norm_num; omega), trivial⟩
  · simp [runOps, Op.sem, vupd_apply, x31, x44]
  · simp [runOps, Op.sem, vupd_apply]
  · have G : ∀ j, runOps low [.add 98 31 44, .set 99 17] x 17 j = y6 17 j := fun j => by
      simp [runOps, Op.sem, vupd_apply, hfx 17 j (by norm_num)]
    simp only [G, F]
    refine ⟨?_, ?_, ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [a144]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [a145]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [a146]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 3 - (n' + 3) = 0 by omega,
        r140 0 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 4 - (n' + 3) = 1 by omega,
        r140 1 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 5 - (n' + 3) = 2 by omega,
        r140 2 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show n' + 6 - (n' + 3) = 3 by omega,
        r140 3 (by norm_num)]; rfl
    · rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_pos (by omega)]; congr 1; omega
    · split_ifs
      · exact h16 _
      · exact h15 _
      · exact P1 _
      · exact h3 _
      · exact P1 _
      · simp
  · have hA : (0 : ℝ) ≤ (A : ℝ) * n' := by positivity
    have hB : (0 : ℝ) ≤ (B : ℝ) * n' := by positivity
    have hn : (0 : ℝ) ≤ (n' : ℝ) := by positivity
    push_cast; nlinarith [mul_nonneg hA hU, mul_nonneg hB hU, mul_nonneg hn hU]

end MAIN6

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem zf_padZ {n : ℕ} (z : Fin n → ℤ) (j : ℕ) : zf (padZ z) j = zf z j := by
  unfold zf padZ
  by_cases h : j < n
  · have : j < padLen n := by unfold padLen; omega
    simp [h, this]
  · by_cases h' : j < padLen n <;> simp [h, h']

theorem padZ_sum {n : ℕ} (z : Fin n → ℤ) :
    ∑ i : Fin (padLen n), (padZ z i).natAbs = ∑ j ∈ Finset.range n, (zf z j).natAbs := by
  have h1 : ∑ i : Fin (padLen n), (padZ z i).natAbs =
      ∑ j ∈ Finset.range (padLen n), (zf z j).natAbs := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (zf z j).natAbs)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zf_padZ z i.val]; simp [zf, i.isLt]
  rw [h1]; symm
  apply Finset.sum_subset (by intro j; simp only [Finset.mem_range]; unfold padLen; omega)
  intro j _ hj; simp only [Finset.mem_range] at hj; simp [zf, hj]

theorem log_le_Wb {X V Wb : ℕ} (hX : X ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) : Nat.log 2 X ≤ Wb := by
  rcases Nat.eq_zero_or_pos X with h | h
  · subst h; simp
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 h.ne'
  have h2 : X < 2 ^ Nat.size X := Nat.lt_size_self X
  have h3 : Nat.log 2 X < Nat.size X :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 h2)
  have h4 : Nat.size X ≤ Nat.size V := Nat.size_le_size hX
  have h5 : wordLen (V : ℤ) = Nat.size V + 1 := by simp [wordLen]
  omega

def Dn {n : ℕ} (z : Fin n → ℤ) : ℕ := ∑ j ∈ Finset.range n, (zf z j).natAbs
def En {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) : ℕ := τ.natAbs + Dn z

theorem hashModulus_eq {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    hashModulus (padZ z) τ = 2 ^ (Nat.log 2 (Nsum (padZ z) * (En z τ + 1) * 2) + 1) := by
  unfold hashModulus En Dn; rw [padZ_sum]; congr 3; ring

def bodyA1 : Stm := .seq P1S (.seq P2S (.seq P3S (.seq P4S (.seq P5S (.seq P6S (.seq P7S P8S))))))

def idxA1 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 39, 40, 60]

theorem Keep.trans {a b c : St} {fr1 fr2 idx1 idx2 : List ℕ} (h1 : Keep a b fr1 idx1)
    (h2 : Keep b c fr2 idx2) : Keep a c (fr1 ++ fr2) (idx1 ++ idx2) :=
  ⟨h2.1, h2.2.1, fun i hi => by
    rw [List.mem_append, not_or] at hi
    rw [h2.2.2.1 i hi.2, h1.2.2.1 i hi.1],
   fun t i ht1 ht2 ht3 => by
    rw [List.mem_append, not_or] at ht3
    rw [h2.2.2.2 t i ht1 ht2 ht3.2, h1.2.2.2 t i ht1 ht2 ht3.1]⟩

theorem keyOf_abs_le (f : ℕ → ℤ) (m c : ℕ) : |keyOf f m c| ≤ ∑ j ∈ Finset.range m, |f j| := by
  unfold keyOf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have := val_abs_le (dig 2 c j) (by have := dig_lt 2 c j (by norm_num); omega)
  calc |val (dig 2 c j)| * |f j| ≤ 1 * |f j| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    _ = |f j| := one_mul _

theorem sum_zf_le {n : ℕ} (z : Fin n → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, |zf z j| ≤ ((Dn z : ℕ) : ℤ) := by
  have e : ((Dn z : ℕ) : ℤ) = ∑ j ∈ Finset.range n, |zf z j| := by
    unfold Dn; push_cast; rfl
  rw [e]
  calc ∑ j ∈ Finset.range m, |zf z j| ≤ ∑ j ∈ Finset.range (max m n), |zf z j| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by intro j; simp only [Finset.mem_range]; omega) (fun _ _ _ => abs_nonneg _)
    _ = ∑ j ∈ Finset.range n, |zf z j| := by
        symm; apply Finset.sum_subset (by intro j; simp only [Finset.mem_range]; omega)
        intro j _ hj; simp only [Finset.mem_range] at hj; simp [zf, hj]

theorem zf_abs_le {n : ℕ} (z : Fin n → ℤ) (j : ℕ) : |zf z j| ≤ ((Dn z : ℕ) : ℤ) := by
  have := sum_zf_le z (j + 1)
  rw [Finset.sum_range_succ] at this
  have h0 : 0 ≤ ∑ i ∈ Finset.range j, |zf z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem Dn_cast {n : ℕ} (z : Fin n → ℤ) : ((Dn z : ℕ) : ℤ) = ∑ j ∈ Finset.range n, |zf z j| := by
  unfold Dn; push_cast; rfl

theorem Nsum_pos {n : ℕ} (z : Fin n → ℤ) : 1 ≤ Nsum (padZ z) := by
  rw [Nsum_codes]
  exact Finset.card_pos.mpr (Finset.image_nonempty.mpr ⟨0, by simp⟩)

theorem Nsum_le {n : ℕ} (z : Fin n → ℤ) : Nsum (padZ z) ≤ 2 ^ (padLen n / 3) := by
  rw [Nsum_codes]
  exact (Finset.card_image_le).trans (by simp)

theorem Nsum_zf {n : ℕ} (z : Fin n → ℤ) : Nsum (padZ z) =
    ((Finset.range (2 ^ (padLen n / 3))).image (keyOf (zf z) (padLen n / 3))).card := by
  rw [Nsum_codes]
  have : zf (padZ z) = zf z := funext (zf_padZ z)
  rw [this]

theorem padLen_ge {n : ℕ} : n ≤ padLen n := by unfold padLen; omega
theorem padLen_le {n : ℕ} : padLen n ≤ n + 5 := by unfold padLen; omega
theorem padLen_dvd {n : ℕ} : 6 ∣ padLen n := ⟨_, rfl⟩

def costA1 (K Wb n : ℕ) : ℝ :=
  (((2 ^ (padLen n / 3) + 1) * (18 * padLen n + 40) + 40 * (padLen n + 1) + 8 * Wb + 200 : ℕ) : ℝ) *
    U K Wb

section STA1
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
theorem Sem_A1 {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β V : ℕ) (σ : St)
    (hn : 0 < n) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hKr : Kregs (n + 5) σ) (h2 : ∀ i, σ 2 i = initMem (attWords z τ w α β) i)
    (h20 : σ 1 20 = n) (h0 : ∀ t i, t ≠ 1 → t ≠ 2 → σ t i = if t = 5 ∧ i = 0 then 1 else 0)
    (hw : w ≤ n) (hα : α ≤ V) (hβ : β ≤ V)
    (hV : 2 ^ padLen n * 64 * (padLen n + 1) * (En z τ + 1) ≤ V) :
    Sem K Wb low bodyA1 σ (fun y => RegK y ∧ y 1 99 = 19 ∧
      y 19 0 = (hashModulus (padZ z) τ : ℤ) ∧ y 19 1 = (hashWindow (padZ z) τ : ℤ) ∧
      y 19 2 = ((hashModulus (padZ z) τ / hashWindow (padZ z) τ : ℕ) : ℤ) ∧
      y 19 3 = ((hashModulus (padZ z) τ / hashWindow (padZ z) τ : ℕ) : ℤ) * 2 - 1 ∧
      y 19 4 = 1 - 1 / ((hashModulus (padZ z) τ / hashWindow (padZ z) τ : ℕ) : ℤ) ∧
      y 19 5 = (padLen n : ℤ) ∧ y 19 6 = n ∧ y 19 7 = w ∧ y 19 8 = α ∧ y 19 9 = β ∧
      y 19 10 = τ ∧ y 19 11 = (Nsum (padZ z) : ℤ) ∧ y 19 13 = (Dn z : ℤ) ∧
      y 19 14 = (En z τ : ℤ) ∧ y 19 18 = (padLen n / 3 : ℕ) ∧
      y 19 19 = ((2 ^ (padLen n / 3) : ℕ) : ℤ) ∧ y 19 39 = (padLen n / 6 : ℕ) ∧
      y 19 40 = ((n + 1 : ℕ) : ℤ) ∧ y 19 60 = ((2 ^ Nat.log 2 (Nsum (padZ z)) : ℕ) : ℤ) ∧
      (∀ i, i ∉ idxA1 → y 19 i = 0) ∧ (∀ j, y 3 j = zf z j) ∧
      (∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 3 → t ≠ 4 → t ≠ 6 → y t i = σ t i) ∧
      (∀ i, |y 19 i| ≤ V))
      (costA1 K Wb n) := by
  have hU := U_nonneg (K := K) Wb
  have hn1 := padLen_ge (n := n)
  have hn2 := padLen_le (n := n)
  have hNS1 := Nsum_pos z
  have hNS2 := Nsum_le z
  have hm3 : padLen n / 3 ≤ padLen n := Nat.div_le_self _ _
  have h2m : 2 ^ (padLen n / 3) ≤ 2 ^ padLen n := Nat.pow_le_pow_right (by norm_num) hm3
  have h2n : padLen n + 1 ≤ 2 ^ padLen n := Nat.lt_two_pow_self
  have hEn0 : Dn z ≤ En z τ := by unfold En; omega
  have hτE : τ.natAbs ≤ En z τ := by unfold En; omega
  generalize hP2 : 2 ^ padLen n = T at hV h2m h2n
  have hT1 : 1 ≤ T := by omega
  have hm : ∀ a b : ℕ, 1 ≤ b → a ≤ a * b := fun a b hb => Nat.le_mul_of_pos_right a hb
  have hA : T * 64 * (padLen n + 1) = T * (64 * (padLen n + 1)) := by ring
  have hTE : T * (En z τ + 1) ≤ V := le_trans (Nat.mul_le_mul_right _ (by
    rw [hA]; exact hm _ _ (by omega))) hV
  have hTE64 : 64 * (T * (En z τ + 1)) ≤ V := le_trans (by
    have : T * 64 * (padLen n + 1) * (En z τ + 1) = 64 * (T * (En z τ + 1)) * (padLen n + 1) := by ring
    rw [this]; exact hm _ _ (by omega)) hV
  have hnV : 64 * (padLen n + 1) ≤ V := le_trans (by
    have : T * 64 * (padLen n + 1) * (En z τ + 1) = 64 * (padLen n + 1) * (T * (En z τ + 1)) := by ring
    rw [this]; exact hm _ _ (Nat.one_le_iff_ne_zero.mpr (by positivity))) hV
  have hEV : En z τ + 1 ≤ V := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hTE
  have hT64 : 64 * T ≤ V := le_trans (Nat.mul_le_mul_left _ (hm _ _ (by omega))) hTE64
  have hn6 : 6 ≤ padLen n := by unfold padLen; omega
  have hE1 : En z τ + 1 ≤ T * (En z τ + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hT1' : T ≤ T * (En z τ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hT64' : 64 ≤ T := by
    rw [← hP2]; exact (Nat.pow_le_pow_right (by norm_num) hn6).trans_eq' (by norm_num)
  have hzV : ∀ i, |z i| ≤ V := fun i => by
    have := zf_abs_le z i.val
    simp only [zf, i.isLt, dif_pos] at this
    have h2 : (Dn z : ℤ) ≤ V := by exact_mod_cast (hEn0.trans (by omega))
    linarith
  have hτV : |τ| ≤ V := by
    have : (τ.natAbs : ℤ) ≤ V := by exact_mod_cast (hτE.trans (by omega))
    rwa [Int.natCast_natAbs] at this
  have hPF0 : ∀ i, σ 19 i = 0 := fun i => by rw [h0 19 i (by omega) (by omega)]; simp
  have hinp : ∀ i < n, σ 2 (3 + i) = zf z i := fun i hi => by
    rw [h2, inpz z τ w α β i hi]; simp [zf, hi]
  have hsumD : ∑ i ∈ Finset.range n, |σ 2 (3 + i)| = ((Dn z : ℕ) : ℤ) := by
    rw [Dn_cast]; exact Finset.sum_congr rfl fun i hi => by
      rw [hinp i (Finset.mem_range.mp hi)]
  have hsumE : ∑ i ∈ Finset.range (n + 1), |σ 2 (2 + i)| = ((En z τ : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ', show 2 + 0 = 2 by rfl, h2, inp2]
    have : ∑ i ∈ Finset.range n, |σ 2 (2 + (i + 1))| = ∑ i ∈ Finset.range n, |σ 2 (3 + i)| :=
      Finset.sum_congr rfl fun i _ => by rw [show 2 + (i + 1) = 3 + i by ring]
    rw [this, hsumD]; unfold En; push_cast; (try rw [Int.natCast_natAbs]); ring

  refine Sem.bud (Sem_P1 (K := K) (Wb := Wb) (low := low) z τ w α β V σ hKr h2 h20 hVW (by omega) hzV hτV
    (by omega) hα hβ (by omega)) ?_
  intro x1 hx1
  obtain ⟨hR1, h991, -, a6, a5, a10, a7, a8, a9, a18, a39, a40, aPF, aFr⟩ := hx1
  have hPFV1 : ∀ i, |x1 19 i| ≤ V := fun i => by
    by_cases hi : i ∈ [6, 5, 10, 7, 8, 9, 18, 39, 40]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a6]; simp; omega
      · rw [a5]; simp; omega
      · rw [a10]; exact hτV
      · rw [a7]; simp; omega
      · rw [a8]; simpa using hα
      · rw [a9]; simpa using hβ
      · rw [a18, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (show _ ≤ V by omega)
      · rw [a39, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (show _ ≤ V by omega)
      · rw [a40, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [aPF i hi, hPF0]; simp
  have f12 : ∀ i, x1 2 i = σ 2 i := fun i => aFr 2 i (by omega) (by omega)

  refine Sem.bud (Sem_P2 (K := K) (Wb := Wb) (low := low) n V x1 hR1 h991 a6 (by omega) hVW (by omega) hPFV1 (fun i hi => by
    rw [f12, hinp i hi]; exact (zf_abs_le z i).trans (by exact_mod_cast hEn0.trans (by omega))))
    ?_
  intro x2 hx2
  obtain ⟨k2, b3⟩ := hx2
  have hz3 : ∀ j, x2 3 j = zf z j := fun j => by
    rw [b3 j]; split_ifs with hj
    · rw [f12, hinp j hj]
    · rw [aFr 3 j (by omega) (by omega), h0 3 j (by omega) (by omega)]; simp [zf, hj]
  have f22 : ∀ i, x2 2 i = σ 2 i := fun i => by rw [k2.2.2.2 2 i (by omega) (by omega) (by simp), f12]
  have hPFV2 := keep_PFV k2 hPFV1 (by simp)

  refine Sem.bud (Sem_abs_phase (K := K) (Wb := Wb) (low := low) 3 n V 6 13 x2 k2.1 k2.2.1 (by rw [k2.2.2.1 6 (by simp), a6])
    (by omega) (by omega) (by omega) (by omega) hVW (by omega) hPFV2
    (fun i hi => by rw [f22, hinp i hi]; exact (zf_abs_le z i).trans (by exact_mod_cast hEn0.trans (by omega)))
    (by simp only [f22]; rw [hsumD]; exact_mod_cast hEn0.trans (by omega))) ?_
  intro x3 hx3
  obtain ⟨k3, b13⟩ := hx3
  simp only [f22] at b13; rw [hsumD] at b13
  have f32 : ∀ i, x3 2 i = σ 2 i := fun i => by rw [k3.2.2.2 2 i (by omega) (by omega) (by simp), f22]
  have hPFV3 := keep_PFV k3 hPFV2 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; rw [b13]; simp; omega)

  refine Sem.bud (Sem_abs_phase (K := K) (Wb := Wb) (low := low) 2 (n + 1) V 40 14 x3 k3.1 k3.2.1
    (by rw [k3.2.2.1 40 (by simp), k2.2.2.1 40 (by simp), a40])
    (by omega) (by omega) (by omega) (by omega) hVW (by omega) hPFV3
    (fun i hi => by
      rw [f32]
      rcases i with _ | i
      · rw [h2, inp2]; exact hτV
      · rw [show 2 + (i + 1) = 3 + i by ring, hinp i (by omega)]
        exact (zf_abs_le z i).trans (by exact_mod_cast hEn0.trans (by omega)))
    (by simp only [f32]; rw [hsumE]; exact_mod_cast (by omega : En z τ ≤ V))) ?_
  intro x4 hx4
  obtain ⟨k4, b14⟩ := hx4
  simp only [f32] at b14; rw [hsumE] at b14
  have hPFV4 := keep_PFV k4 hPFV3 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; rw [b14]; simp; omega)
  have k14 := k2.trans (k3.trans k4)

  refine Sem.bud (Sem_P5 (K := K) (Wb := Wb) (low := low) (padLen n / 3) V x4 k4.1 k4.2.1
    (by rw [k14.2.2.1 18 (by simp), a18]) (by omega) hVW (by
      have : 2 ^ (padLen n / 3 + 1) ≤ 2 * T := by rw [pow_succ]; omega
      omega) hPFV4) ?_
  intro x5 hx5
  obtain ⟨k5, b19⟩ := hx5
  have hPFV5 := keep_PFV k5 hPFV4 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b19, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast h2m.trans (by omega))
  have hz5 : ∀ j, x5 3 j = zf z j := fun j => by
    rw [k5.2.2.2 3 j (by omega) (by omega) (by simp), k4.2.2.2 3 j (by omega) (by omega) (by simp),
      k3.2.2.2 3 j (by omega) (by omega) (by simp), hz3]
  have hx5_3 : x5 3 = zf z := funext hz5

  have hDE : Dn z ≤ En z τ := hEn0
  refine Sem.bud (Sem_P6 (K := K) (Wb := Wb) (low := low) (padLen n / 3) (Dn z) V (En z τ) x5 k5.1 k5.2.1
    (by rw [k5.2.2.1 13 (by simp), k4.2.2.1 13 (by simp), b13])
    (by rw [k5.2.2.1 18 (by simp), k14.2.2.1 18 (by simp), a18]) b19 (by omega) hVW
    (fun i => by rw [hz5]; exact (zf_abs_le z i).trans (by exact_mod_cast hDE))
    (fun c => by rw [hx5_3]; exact (keyOf_abs_le _ _ _).trans (sum_zf_le z _))
    (fun i => by
      rw [k5.2.2.2 4 i (by omega) (by omega) (by simp), k14.2.2.2 4 i (by omega) (by omega) (by simp),
        aFr 4 i (by omega) (by omega), h0 4 i (by omega) (by omega)]; simp)
    (by
      have a1 : (padLen n / 3) * En z τ ≤ T * (En z τ + 1) := Nat.mul_le_mul (by omega) (by omega)
      generalize 2 ^ (padLen n / 3) = M at h2m ⊢
      omega) hPFV5) ?_
  intro x6 hx6
  obtain ⟨k6, b11⟩ := hx6
  rw [hx5_3, ← Nsum_zf] at b11
  have hPFV6 := keep_PFV k6 hPFV5 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; rw [b11]; simp; omega)
  have k46 := k5.trans k6

  have hNE : Nsum (padZ z) * (En z τ + 1) ≤ T * (En z τ + 1) := Nat.mul_le_mul_right _ (by omega)
  refine Sem.bud (Sem_P7 (K := K) (Wb := Wb) (low := low) (Nsum (padZ z)) (En z τ) V x6 k6.1 k6.2.1 b11
    (by rw [k46.2.2.1 14 (by simp), b14]) hNS1 (by omega) hVW (by omega) hPFV6) ?_
  intro x7 hx7
  obtain ⟨k7, b0⟩ := hx7
  rw [← hashModulus_eq] at b0
  have hpV : hashModulus (padZ z) τ ≤ 4 * (T * (En z τ + 1)) := by
    rw [hashModulus_eq, pow_succ]
    have := Nat.pow_log_le_self 2 (show Nsum (padZ z) * (En z τ + 1) * 2 ≠ 0 by positivity)
    linarith only [this, hNE]
  have hPFV7 := keep_PFV k7 hPFV6 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; rw [b0]; simp
    omega)

  refine Sem.mono _ _ _ _ _ _ (Sem_P8 (K := K) (Wb := Wb) (low := low) (Nsum (padZ z)) (hashModulus (padZ z) τ) V x7 k7.1 k7.2.1
    (by rw [k7.2.2.1 11 (by simp), b11]) b0 hNS1 (by omega) hVW (by omega) hPFV7) ?_ ?_
  rintro x8 ⟨k8, b60, b1, b2, b3, b4⟩
  have K18 := k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k8)))))
  have K28 := k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k8))))
  have K38 := k4.trans (k5.trans (k6.trans (k7.trans k8)))
  have K48 := k5.trans (k6.trans (k7.trans k8))
  have K58 := k6.trans (k7.trans k8)
  have K68 := k7.trans k8
  have hq : hashWindow (padZ z) τ = hashModulus (padZ z) τ / 2 ^ Nat.log 2 (Nsum (padZ z)) := rfl
  simp only [List.nil_append, List.cons_append, List.append_nil] at K18 K28 K38 K48 K58 K68
  refine ⟨k8.1, k8.2.1, by rw [k8.2.2.1 0 (by simp), b0], by rw [b1, hq], by rw [b2, hq],
    by rw [b3, hq], by rw [b4, hq], by rw [K18.2.2.1 5 (by simp), a5],
    by rw [K18.2.2.1 6 (by simp), a6], by rw [K18.2.2.1 7 (by simp), a7],
    by rw [K18.2.2.1 8 (by simp), a8], by rw [K18.2.2.1 9 (by simp), a9],
    by rw [K18.2.2.1 10 (by simp), a10], by rw [K68.2.2.1 11 (by simp), b11],
    by rw [K38.2.2.1 13 (by simp), b13], by rw [K48.2.2.1 14 (by simp), b14],
    by rw [K18.2.2.1 18 (by simp), a18], by rw [K58.2.2.1 19 (by simp), b19],
    by rw [K18.2.2.1 39 (by simp), a39], by rw [K18.2.2.1 40 (by simp), a40], b60,
    fun i hi => ?_, fun j => ?_, fun t i h1 h2 h3 h4 h5 => ?_, ?_⟩
  · simp only [idxA1, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rw [K18.2.2.1 i (by simp; omega), aPF i (by simp; omega), hPF0]
  · rw [K28.2.2.2 3 j (by omega) (by omega) (by simp), hz3]
  · rw [K18.2.2.2 t i h1 h2 (by simp; omega), aFr t i h1 h2]
  · refine keep_PFV k8 hPFV7 (fun i hi => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hlg : 2 ^ Nat.log 2 (Nsum (padZ z)) ≤ Nsum (padZ z) := Nat.pow_log_le_self 2 (by omega)
    have hpd : hashModulus (padZ z) τ / 2 ^ Nat.log 2 (Nsum (padZ z)) ≤ hashModulus (padZ z) τ :=
      Nat.div_le_self _ _
    have hpd2 : hashModulus (padZ z) τ / (hashModulus (padZ z) τ / 2 ^ Nat.log 2 (Nsum (padZ z)))
        ≤ hashModulus (padZ z) τ := Nat.div_le_self _ _
    generalize hashModulus (padZ z) τ / (hashModulus (padZ z) τ / 2 ^ Nat.log 2 (Nsum (padZ z))) = P
      at hpd2 b2 b3 b4
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [b60, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (show _ ≤ V by
        generalize 2 ^ Nat.log 2 (Nsum (padZ z)) = M at hlg ⊢; omega)
    · rw [b1, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [b2, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [b3, abs_le]; constructor <;> push_cast <;> omega
    · rw [b4]
      rcases Nat.eq_zero_or_pos P with h | h
      · subst h; simp; omega
      · have : (1 : ℤ) / (P : ℤ) ≤ 1 := Int.ediv_le_self _ (by norm_num)
        have : (0 : ℤ) ≤ (1 : ℤ) / (P : ℤ) := Int.ediv_nonneg (by norm_num) (Int.natCast_nonneg _)
        rw [abs_le]; constructor <;> omega
  · have hl1 : Nat.log 2 (Nsum (padZ z) * (En z τ + 1) * 2) ≤ Wb := log_le_Wb (by omega) hVW
    have hl2 : Nat.log 2 (Nsum (padZ z)) ≤ Wb := log_le_Wb (by omega) hVW
    have hm3' : ((padLen n / 3 : ℕ) : ℝ) ≤ (padLen n : ℝ) := by exact_mod_cast hm3
    have hnn : (n : ℝ) ≤ (padLen n : ℝ) := by exact_mod_cast hn1
    have hl1' : ((Nat.log 2 (Nsum (padZ z) * (En z τ + 1) * 2) : ℕ) : ℝ) ≤ Wb := by exact_mod_cast hl1
    have hl2' : ((Nat.log 2 (Nsum (padZ z)) : ℕ) : ℝ) ≤ Wb := by exact_mod_cast hl2
    have e1 : ((2 : ℝ) ^ (padLen n / 3) + 1) * ((14 + 18 * (((padLen n / 3 : ℕ) : ℝ) + 1)) * U K Wb +
        3 * U K Wb) ≤ ((2 : ℝ) ^ (padLen n / 3) + 1) * ((18 * (padLen n : ℝ) + 40) * U K Wb) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hm3' hU, hU]) (by positivity)
    have e2 := mul_le_mul_of_nonneg_right hnn hU
    have e3 := mul_le_mul_of_nonneg_right hm3' hU
    have e4 := mul_le_mul_of_nonneg_right hl1' hU
    have e5 := mul_le_mul_of_nonneg_right hl2' hU
    unfold costA1; push_cast at e1 ⊢
    have f1 : (0 : ℝ) ≤ (2 : ℝ) ^ (padLen n / 3) * U K Wb := mul_nonneg (by positivity) hU
    have f2 : (0 : ℝ) ≤ (padLen n : ℝ) * U K Wb := mul_nonneg (Nat.cast_nonneg _) hU
    have f3 : (0 : ℝ) ≤ (Wb : ℝ) * U K Wb := mul_nonneg (Nat.cast_nonneg _) hU
    have f4 : (0 : ℝ) ≤ (n : ℝ) * U K Wb := mul_nonneg (Nat.cast_nonneg _) hU
    have f5 : (0 : ℝ) ≤ ((padLen n / 3 : ℕ) : ℝ) * U K Wb := mul_nonneg (Nat.cast_nonneg _) hU
    have f6 : (0 : ℝ) ≤ (2 : ℝ) ^ (padLen n / 3) * (padLen n : ℝ) * U K Wb :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hU
    linarith [e1, e2, e3, e4, e5, hU]

end STA1

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem pw2_hV (e src dst N V : ℕ) (he : e ≤ N) (hs : src ≤ 200) (hd : dst ≤ 200)
    (hV : 4 ^ N * 1024 * (N + 1) ≤ V) : 2 ^ (e + 1) + e + src + dst + 40 ≤ V := by
  have h1 : 2 ^ (e + 1) ≤ 2 * 4 ^ N := by
    rw [pow_succ]
    have : 2 ^ e ≤ 4 ^ N := (Nat.pow_le_pow_right (by norm_num) he).trans
      (Nat.pow_le_pow_left (by norm_num) N)
    omega
  have h2 : 4 ^ N * 1024 * (N + 1) = 4 ^ N * 1024 * N + 4 ^ N * 1024 := by ring
  have h3 : N ≤ 4 ^ N * 1024 * N := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
  generalize 2 ^ (e + 1) = A at h1 ⊢
  generalize 4 ^ N = F at h1 h2 h3 h4 hV
  generalize F * 1024 * N = G at h2 h3
  omega

theorem pw3_hV (N V : ℕ) (hV : 4 ^ N * 1024 * (N + 1) ≤ V) :
    3 ^ (N / 6 + 1) + N / 6 + 39 + 73 + 40 ≤ V := by
  have h1 : 3 ^ (N / 6 + 1) ≤ 3 * 4 ^ N := by
    rw [pow_succ]
    have : 3 ^ (N / 6) ≤ 4 ^ N := (Nat.pow_le_pow_left (by norm_num) _).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _))
    omega
  have h2 : 4 ^ N * 1024 * (N + 1) = 4 ^ N * 1024 * N + 4 ^ N * 1024 := by ring
  have h3 : N ≤ 4 ^ N * 1024 * N := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ (N / 6 + 1) = A at h1 ⊢
  generalize 4 ^ N = F at h1 h2 h3 h4 hV
  generalize F * 1024 * N = G at h2 h3
  omega

theorem bin_hV (N w V : ℕ) (hw : w ≤ N) (hV : 4 ^ N * 1024 * (N + 1) ≤ V) :
    2 ^ (N / 3) * (N / 3 + 1) + N / 3 + w + 18 + 7 + 74 + 40 ≤ V := by
  have h1 : 2 ^ (N / 3) * (N / 3 + 1) ≤ 4 ^ N * (N + 1) :=
    Nat.mul_le_mul ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans
      (Nat.pow_le_pow_left (by norm_num) N)) (by omega)
  have h2 : 4 ^ N * 1024 * (N + 1) = 1024 * (4 ^ N * (N + 1)) := by ring
  have h3 : N + 1 ≤ 4 ^ N * (N + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  generalize 2 ^ (N / 3) * (N / 3 + 1) = A at h1 ⊢
  generalize 4 ^ N * (N + 1) = F at h1 h2 h3
  omega

def bodyA2 (Q : Program) : Stm := .seq (P9S Q) (.seq P10S (.seq (pw2Ph 62 67) (.seq (pw2Ph 63 68)
  (.seq (pw2Ph 65 69) (.seq (pw2Ph 66 71) (.seq (pw2Ph 7 72) (.seq (pw3Ph 39 73) (binPh 18 7 74))))))))

def idxA2 : List ℕ := [12, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74]

def costA2 (K Wb N : ℕ) (T : ℝ) : ℝ :=
  200 * (2 * wordLen (K : ℤ) + 20) * T + ((40 * N + 200 : ℕ) : ℝ) * U K Wb

section STA2
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
theorem Sem_A2 (Q : Program) (N w ℓ V : ℕ) (T : ℝ) (σ : St) (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = N) (h7 : σ 19 7 = w) (h18 : σ 19 18 = (N / 3 : ℕ)) (h39 : σ 19 39 = (N / 6 : ℕ))
    (hF18 : ∀ i, σ 18 i = 0) (hQ : Deterministic Q)
    (hOut : Outputs Q blankTape [(N : ℤ), (w : ℤ)] [(ℓ : ℤ)])
    (hCost : CostWithin Q blankTape [(N : ℤ), (w : ℤ)] T)
    (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 4 ^ N * 1024 * (N + 1) ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (bodyA2 Q) σ (fun y => Keep σ y [18] idxA2 ∧ y 19 12 = ℓ ∧
      y 19 61 = (crR N ℓ : ℤ) ∧ y 19 62 = (lmL N ℓ : ℤ) ∧ y 19 63 = (e2L N ℓ : ℤ) ∧
      y 19 64 = (rmR N ℓ : ℤ) ∧ y 19 65 = (e3R N ℓ : ℤ) ∧ y 19 66 = (e4R N ℓ : ℤ) ∧
      y 19 67 = ((2 ^ lmL N ℓ : ℕ) : ℤ) ∧ y 19 68 = ((2 ^ e2L N ℓ : ℕ) : ℤ) ∧
      y 19 69 = ((2 ^ e3R N ℓ : ℕ) : ℤ) ∧ y 19 71 = ((2 ^ e4R N ℓ : ℕ) : ℤ) ∧
      y 19 72 = ((2 ^ w : ℕ) : ℤ) ∧ y 19 73 = ((3 ^ (N / 6) : ℕ) : ℤ) ∧
      y 19 74 = (((N / 3).choose w : ℕ) : ℤ) ∧ (∀ i, |y 19 i| ≤ V))
      (costA2 K Wb N T) := by
  have hU := U_nonneg (K := K) Wb
  have h4 : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have hNV : 4 * N + 100 ≤ V := by
    have h3 : 1024 * (N + 1) ≤ 4 ^ N * 1024 * (N + 1) := by
      rw [show 4 ^ N * 1024 * (N + 1) = 4 ^ N * (1024 * (N + 1)) by ring]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have h3' : 1024 ≤ 4 ^ N * 1024 * (N + 1) := by
      have : 1024 * 1 ≤ 4 ^ N * 1024 * (N + 1) := by
        rw [show 4 ^ N * 1024 * (N + 1) = 1024 * (4 ^ N * (N + 1)) by ring]
        exact Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      omega
    generalize 4 ^ N * 1024 * (N + 1) = G at h3 h3' hV
    omega
  have h2V : ∀ e, e ≤ N → 2 ^ e ≤ V := fun e he => by
    have h1 := pw2_hV e 0 0 N V he (by norm_num) (by norm_num) hV
    have h2 : 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ (e + 1) = A at h1 h2
    generalize 2 ^ e = A' at h2 ⊢
    omega
  have hle1 : lmL N ℓ ≤ N := by unfold lmL; omega
  have hle2 : e2L N ℓ ≤ N := by unfold e2L; omega
  have hle3 : e3R N ℓ ≤ N := by unfold e3R; omega
  have hle4 : e4R N ℓ ≤ N := by unfold e4R; omega

  refine Sem.bud (Sem_P9 (K := K) (Wb := Wb) (low := low) Q N w ℓ V T σ hR h99 h5 h7 hF18 hQ hOut
    hCost (by omega) hVW (by omega) hPFV) ?_
  intro x1 hx1
  obtain ⟨k1, b12⟩ := hx1
  have p1 := keep_PFV k1 hPFV (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; rw [b12]; simp; omega)

  refine Sem.bud (Sem_P10 (K := K) (Wb := Wb) (low := low) (N / 3) ℓ N V x1 k1.1 k1.2.1
    (by rw [k1.2.2.1 18 (by simp), h18]) b12 (by rw [k1.2.2.1 5 (by simp), h5]) hℓ (by omega) hVW
    (by omega) p1) ?_
  intro x2 hx2
  obtain ⟨k2, b61, b62, b63, b64, b65, b66⟩ := hx2
  replace b61 : x2 19 61 = (crR N ℓ : ℤ) := b61
  replace b62 : x2 19 62 = (lmL N ℓ : ℤ) := b62
  replace b63 : x2 19 63 = (e2L N ℓ : ℤ) := b63
  replace b64 : x2 19 64 = (rmR N ℓ : ℤ) := b64
  replace b65 : x2 19 65 = (e3R N ℓ : ℤ) := b65
  replace b66 : x2 19 66 = (e4R N ℓ : ℤ) := b66
  have hcr : crR N ℓ ≤ N := by unfold crR; omega
  have hrm : rmR N ℓ ≤ N := by unfold rmR; omega
  have p2 := keep_PFV k2 p1 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [b61, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [b62, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [b63, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [b64, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [b65, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [b66, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega))
  have k12 := k1.trans k2

  refine Sem.bud (Sem_pw2Ph (K := K) (Wb := Wb) (low := low) 62 67 (lmL N ℓ) V x2 k2.1 k2.2.1 b62
    (by omega) hVW (pw2_hV _ 62 67 N V hle1 (by norm_num) (by norm_num) hV) p2) ?_
  intro x3 hx3
  obtain ⟨k3, b67⟩ := hx3
  have p3 := keep_PFV k3 p2 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b67, abs_of_nonneg (by positivity)]; exact_mod_cast h2V _ hle1)
  refine Sem.bud (Sem_pw2Ph (K := K) (Wb := Wb) (low := low) 63 68 (e2L N ℓ) V x3 k3.1 k3.2.1
    (by rw [k3.2.2.1 63 (by simp), b63]) (by omega) hVW
    (pw2_hV _ 63 68 N V hle2 (by norm_num) (by norm_num) hV) p3) ?_
  intro x4 hx4
  obtain ⟨k4, b68⟩ := hx4
  have p4 := keep_PFV k4 p3 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b68, abs_of_nonneg (by positivity)]; exact_mod_cast h2V _ hle2)
  have k24 := k3.trans k4
  refine Sem.bud (Sem_pw2Ph (K := K) (Wb := Wb) (low := low) 65 69 (e3R N ℓ) V x4 k4.1 k4.2.1
    (by rw [k24.2.2.1 65 (by simp), b65]) (by omega) hVW
    (pw2_hV _ 65 69 N V hle3 (by norm_num) (by norm_num) hV) p4) ?_
  intro x5 hx5
  obtain ⟨k5, b69⟩ := hx5
  have p5 := keep_PFV k5 p4 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b69, abs_of_nonneg (by positivity)]; exact_mod_cast h2V _ hle3)
  have k25 := k24.trans k5
  refine Sem.bud (Sem_pw2Ph (K := K) (Wb := Wb) (low := low) 66 71 (e4R N ℓ) V x5 k5.1 k5.2.1
    (by rw [k25.2.2.1 66 (by simp), b66]) (by omega) hVW
    (pw2_hV _ 66 71 N V hle4 (by norm_num) (by norm_num) hV) p5) ?_
  intro x6 hx6
  obtain ⟨k6, b71⟩ := hx6
  have p6 := keep_PFV k6 p5 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b71, abs_of_nonneg (by positivity)]; exact_mod_cast h2V _ hle4)
  have k16 := k12.trans (k24.trans (k5.trans k6))
  simp only [List.nil_append, List.cons_append, List.append_nil] at k16
  refine Sem.bud (Sem_pw2Ph (K := K) (Wb := Wb) (low := low) 7 72 w V x6 k6.1 k6.2.1
    (by rw [k16.2.2.1 7 (by simp), h7]) (by omega) hVW
    (pw2_hV _ 7 72 N V hw (by norm_num) (by norm_num) hV) p6) ?_
  intro x7 hx7
  obtain ⟨k7, b72⟩ := hx7
  have p7 := keep_PFV k7 p6 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b72, abs_of_nonneg (by positivity)]; exact_mod_cast h2V _ hw)
  have k17 := k16.trans k7
  simp only [List.nil_append, List.cons_append, List.append_nil] at k17
  refine Sem.bud (Sem_pw3Ph (K := K) (Wb := Wb) (low := low) 39 73 (N / 6) V x7 k7.1 k7.2.1
    (by rw [k17.2.2.1 39 (by simp), h39]) (by omega) hVW (pw3_hV N V hV) p7) ?_
  intro x8 hx8
  obtain ⟨k8, b73⟩ := hx8
  have p8 := keep_PFV k8 p7 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b73, abs_of_nonneg (by positivity)]
    have := pw3_hV N V hV
    have : 3 ^ (N / 6) ≤ 3 ^ (N / 6 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show 3 ^ (N / 6) ≤ V by omega))
  have k18 := k17.trans k8
  simp only [List.nil_append, List.cons_append, List.append_nil] at k18
  refine Sem.mono _ _ _ _ _ _ (Sem_binPh (K := K) (Wb := Wb) (low := low) 18 7 74 (N / 3) w V x8
    k8.1 k8.2.1 (by rw [k18.2.2.1 18 (by simp), h18]) (by rw [k18.2.2.1 7 (by simp), h7])
    (by omega) hVW (bin_hV N w V hw hV) p8) ?_ ?_
  · rintro y ⟨k9, b74⟩
    have K := k18.trans k9
    simp only [List.nil_append, List.cons_append, List.append_nil] at K
    have K39 := k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k9)))))
    simp only [List.nil_append, List.cons_append, List.append_nil] at K39
    refine ⟨?_, by rw [K39.2.2.1 12 (by simp), k2.2.2.1 12 (by simp), b12],
      by rw [K39.2.2.1 61 (by simp), b61], by rw [K39.2.2.1 62 (by simp), b62],
      by rw [K39.2.2.1 63 (by simp), b63], by rw [K39.2.2.1 64 (by simp), b64],
      by rw [K39.2.2.1 65 (by simp), b65], by rw [K39.2.2.1 66 (by simp), b66],
      by rw [(k4.trans (k5.trans (k6.trans (k7.trans (k8.trans k9))))).2.2.1 67 (by simp), b67],
      by rw [(k5.trans (k6.trans (k7.trans (k8.trans k9)))).2.2.1 68 (by simp), b68],
      by rw [(k6.trans (k7.trans (k8.trans k9))).2.2.1 69 (by simp), b69],
      by rw [(k7.trans (k8.trans k9)).2.2.1 71 (by simp), b71],
      by rw [(k8.trans k9).2.2.1 72 (by simp), b72], by rw [k9.2.2.1 73 (by simp), b73], b74, ?_⟩
    · refine ⟨K.1, K.2.1, fun i hi => K.2.2.1 i (by simp [idxA2] at hi ⊢; omega),
        fun t i h1 h2 h3 => K.2.2.2 t i h1 h2 (by simp at h3 ⊢; omega)⟩
    · refine keep_PFV k9 p8 (fun i hi => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      rw [b74, abs_of_nonneg (by positivity)]
      have h1 : (N / 3).choose w ≤ 2 ^ (N / 3) := Nat.choose_le_two_pow _ _
      exact_mod_cast h1.trans (h2V _ (Nat.div_le_self _ _))
  · have e1 : (lmL N ℓ : ℝ) ≤ N := by exact_mod_cast hle1
    have e2 : (e2L N ℓ : ℝ) ≤ N := by exact_mod_cast hle2
    have e3 : (e3R N ℓ : ℝ) ≤ N := by exact_mod_cast hle3
    have e4 : (e4R N ℓ : ℝ) ≤ N := by exact_mod_cast hle4
    have e5 : (w : ℝ) ≤ N := by exact_mod_cast hw
    have e6 : ((N / 6 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self _ _
    unfold costA2; push_cast
    nlinarith

end STA2

def bodyA3 : Stm := .seq P12S (.seq P13S (.seq P14LS P14RS))

def idxA3 : List ℕ := [17, 15, 16, 75, 76, 77, 78, 79, 80, 100, 101, 102, 103, 104, 105, 106, 107,
  108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 124, 125, 126, 127, 128,
  129, 130, 131, 132, 133, 134, 135, 136, 137]

def costA3 (K Wb tl : ℕ) : ℝ := (((3 ^ tl + 1) * (18 * tl + 40) + 300 : ℕ) : ℝ) * U K Wb

section STA3
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
theorem Sem_A3 (N w tl t a1 a2 b1 b2 pw bn α β lm e2 cr e3 rm e4 Zmax V : ℕ) (τ : ℤ) (σ : St)
    (hR : RegK σ) (h99 : σ 1 99 = 19)
    (h5 : σ 19 5 = N) (h7 : σ 19 7 = w) (h39 : σ 19 39 = tl) (h73 : σ 19 73 = ((3 ^ tl : ℕ) : ℤ))
    (h60 : σ 19 60 = t) (h67 : σ 19 67 = a1) (h68 : σ 19 68 = a2) (h69 : σ 19 69 = b1)
    (h71 : σ 19 71 = b2) (h72 : σ 19 72 = pw) (h74 : σ 19 74 = bn) (h8 : σ 19 8 = α)
    (h9 : σ 19 9 = β) (h10 : σ 19 10 = τ) (h61 : σ 19 61 = cr) (h62 : σ 19 62 = lm)
    (h63 : σ 19 63 = e2) (h64 : σ 19 64 = rm) (h65 : σ 19 65 = e3) (h66 : σ 19 66 = e4)
    (hZ : ∀ i, |σ 3 i| ≤ Zmax) (hT0 : ∀ i, σ 8 i = 0)
    (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV12 : 3 ^ tl + tl + Zmax + tl * Zmax + tl + w + 120 ≤ V)
    (hV13 : N * N * 16 + a1 * a2 + N * N * 16 * (a1 * a2) + b1 * b2 + b1 * b2 * pw +
      b1 * b2 * pw * bn + N * N * 16 * (b1 * b2 * pw * bn) + (tcodes tl w).length * b1 +
      (tcodes tl w).length * b2 * 2 + a2 * 2 + α + β + N + t + a1 + a2 + b1 + b2 + pw + bn +
      (tcodes tl w).length + 100 ≤ V)
    (hτ0 : |τ| ≤ V) (hτ1 : |(α : ℤ) * τ| + β ≤ V) (h200 : 200 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low bodyA3 σ (fun y => Keep σ y [8, 6] idxA3 ∧
      y 19 17 = (tcodes tl w).length ∧ (∀ i, y 8 i = (tcodes tl w).getD i 0) ∧
      (∀ k < 18, y 19 (100 + k) = ([(a1 : ℤ), 0, 0, 0, (lm : ℤ), α, 0, (a1 : ℤ), (a2 : ℤ), 0, 0,
        (lm : ℤ), (e2 : ℤ), β, (a2 : ℤ), ((a2 * 2 : ℕ) : ℤ), 0,
        ((N * N * 16 * (a1 * a2) / t : ℕ) : ℤ)] : List ℤ).getD k 0) ∧
      (∀ k < 18, y 19 (120 + k) = ([(b1 : ℤ), 0, (tl : ℤ), (cr : ℤ), (e3 : ℤ), -(α : ℤ), 0,
        (((tcodes tl w).length * b1 : ℕ) : ℤ), (b2 : ℤ), (tl : ℤ), (tl : ℤ), (rm : ℤ), (e4 : ℤ),
        (α : ℤ) * τ + β, (((tcodes tl w).length * b2 : ℕ) : ℤ),
        (((tcodes tl w).length * b2 * 2 : ℕ) : ℤ), (w : ℤ),
        ((N * N * 16 * (b1 * b2 * pw * bn) / t : ℕ) : ℤ)] : List ℤ).getD k 0) ∧
      (∀ i, |y 19 i| ≤ V))
      (costA3 K Wb tl) := by
  have hU := U_nonneg (K := K) Wb
  have hlen : (tcodes tl w).length ≤ 3 ^ tl := by
    unfold tcodes; exact (List.length_filter_le _ _).trans (by simp)

  refine Sem.bud (Sem_P12 (K := K) (Wb := Wb) (low := low) tl w V Zmax σ hR h99 h7 h39 h73 hZ hT0
    (by omega) hVW hV12 hPFV) ?_
  intro x1 hx1
  obtain ⟨k1, b17, f8⟩ := hx1
  have p1 := keep_PFV k1 hPFV (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    rw [b17, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by
      generalize 3 ^ tl = A at hlen hV12; omega))
  have g : ∀ i, i ≠ 17 → x1 19 i = σ 19 i := fun i hi => k1.2.2.1 i (by simp; omega)

  refine Sem.bud (Sem_P13 (K := K) (Wb := Wb) (low := low) N t a1 a2 b1 b2 pw bn
    (tcodes tl w).length α β V τ x1 k1.1 k1.2.1 (by rw [g 5 (by omega), h5])
    (by rw [g 60 (by omega), h60]) (by rw [g 67 (by omega), h67]) (by rw [g 68 (by omega), h68])
    (by rw [g 69 (by omega), h69]) (by rw [g 71 (by omega), h71]) (by rw [g 72 (by omega), h72])
    (by rw [g 74 (by omega), h74]) b17 (by rw [g 8 (by omega), h8]) (by rw [g 9 (by omega), h9])
    (by rw [g 10 (by omega), h10]) (by omega) hVW hV13 hτ0 hτ1 p1) ?_
  intro x2 hx2
  obtain ⟨k2, c15, c16, c75, c76, c77, c78, c79, c80⟩ := hx2
  have hd1 : N * N * 16 * (a1 * a2) / t ≤ N * N * 16 * (a1 * a2) := Nat.div_le_self _ _
  have hd2 : N * N * 16 * (b1 * b2 * pw * bn) / t ≤ N * N * 16 * (b1 * b2 * pw * bn) :=
    Nat.div_le_self _ _
  have p2 := keep_PFV k2 p1 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c15, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [c16, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [c75, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [c76, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by
        have : (tcodes tl w).length * b2 ≤ (tcodes tl w).length * b2 * 2 := by omega
        omega)
    · rw [c77, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [c78, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [c79, abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast (show _ ≤ V by omega)
    · rw [c80]
      have := abs_add_le ((α : ℤ) * τ) β
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ β)] at this; linarith)
  have k12 := k1.trans k2
  simp only [List.nil_append, List.cons_append, List.append_nil] at k12
  have g2 : ∀ i, i ∉ [17, 15, 16, 75, 76, 77, 78, 79, 80] → x2 19 i = σ 19 i := fun i hi =>
    k12.2.2.1 i hi

  refine Sem.bud (Sem_P14L (K := K) (Wb := Wb) (low := low) V x2 k2.1 k2.2.1 (by omega) hVW
    (by omega) p2) ?_
  intro x3 hx3
  obtain ⟨k3, d1⟩ := hx3
  have p3 := keep_PFV k3 p2 (fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨k, hk, rfl⟩ : ∃ k < 18, i = 100 + k := ⟨i - 100, by omega, by omega⟩
    rw [d1 k hk]
    interval_cases k <;> simp <;> first | exact p2 _ | simp)

  refine Sem.mono _ _ _ _ _ _ (Sem_P14R (K := K) (Wb := Wb) (low := low) V x3 k3.1 k3.2.1 (by omega)
    hVW (by omega) p3) ?_ ?_
  · rintro y ⟨k4, d2⟩
    have K14 := k12.trans (k3.trans k4)
    have K34 := k3.trans k4
    have g3 : ∀ i, i < 100 ∨ 117 < i → x3 19 i = x2 19 i := fun i hi => k3.2.2.1 i (by simp; omega)
    refine ⟨?_, by rw [K34.2.2.1 17 (by simp), k2.2.2.1 17 (by simp), b17], fun i => ?_,
      fun k hk => ?_, fun k hk => ?_, ?_⟩
    · refine ⟨K14.1, K14.2.1, fun i hi => K14.2.2.1 i (by simp [idxA3] at hi ⊢; omega),
        fun t i h1 h2 h3 => K14.2.2.2 t i h1 h2 (by simp at h3 ⊢; omega)⟩
    · rw [K34.2.2.2 8 i (by omega) (by omega) (by simp), k2.2.2.2 8 i (by omega) (by omega) (by simp), f8]
    · rw [k4.2.2.1 (100 + k) (by simp; omega), d1 k hk]
      rw [g2 67 (by simp), g2 62 (by simp), g2 8 (by simp), g2 68 (by simp), g2 63 (by simp),
        g2 9 (by simp), c77, c15, h67, h62, h8, h68, h63, h9]
    · rw [d2 k hk]
      rw [g3 69 (by omega), g3 39 (by omega), g3 61 (by omega), g3 65 (by omega), g3 79 (by omega),
        g3 75 (by omega), g3 71 (by omega), g3 64 (by omega), g3 66 (by omega), g3 80 (by omega),
        g3 76 (by omega), g3 78 (by omega), g3 7 (by omega), g3 16 (by omega)]
      rw [g2 69 (by simp), g2 39 (by simp), g2 61 (by simp), g2 65 (by simp), c79, c75,
        g2 71 (by simp), g2 64 (by simp), g2 66 (by simp), c80, c76, c78, g2 7 (by simp), c16,
        h69, h39, h61, h65, h71, h64, h66, h7]
    · refine keep_PFV k4 p3 (fun i hi => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      obtain ⟨k, hk, rfl⟩ : ∃ k < 18, i = 120 + k := ⟨i - 120, by omega, by omega⟩
      rw [d2 k hk]
      interval_cases k <;> simp <;> first | exact p3 _ | simp
  · have e1 : ((tl : ℕ) : ℝ) * U K Wb ≥ 0 := by positivity
    unfold costA3; push_cast; nlinarith

end STA3

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem hkey_abs_le (Zf : ℕ → ℤ) (Zmax : ℕ) (hZ : ∀ j, |Zf j| ≤ Zmax) (t0 tl b0 bl tc bc : ℕ) :
    |hkey Zf t0 tl b0 bl tc bc| ≤ ((tl + bl) * Zmax : ℕ) := by
  unfold hkey
  have h1 : ∀ (b : ℕ) (hb : 0 < b) (hb3 : b ≤ 3) (c m s : ℕ),
      |∑ j ∈ Finset.range m, val (dig b c j) * Zf (s + j)| ≤ (m * Zmax : ℕ) := by
    intro b hb hb3 c m s
    calc |∑ j ∈ Finset.range m, val (dig b c j) * Zf (s + j)|
        ≤ ∑ j ∈ Finset.range m, |val (dig b c j) * Zf (s + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range m, (Zmax : ℤ) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          have := val_abs_le (dig b c j) (by have := dig_lt b c j hb; omega)
          calc |val (dig b c j)| * |Zf (s + j)| ≤ 1 * Zmax :=
                mul_le_mul this (hZ _) (abs_nonneg _) (by norm_num)
            _ = Zmax := one_mul _
      _ = (m * Zmax : ℕ) := by simp
  calc _ ≤ |∑ j ∈ Finset.range tl, val (dig 3 tc j) * Zf (t0 + j)| +
        |∑ j ∈ Finset.range bl, val (dig 2 bc j) * Zf (b0 + j)| := abs_add_le _ _
    _ ≤ ((tl * Zmax : ℕ) : ℤ) + ((bl * Zmax : ℕ) : ℤ) :=
        add_le_add (h1 3 (by norm_num) le_rfl _ _ _) (h1 2 (by norm_num) (by norm_num) _ _ _)
    _ = _ := by push_cast; ring

theorem emod_toNat_lt (x : ℤ) (p : ℕ) (hp : 0 < p) : (x % (p : ℤ)).toNat < p := by
  have h1 := Int.emod_nonneg x (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by exact_mod_cast hp : (0 : ℤ) < p)
  omega

theorem emod_toNat_cast (x : ℤ) (p : ℕ) (hp : 0 < p) : (((x % (p : ℤ)).toNat : ℕ) : ℤ) = x % p := by
  have h1 := Int.emod_nonneg x (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
  omega

theorem twOf_le (p q : ℕ) : twOf p q ≤ 1 := by unfold twOf; split_ifs <;> omega

theorem tnz_zero (c : ℕ) : tnz 0 c = 0 := by simp [tnz]

section SIDEL
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem lm_e2 (N ℓ : ℕ) : lmL N ℓ + e2L N ℓ = N / 3 + ℓ := by unfold lmL e2L; omega

theorem q_le_p {p q : ℕ} (hp : 0 < p) (hqp : q ∣ p) : q ≤ p := Nat.le_of_dvd hp hqp

theorem P_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hqp : q ∣ p) : 0 < p / q :=
  Nat.div_pos (q_le_p hp hqp) hq

theorem m7_tnz_zero (tl : ℕ) : tnz tl 0 = 0 := by
  unfold tnz nzd dig; simp

theorem m7_tnz_getD (tl w m : ℕ) : tnz tl ((tcodes tl w).getD m 0) ≤ w := by
  by_cases h : m < (tcodes tl w).length
  · rw [List.getD_eq_getElem _ _ h]
    exact (mem_tcodes.mp (List.getElem_mem h)).2
  · rw [List.getD_eq_default _ _ (by omega), m7_tnz_zero]; exact Nat.zero_le _

theorem m7_tcodes_len (tl w : ℕ) : (tcodes tl w).length ≤ 3 ^ tl :=
  (List.length_filter_le _ _).trans (by simp)

theorem m7_pow3_le (N : ℕ) : 3 ^ (N / 6) ≤ 2 ^ N := by
  calc 3 ^ (N / 6) ≤ 4 ^ (N / 6) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * (N / 6)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem x7h_base (B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) :
    B ≤ B * B ∧ 64 * B ≤ B * B ∧ 64 * (B * B) ≤ B * B * B ∧ 64 * (B * B * B) ≤ V := by
  have e1 : B * 64 ≤ B * B := Nat.mul_le_mul_left B hB
  have e2 : B * B * 64 ≤ B * B * B := Nat.mul_le_mul_left (B * B) hB
  have e3 : B ^ 3 = B * B * B := by ring
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem x7h_zbase (B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) :
    (B : ℤ) ≤ B * B ∧ (64 : ℤ) * B ≤ B * B ∧ (64 : ℤ) * (B * B) ≤ B * B * B ∧
      (64 : ℤ) * (B * B * B) ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3, by exact_mod_cast b4⟩

theorem x7h_kv1 (B V p q t P bf N1 x : ℕ) (a s c : ℤ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V)
    (ha : |a| ≤ B) (has : |a * s| ≤ B * B) (hs : |s| ≤ B) (hc : |c| ≤ B)
    (hp : p ≤ B) (hq : q ≤ B) (ht : t ≤ B) (hP : P ≤ B) (hbf : bf ≤ B * B + B) (hN1 : N1 ≤ B)
    (hx : x ≤ B) :
    |a| + |s| + |a * s| + |c| + p + q + t * P + t + P + bf * N1 + N1 + x ≤ (V : ℤ) := by
  obtain ⟨z1, z2, z3, z4⟩ := x7h_zbase B V hB hV
  have tP : (t : ℤ) * P ≤ B * B := by exact_mod_cast Nat.mul_le_mul ht hP
  have bN : (bf : ℤ) * N1 ≤ B * B * B + B * B := by
    have h := Nat.mul_le_mul hbf hN1
    have e : (B * B + B) * B = B * B * B + B * B := by ring
    rw [e] at h; exact_mod_cast h
  have cp : (p : ℤ) ≤ B := by exact_mod_cast hp
  have cq : (q : ℤ) ≤ B := by exact_mod_cast hq
  have ct : (t : ℤ) ≤ B := by exact_mod_cast ht
  have cP : (P : ℤ) ≤ B := by exact_mod_cast hP
  have cN : (N1 : ℤ) ≤ B := by exact_mod_cast hN1
  have cx : (x : ℤ) ≤ B := by exact_mod_cast hx
  linarith only [ha, has, hs, hc, cp, cq, ct, cP, cN, cx, tP, bN, z1, z2, z3, z4]

theorem x7h_kv2 (B V p q t gm gw P P2 af bb x N1 N2 tw : ℕ) (a s c : ℤ) (hB : 64 ≤ B)
    (hV : 64 * B ^ 3 ≤ V) (ha : |a| ≤ B) (has : |a * s| ≤ B * B) (hs : |s| ≤ B)
    (hc : |c| ≤ B * B + B) (hp : p ≤ B) (hq : q ≤ B) (ht : t ≤ B) (hgm : gm ≤ 1) (hgw : gw ≤ B)
    (htg : t * gm ≤ gw) (hP : P ≤ B) (hP2 : P2 ≤ 2 * B) (haf : af ≤ B * B + B)
    (hbb : bb ≤ B * B + B) (hx : x ≤ B) (hN1 : N1 ≤ B) (hN2 : N2 ≤ B) (htw : tw ≤ 1) :
    |a| + |s| + |a * s| + |c| + p + q + t + gm + t * gm + gw + |(gw : ℤ) - (t : ℤ) * gm| + P +
      |((gw : ℤ) - (t : ℤ) * gm) * P| + P2 + af + bb + x + N1 + 2 * N2 + 2 + tw ≤ (V : ℤ) := by
  obtain ⟨z1, z2, z3, z4⟩ := x7h_zbase B V hB hV
  have ctg : (t : ℤ) * gm ≤ gw := by exact_mod_cast htg
  have cgw : (gw : ℤ) ≤ B := by exact_mod_cast hgw
  have ctg0 : (0 : ℤ) ≤ (t : ℤ) * gm := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hd0 : (0 : ℤ) ≤ (gw : ℤ) - (t : ℤ) * gm := by linarith only [ctg]
  have cP : (P : ℤ) ≤ B := by exact_mod_cast hP
  have hd1 : |(gw : ℤ) - (t : ℤ) * gm| ≤ B := by
    rw [abs_of_nonneg hd0]; linarith only [ctg0, cgw]
  have hd2 : |((gw : ℤ) - (t : ℤ) * gm) * P| ≤ B * B := by
    rw [abs_mul, abs_of_nonneg hd0, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul (by linarith only [ctg0, cgw]) cP (Int.natCast_nonneg _)
      (Int.natCast_nonneg _)
  have cp : (p : ℤ) ≤ B := by exact_mod_cast hp
  have cq : (q : ℤ) ≤ B := by exact_mod_cast hq
  have ct : (t : ℤ) ≤ B := by exact_mod_cast ht
  have cgm : (gm : ℤ) ≤ 1 := by exact_mod_cast hgm
  have cP2 : (P2 : ℤ) ≤ 2 * B := by exact_mod_cast hP2
  have caf : (af : ℤ) ≤ B * B + B := by exact_mod_cast haf
  have cbb : (bb : ℤ) ≤ B * B + B := by exact_mod_cast hbb
  have cx : (x : ℤ) ≤ B := by exact_mod_cast hx
  have cN1 : (N1 : ℤ) ≤ B := by exact_mod_cast hN1
  have cN2 : (N2 : ℤ) ≤ B := by exact_mod_cast hN2
  have ctw : (tw : ℤ) ≤ 1 := by exact_mod_cast htw
  have cB : (64 : ℤ) ≤ B := by exact_mod_cast hB
  linarith only [ha, has, hs, hc, cp, cq, ct, cgm, ctg, cgw, hd1, cP, hd2, cP2, caf, cbb, cx,
    cN1, cN2, ctw, z1, z2, z3, z4, cB]

theorem x7h_bn (af bb N1 p q X G B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V)
    (haf : af ≤ B * B + B) (hbb : bb ≤ B * B + B) (hN1 : N1 ≤ B) (hp : p ≤ B) (hq : q ≤ B)
    (hX : X ≤ B) (hG : G ≤ B) :
    (af + bb + 2) * N1 + af + bb + 2 * p + q + 2 + X + G ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  have e1 : (af + bb + 2) * N1 ≤ (2 * (B * B) + 2 * B + 2) * B := Nat.mul_le_mul (by omega) hN1
  have e2 : (2 * (B * B) + 2 * B + 2) * B = 2 * (B * B * B) + 2 * (B * B) + 2 * B := by ring
  omega

theorem x7h_cV (N1 N2 tw cap B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) (hN1 : N1 ≤ B)
    (hN2 : N2 ≤ B) (htw : tw ≤ 1) (hcap : cap ≤ B) :
    (N2 + 1) * (N1 + N1 * tw) + cap ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  have e0 : N1 * tw ≤ N1 := (Nat.mul_le_mul_left _ htw).trans_eq (mul_one _)
  have e1 : (N2 + 1) * (N1 + N1 * tw) ≤ (B + 1) * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : (B + 1) * (2 * B) = 2 * (B * B) + 2 * B := by ring
  omega

theorem x7h_N2V (N1 N2 B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) (hN1 : N1 ≤ B)
    (hN2 : N2 ≤ B) : N1 + 2 * N2 + 2 ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  omega

theorem x7h_hV (l1 d1 l2 d2 N1 N2 n cap RF SF ZT TC1 TC2 Zmax X1F CF GF P t1 c1 t2 c2 PF pb gm
    B V : ℕ) (hB : 64 ≤ B) (hV : 64 * B ^ 3 ≤ V) (h1 : 3 ^ l1 ≤ B) (h2 : 2 ^ d1 ≤ B)
    (h3 : 3 ^ l2 ≤ B) (h4 : 2 ^ d2 ≤ B) (hN1 : N1 ≤ B) (hN2 : N2 ≤ B) (hn : n ≤ B)
    (hcn : cap * n ≤ B * B)
    (hc : RF + SF + ZT + TC1 + TC2 + X1F + CF + GF + PF + pb + gm ≤ 4 * B)
    (hZ : Zmax ≤ B) (hnZ : n * Zmax ≤ B) (hP : P ≤ B) (ht1 : t1 ≤ B) (hl1 : l1 ≤ B)
    (hc1 : c1 ≤ B) (hd1 : d1 ≤ B) (ht2 : t2 ≤ B) (hl2 : l2 ≤ B) (hc2 : c2 ≤ B) (hd2 : d2 ≤ B) :
    3 ^ l1 + 2 ^ d1 + 3 ^ l2 + 2 ^ d2 + N1 + N2 + n + cap * n + RF + SF + ZT + TC1 + TC2 +
      Zmax + 4 + 2 * (n * Zmax) + 2 * n + X1F + CF + GF + P + t1 + l1 + c1 + d1 + t2 + l2 + c2 +
      d2 + PF + pb + 20 + gm ≤ V := by
  obtain ⟨b1, b2, b3, b4⟩ := x7h_base B V hB hV
  omega

theorem x7h_hk (Zf : ℕ → ℤ) (Zmax B : ℕ) (hZ : ∀ j, |Zf j| ≤ Zmax) (t0 tl b0 bl tc bc N : ℕ)
    (hs : tl + bl ≤ N) (hNZ : N * Zmax ≤ B) : |hkey Zf t0 tl b0 bl tc bc| ≤ (B : ℤ) := by
  have h2 : (tl + bl) * Zmax ≤ B := le_trans (Nat.mul_le_mul_right _ hs) hNZ
  exact le_trans (hkey_abs_le Zf Zmax hZ t0 tl b0 bl tc bc) (by exact_mod_cast h2)

theorem x7h_hkm (a : ℤ) (α B : ℕ) (ha : |a| ≤ B) (hα : α ≤ B) : |a * (α : ℤ)| ≤ B * B := by
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul ha (by exact_mod_cast hα) (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem x7h_hkmn (a : ℤ) (α B : ℕ) (ha : |a| ≤ B) (hα : α ≤ B) : |a * -(α : ℤ)| ≤ B * B := by
  rw [mul_neg, abs_neg]; exact x7h_hkm a α B ha hα

theorem x7h_absc (α B : ℕ) (hα : α ≤ B) : |(α : ℤ)| ≤ B := by
  rw [Nat.abs_cast]; exact_mod_cast hα

theorem x7h_absn (α B : ℕ) (hα : α ≤ B) : |-(α : ℤ)| ≤ B := by
  rw [abs_neg]; exact x7h_absc α B hα

theorem x7h_absc2 (α B : ℕ) (hα : α ≤ B) : |(α : ℤ)| ≤ B * B + B := by
  have := x7h_absc α B hα
  have h0 : (0 : ℤ) ≤ B * B := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  linarith only [this, h0]

theorem x7h_abs0 (B : ℕ) : |(0 : ℤ)| ≤ B := by rw [abs_zero]; exact Int.natCast_nonneg _

theorem x7h_ατ (α β B : ℕ) (τ : ℤ) (hα : α ≤ B) (hβ : β ≤ B) (hτ : |τ| ≤ B) :
    |(α : ℤ) * τ + β| ≤ B * B + B := by
  have h1 := abs_add_le ((α : ℤ) * τ) β
  have h2 : |(α : ℤ) * τ| ≤ B * B := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hα) hτ (abs_nonneg _) (Int.natCast_nonneg _)
  have h3 := x7h_absc β B hβ
  linarith only [h1, h2, h3]

theorem x7h_xlt (e : ℤ) (p B : ℕ) (hp : 0 < p) (hpB : p ≤ B) : (e % (p : ℤ)).toNat ≤ B :=
  (emod_toNat_lt e p hp).le.trans hpB

theorem x7h_x1 (a : ℤ) (p x : ℕ) (hp : 0 < p) (hx : x = (a % (p : ℤ)).toNat) :
    (a + 0) % (p : ℤ) = x := by
  subst hx; rw [add_zero, emod_toNat_cast _ _ hp]

theorem x7h_x2 (e : ℤ) (p x : ℕ) (hp : 0 < p) (hx : x = (e % (p : ℤ)).toNat) :
    e % (p : ℤ) = x := by
  subst hx; rw [emod_toNat_cast _ _ hp]

theorem x7h_bf (x q t P b : ℕ) (hb : b = x / q + t * P) :
    (x : ℤ) / (q : ℤ) + (t : ℤ) * P = b := by
  subst hb; push_cast; ring

theorem x7h_bfL (x q t P b : ℕ) (ht : t = 0) (hb : b = x / q) :
    (x : ℤ) / (q : ℤ) + (t : ℤ) * P = b := by
  subst ht hb; push_cast; ring

theorem x7h_bfb (b x q t P B : ℕ) (hb : b = x / q + t * P) (hx : x ≤ B) (ht : t ≤ B)
    (hP : P ≤ B) : b ≤ B * B + B := by
  subst hb
  have e1 := Nat.div_le_self x q
  have e2 := Nat.mul_le_mul ht hP
  omega

theorem x7h_bfbL (b x q B : ℕ) (hb : b = x / q) (hx : x ≤ B) : b ≤ B * B + B := by
  subst hb
  have e1 := Nat.div_le_self x q
  have e2 : B ≤ B * B + B := Nat.le_add_left _ _
  omega

theorem x7h_A (w t gm P x q a : ℕ) (hgm : gm = 1) (htw : t ≤ w) (hP0 : 0 < P)
    (ha : a = (((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) +
      (((P : ℤ) - ((x / q : ℕ) : ℤ)) % (P : ℤ))).toNat) :
    ((w : ℤ) - (t : ℤ) * gm) * P + ((P : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgm ha
  have h1 : (0 : ℤ) ≤ ((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) := by
    have : (t : ℤ) ≤ w := by exact_mod_cast htw
    exact mul_nonneg (by linarith only [this]) (Int.natCast_nonneg _)
  have h2 := Int.emod_nonneg ((P : ℤ) - ((x / q : ℕ) : ℤ)) (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg (add_nonneg h1 h2)]
  push_cast; ring

theorem x7h_B (w t gm P P2 x q a : ℕ) (hgm : gm = 1) (htw : t ≤ w) (hP0 : 0 < P)
    (hP2 : (P2 : ℤ) = (P : ℤ) * 2 - 1)
    (ha : a = (((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) +
      (((P : ℤ) * 2 - 1 - ((x / q : ℕ) : ℤ)) % (P : ℤ))).toNat) :
    ((w : ℤ) - (t : ℤ) * gm) * P + ((P2 : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgm ha
  have h1 : (0 : ℤ) ≤ ((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) := by
    have : (t : ℤ) ≤ w := by exact_mod_cast htw
    exact mul_nonneg (by linarith only [this]) (Int.natCast_nonneg _)
  have h2 := Int.emod_nonneg ((P : ℤ) * 2 - 1 - ((x / q : ℕ) : ℤ))
    (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg (add_nonneg h1 h2), hP2]
  push_cast; ring

theorem x7h_AL (gw t gm P x q a : ℕ) (hgw : gw = 0) (ht : t = 0) (hP0 : 0 < P)
    (ha : a = (((P : ℤ) - ((x / q : ℕ) : ℤ)) % (P : ℤ)).toNat) :
    ((gw : ℤ) - (t : ℤ) * gm) * P + ((P : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgw ht ha
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0))]
  push_cast; ring

theorem x7h_BL (gw t gm P P2 x q a : ℕ) (hgw : gw = 0) (ht : t = 0) (hP0 : 0 < P)
    (hP2 : (P2 : ℤ) = (P : ℤ) * 2 - 1)
    (ha : a = ((((P : ℤ) * 2 - 1 - ((x / q : ℕ) : ℤ))) % (P : ℤ)).toNat) :
    ((gw : ℤ) - (t : ℤ) * gm) * P + ((P2 : ℤ) - (x : ℤ) / q) % P = a := by
  subst hgw ht ha
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hP0.ne' : (P : ℤ) ≠ 0)), hP2]
  push_cast; ring

theorem x7h_afb (a w t P B : ℕ) (r : ℤ)
    (ha : a = (((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) + r % (P : ℤ)).toNat) (htw : t ≤ w)
    (hw : w ≤ B) (hP0 : 0 < P) (hP : P ≤ B) : a ≤ B * B + B := by
  subst ha
  have c1 : (t : ℤ) ≤ w := by exact_mod_cast htw
  have c2 : (w : ℤ) ≤ B := by exact_mod_cast hw
  have c3 : (P : ℤ) ≤ B := by exact_mod_cast hP
  have t0 : (0 : ℤ) ≤ t := Int.natCast_nonneg _
  have h1 : ((w : ℤ) - (t : ℤ) * 1) * (P : ℤ) ≤ B * B :=
    mul_le_mul (by linarith only [c2, t0]) c3 (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h2 := Int.emod_lt_of_pos r (by exact_mod_cast hP0 : (0 : ℤ) < P)
  apply Int.toNat_le.mpr
  push_cast
  linarith only [h1, h2, c3]

theorem x7h_afbL (a P B : ℕ) (r : ℤ) (ha : a = (r % (P : ℤ)).toNat) (hP0 : 0 < P)
    (hP : P ≤ B) : a ≤ B * B + B := by
  subst ha
  have := x7h_xlt r P B hP0 hP
  have e2 : B ≤ B * B + B := Nat.le_add_left _ _
  omega

theorem x7h_P2 (P B : ℕ) (h : P ≤ B) : P * 2 - 1 ≤ 2 * B := by omega

theorem x7h_P2m1 (P : ℕ) (hP0 : 0 < P) : (((P * 2 - 1 : ℕ)) : ℤ) = (P : ℤ) * 2 - 1 := by
  have : 1 ≤ P * 2 := by omega
  push_cast [Nat.cast_sub this]; ring

theorem x7h_tz0 (c gm : ℕ) : tnz 0 c * gm ≤ 0 := by simp [tnz]

theorem x7h_tz0B (c B : ℕ) : tnz 0 c ≤ B := by simp [tnz]

theorem x7h_tz0e (c : ℕ) : tnz 0 c = 0 := by simp [tnz]

theorem x7h_numsR (N ℓ w p q Zmax B : ℕ) (hN : 0 < N) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6)
    (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (hNB : 4 ^ N * 64 * (N + 1) ≤ B)
    (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B) :
    64 ≤ B ∧ N ≤ B ∧ Zmax ≤ B ∧ N * Zmax ≤ B ∧ q ≤ B ∧ p / q ≤ B ∧ 0 < p / q ∧ w ≤ B ∧
      N1R N ℓ w ≤ B ∧ N2R N ℓ w ≤ B ∧ 3 ^ (N / 6) ≤ B ∧ 2 ^ e3R N ℓ ≤ B ∧
      2 ^ e4R N ℓ ≤ B := by
  have hqp' := q_le_p hp hqp
  have hP0 := P_pos hp hq hqp
  have hPp : p / q ≤ p := Nat.div_le_self _ _
  have he4 : e4R N ℓ ≤ N := by unfold e4R; omega
  have he3 : e3R N ℓ ≤ N := by unfold e3R; omega
  have h4N : 4 ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
  have hlen := m7_tcodes_len (N / 6) w
  have h3 := m7_pow3_le N
  have h2e3 : 2 ^ e3R N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) he3
  have h2e4 : 2 ^ e4R N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) he4
  have hN1 : N1R N ℓ w ≤ 4 ^ N := by
    unfold N1R; rw [h4N]; exact Nat.mul_le_mul (hlen.trans h3) h2e3
  have hN2 : N2R N ℓ w ≤ 4 ^ N := by
    unfold N2R; rw [h4N]; exact Nat.mul_le_mul (hlen.trans h3) h2e4
  have h2N4 : 2 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by norm_num) N
  have h4B : 4 ^ N * 64 ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hNB
  have hNle : N + 1 ≤ B :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hNB
  have hZle : Zmax ≤ B :=
    le_trans (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hZB
  have hNZ : N * Zmax ≤ B := le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hZB
  have h41 := Nat.one_le_pow N 4 (by norm_num)
  have h4le : 4 ^ N ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h4B
  exact ⟨by omega, by omega, hZle, hNZ, hqp'.trans hpB, hPp.trans hpB, hP0, by omega,
    hN1.trans h4le, hN2.trans h4le, (h3.trans h2N4).trans h4le, (h2e3.trans h2N4).trans h4le,
    (h2e4.trans h2N4).trans h4le⟩

theorem x7h_dimsR (N ℓ : ℕ) (hℓ : N / 3 + ℓ ≤ N) :
    0 + N / 6 ≤ crR N ℓ ∧ 0 + N / 6 ≤ N ∧ crR N ℓ + e3R N ℓ ≤ N ∧ N / 6 + N / 6 ≤ rmR N ℓ ∧
      N / 6 + N / 6 ≤ N ∧ rmR N ℓ + e4R N ℓ ≤ N ∧
      (∀ j, (0 ≤ j ∧ j < 0 + N / 6 ∨ crR N ℓ ≤ j ∧ j < crR N ℓ + e3R N ℓ) →
        ¬ (N / 6 ≤ j ∧ j < N / 6 + N / 6 ∨ rmR N ℓ ≤ j ∧ j < rmR N ℓ + e4R N ℓ)) ∧
      crR N ℓ ≤ N ∧ e3R N ℓ ≤ N ∧ rmR N ℓ ≤ N ∧ e4R N ℓ ≤ N ∧ N / 6 ≤ N ∧
      N / 6 + e3R N ℓ ≤ N ∧ N / 6 + e4R N ℓ ≤ N := by
  unfold e4R rmR crR e3R
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j h => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem x7h_numsL (N ℓ p q Zmax B : ℕ) (hN : 0 < N) (hℓ : N / 3 + ℓ ≤ N)
    (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (hNB : 2 ^ N * 64 * (N + 1) ≤ B)
    (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B) :
    64 ≤ B ∧ N ≤ B ∧ Zmax ≤ B ∧ N * Zmax ≤ B ∧ q ≤ B ∧ p / q ≤ B ∧ 0 < p / q ∧
      2 ^ lmL N ℓ ≤ B ∧ 2 ^ e2L N ℓ ≤ B := by
  have hqp' := q_le_p hp hqp
  have hP0 := P_pos hp hq hqp
  have hPp : p / q ≤ p := Nat.div_le_self _ _
  have hlm : lmL N ℓ ≤ N := by unfold lmL; omega
  have he2 : e2L N ℓ ≤ N := by unfold e2L; omega
  have h2lm : 2 ^ lmL N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hlm
  have h2e2 : 2 ^ e2L N ℓ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) he2
  have h2B : 2 ^ N * 64 ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hNB
  have hNle : N + 1 ≤ B :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hNB
  have hZle : Zmax ≤ B :=
    le_trans (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hZB
  have hNZ : N * Zmax ≤ B := le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hZB
  have h21 := Nat.one_le_two_pow (n := N)
  have h2le : 2 ^ N ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h2B
  exact ⟨by omega, by omega, hZle, hNZ, hqp'.trans hpB, hPp.trans hpB, hP0,
    h2lm.trans h2le, h2e2.trans h2le⟩

theorem x7h_dimsL (N ℓ : ℕ) (hℓ : N / 3 + ℓ ≤ N) :
    (0 + 0 ≤ 0) ∧ 0 + 0 ≤ N ∧ 0 + lmL N ℓ ≤ N ∧ 0 + 0 ≤ lmL N ℓ ∧ lmL N ℓ + e2L N ℓ ≤ N ∧
      (∀ j, (0 ≤ j ∧ j < 0 + 0 ∨ 0 ≤ j ∧ j < 0 + lmL N ℓ) →
        ¬ (0 ≤ j ∧ j < 0 + 0 ∨ lmL N ℓ ≤ j ∧ j < lmL N ℓ + e2L N ℓ)) ∧
      lmL N ℓ ≤ N ∧ e2L N ℓ ≤ N := by
  unfold lmL e2L
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun j h => by omega, by omega,
    by omega⟩

theorem x7h_KR (K : ℕ) (hK : 200 < K) :
    12 < K ∧ 13 < K ∧ 14 < K ∧ 16 < K ∧ 6 < K ∧ 3 < K ∧ 19 < K ∧ 8 < K ∧ 8 < K := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem x7h_KL (K : ℕ) (hK : 200 < K) :
    9 < K ∧ 10 < K ∧ 11 < K ∧ 15 < K ∧ 6 < K ∧ 3 < K ∧ 19 < K ∧ 7 < K ∧ 7 < K := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem x7h_c4 (B : ℕ) (hB : 64 ≤ B) (s : ℕ) (hs : s ≤ 256) : s ≤ 4 * B := by omega

theorem x7h_c1 (B : ℕ) (hB : 64 ≤ B) (s : ℕ) (hs : s ≤ 64) : s ≤ B := le_trans hs hB

set_option maxHeartbeats 40000000 in
theorem Sem_sideL (N ℓ p q α β cap Zmax B V : ℕ) (z : Fin N → ℤ) (σ : St)
    (hN : 0 < N) (hℓ : N / 3 + ℓ ≤ N) (hq : 0 < q) (hqp : q ∣ p) (hp : 0 < p) (hα : α < p)
    (hβ : β < p) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hG0 : σ 19 0 = p) (hG1 : σ 19 1 = q) (hG2 : σ 19 2 = ((p / q : ℕ) : ℤ))
    (hG3 : σ 19 3 = ((p / q : ℕ) : ℤ) * 2 - 1) (hG4 : σ 19 4 = twOf p q) (hG5 : σ 19 5 = N)
    (hL : ∀ k < 18, σ 19 (100 + k) = ([((2 ^ lmL N ℓ : ℕ) : ℤ), 0, 0, 0, (lmL N ℓ : ℤ), α, 0,
      ((2 ^ lmL N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ : ℕ) : ℤ), 0, 0, (lmL N ℓ : ℤ), (e2L N ℓ : ℤ), β,
      ((2 ^ e2L N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ * 2 : ℕ) : ℤ), 0, cap] : List ℤ).getD k 0)
    (hZf : ∀ j, σ 3 j = zf z j) (hZ : ∀ j, |zf z j| ≤ Zmax) (h7 : σ 7 0 = 0)
    (h10 : ∀ i, σ 10 i = 0) (h15 : ∀ i, σ 15 i = 0)
    (hNB : 2 ^ N * 64 * (N + 1) ≤ B) (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B)
    (hcapB : cap ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (sideS 100 7 7 9 10 11 15 6 3 1) σ (fun y =>
      (y 1 0 = if cap < scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) (BfL N ℓ p q α z)
          (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z) then 1 else σ 1 0) ∧
      (scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) (BfL N ℓ p q α z)
          (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z) ≤ cap →
        (∀ i, y 15 i = recF N (EL N ℓ) (psL N ℓ p q α β z) i) ∧
        y 19 118 = (psL N ℓ p q α β z).length) ∧
      (∀ t i, t ≠ 1 → t ≠ 9 → t ≠ 10 → t ≠ 11 → t ≠ 15 → t ≠ 6 → t ≠ 19 → y t i = σ t i) ∧
      (∀ i, i ≠ 118 → y 19 i = σ 19 i) ∧ |y 19 118| ≤ V ∧
      (∀ r ∈ [11, 12, 13, 44, 99], y 1 r = σ 1 r))
      (sideCost K Wb N (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q)
        (BfL N ℓ p q α z) (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z)) cap) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  obtain ⟨hB64, hNB', hZle, hNZ, hqB, hPB, hP0, h2lmB, h2e2B⟩ :=
    x7h_numsL N ℓ p q Zmax B hN hℓ hq hqp hp hNB hZB hpB
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := x7h_dimsL N ℓ hℓ
  have hαB : α ≤ B := (le_of_lt hα).trans hpB
  have hβB : β ≤ B := (le_of_lt hβ).trans hpB
  have hP2m1 := x7h_P2m1 (p / q) hP0
  have hlmB : lmL N ℓ ≤ B := d7.trans hNB'
  have he2B : e2L N ℓ ≤ B := d8.trans hNB'
  have aH1 : ∀ k, |hkey (zf z) 0 0 0 (lmL N ℓ) 0 (k % 2 ^ lmL N ℓ)| ≤ (B : ℤ) := fun k =>
    x7h_hk (zf z) Zmax B hZ 0 0 0 (lmL N ℓ) 0 _ N d3 hNZ
  have aH2 : ∀ k, |hkey (zf z) 0 0 (lmL N ℓ) (e2L N ℓ) 0 (k % 2 ^ e2L N ℓ)| ≤ (B : ℤ) :=
    fun k => x7h_hk (zf z) Zmax B hZ 0 0 (lmL N ℓ) (e2L N ℓ) 0 _ N ((Nat.zero_add _).le.trans d8) hNZ
  have aX1 : ∀ k, X1L N ℓ p α z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aX2 : ∀ k, X2L N ℓ p α β z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aBf : ∀ k, BfL N ℓ p q α z k ≤ B * B + B := fun k => x7h_bfbL _ _ q B rfl (aX1 k)
  have aAf : ∀ k, AfL N ℓ p q α β z k ≤ B * B + B := fun k => x7h_afbL _ (p / q) B _ rfl hP0 hPB
  have aBbf : ∀ k, BbfL N ℓ p q α β z k ≤ B * B + B := fun k =>
    x7h_afbL _ (p / q) B _ rfl hP0 hPB
  have hcV := x7h_cV (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) cap B V hB64 hBV h2lmB h2e2B
    (twOf_le p q) hcapB
  have hKs := x7h_KL K hK
  exact Sem_side (K := K) (Wb := Wb) (low := low) (n := N) (t1 := 0) (l1 := 0) (c1 := 0)
    (d1 := lmL N ℓ) (t2 := 0) (l2 := 0) (c2 := lmL N ℓ) (d2 := e2L N ℓ) (TC1 := 7) (TC2 := 7)
    (RF := 15) (SF := 6) (ZT := 3) (V := V) (Zmax := Zmax) (X1F := 9) (CF := 10) (GF := 11)
    (N1 := 2 ^ lmL N ℓ) (N2 := 2 ^ e2L N ℓ) (p := p) (q := q) (gw := 0) (gm := 1) (P := p / q)
    (P2m1 := p / q * 2 - 1) (tw := twOf p q) (cap := cap) (PF := 19) (pb := 100) (Zf := zf z)
    (tcf1 := fun _ => 0) (tcf2 := fun _ => 0) (X1f := X1L N ℓ p α z) (X2f := X2L N ℓ p α β z)
    (Bf := BfL N ℓ p q α z) (Af := AfL N ℓ p q α β z) (Bbf := BbfL N ℓ p q α β z) (E := EL N ℓ)
    (sα := α) (c01 := 0) (c02 := β) (σ := σ)
    (hdis1 := Or.inl d1) (hn11 := d2) (hn12 := d3)
    (hdis2 := Or.inl d4) (hn21 := d2) (hn22 := d5)
    (hdj := d6) (hE := fun k1 k2 j => rfl) (hn0 := hN) (htw := twOf_le p q) (hp := hp)
    (hfr := by decide) (hfr2 := by decide) (hfrK := hKs) (hZf := hZf) (hZ := hZ)
    (htc1 := fun k hk => ⟨by rw [Nat.div_eq_of_lt hk, h7]; rfl, Nat.one_pos⟩)
    (htc2 := fun k hk => ⟨by rw [Nat.div_eq_of_lt hk, h7]; rfl, Nat.one_pos⟩)
    (hC0 := h10) (hR0 := h15)
    (hX1 := fun k _ => x7h_x1 _ p _ hp rfl)
    (hBf := fun k _ => x7h_bfL _ q _ (p / q) _ (x7h_tz0e _) rfl)
    (hX2 := fun k _ => x7h_x2 _ p _ hp rfl)
    (hA := fun k _ => x7h_AL 0 _ 1 (p / q) _ q _ rfl (x7h_tz0e _) hP0 rfl)
    (hB := fun k _ => x7h_BL 0 _ 1 (p / q) _ _ q _ rfl (x7h_tz0e _) hP0 hP2m1 rfl)
    (hKV1 := fun k _ => x7h_kv1 B V p q _ (p / q) _ _ _ _ _ 0 hB64 hBV (aH1 k)
      (x7h_hkm _ α B (aH1 k) hαB) (x7h_absc α B hαB) (x7h_abs0 B) hpB hqB (x7h_tz0B _ B) hPB
      (aBf k) h2lmB (aX1 k))
    (hKV2 := fun k _ => x7h_kv2 B V p q _ 1 0 (p / q) _ _ _ _ _ _ _ _ _ _ hB64 hBV (aH2 k)
      (x7h_hkm _ α B (aH2 k) hαB) (x7h_absc α B hαB) (x7h_absc2 β B hβB) hpB hqB
      (x7h_tz0B _ B) le_rfl (Nat.zero_le B) (x7h_tz0 _ 1) hPB (x7h_P2 _ B hPB) (aAf k) (aBbf k)
      (aX2 k) h2lmB h2e2B (twOf_le p q))
    (hBN := fun k _ => x7h_bn _ _ _ p q 9 11 B V hB64 hBV (aAf k) (aBbf k) h2lmB hpB hqB
      (x7h_c1 B hB64 _ (by norm_num)) (x7h_c1 B hB64 _ (by norm_num)))
    (hcV := hcV) (hN2V := x7h_N2V _ _ B V hB64 hBV h2lmB h2e2B) (hVW := hVW)
    (hV := x7h_hV 0 (lmL N ℓ) 0 (e2L N ℓ) _ _ N cap 15 6 3 7 7 Zmax 9 10 11 (p / q) 0 0 0
      (lmL N ℓ) 19 100 1 B V hB64 hBV (x7h_c1 B hB64 _ (by norm_num)) h2lmB
      (x7h_c1 B hB64 _ (by norm_num)) h2e2B h2lmB h2e2B hNB' (Nat.mul_le_mul hcapB hNB')
      (x7h_c4 B hB64 _ (by norm_num)) hZle hNZ hPB (Nat.zero_le B) (Nat.zero_le B)
      (Nat.zero_le B) hlmB (Nat.zero_le B) (Nat.zero_le B) hlmB he2B)
    (hPFV := hPFV)
    (hP0 := hL 0 (by norm_num)) (hP1 := hL 1 (by norm_num))
    (hP2 := hL 2 (by norm_num)) (hP3 := hL 3 (by norm_num))
    (hP4 := hL 4 (by norm_num)) (hP5 := hL 5 (by norm_num))
    (hP6 := hL 6 (by norm_num)) (hP7 := hL 7 (by norm_num))
    (hP8 := hL 8 (by norm_num)) (hP9 := hL 9 (by norm_num))
    (hP10 := hL 10 (by norm_num)) (hP11 := hL 11 (by norm_num))
    (hP12 := hL 12 (by norm_num)) (hP13 := hL 13 (by norm_num))
    (hP14 := hL 14 (by norm_num))
    (hP15 := (hL 15 (by norm_num)).trans (congrArg Nat.cast (Nat.mul_comm _ _)))
    (hP16 := hL 16 (by norm_num)) (hP17 := hL 17 (by norm_num))
    (hG0 := hG0) (hG1 := hG1) (hG2 := hG2) (hG3 := hG3.trans hP2m1.symm) (hG4 := hG4)
    (hG5 := hG5) (hpb := by norm_num) (h11 := r11) (h12 := r12) (h13 := r13) (h44 := r44)
    (h99 := h99)

set_option maxHeartbeats 40000000 in
theorem Sem_sideR (N ℓ w p q α β cap Zmax B V : ℕ) (τ : ℤ) (z : Fin N → ℤ) (σ : St)
    (hN : 0 < N) (h6 : 6 ∣ N) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) (hq : 0 < q) (hqp : q ∣ p)
    (hp : 0 < p) (hα : α < p) (hβ : β < p) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hG0 : σ 19 0 = p) (hG1 : σ 19 1 = q) (hG2 : σ 19 2 = ((p / q : ℕ) : ℤ))
    (hG3 : σ 19 3 = ((p / q : ℕ) : ℤ) * 2 - 1) (hG4 : σ 19 4 = twOf p q) (hG5 : σ 19 5 = N)
    (hL : ∀ k < 18, σ 19 (120 + k) = ([((2 ^ e3R N ℓ : ℕ) : ℤ), 0, ((N / 6 : ℕ) : ℤ),
      (crR N ℓ : ℤ), (e3R N ℓ : ℤ), -(α : ℤ), 0, ((N1R N ℓ w : ℕ) : ℤ), ((2 ^ e4R N ℓ : ℕ) : ℤ),
      ((N / 6 : ℕ) : ℤ), ((N / 6 : ℕ) : ℤ), (rmR N ℓ : ℤ), (e4R N ℓ : ℤ), (α : ℤ) * τ + β,
      ((N2R N ℓ w : ℕ) : ℤ), ((N2R N ℓ w * 2 : ℕ) : ℤ), (w : ℤ), cap] : List ℤ).getD k 0)
    (hZf : ∀ j, σ 3 j = zf z j) (hZ : ∀ j, |zf z j| ≤ Zmax) (hτ : |τ| ≤ Zmax)
    (h8 : ∀ i, σ 8 i = (tcodes (N / 6) w).getD i 0)
    (h13 : ∀ i, σ 13 i = 0) (h16 : ∀ i, σ 16 i = 0)
    (hNB : 4 ^ N * 64 * (N + 1) ≤ B) (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B)
    (hcapB : cap ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (sideS 120 8 8 12 13 14 16 6 3 1) σ (fun y =>
      (y 1 0 = if cap < scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q) (BfR N ℓ w p q α z)
          (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z) then 1 else σ 1 0) ∧
      (scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q) (BfR N ℓ w p q α z)
          (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z) ≤ cap →
        (∀ i, y 16 i = recF N (ER N ℓ w) (psR N ℓ w p q α β τ z) i) ∧
        y 19 138 = (psR N ℓ w p q α β τ z).length) ∧
      (∀ t i, t ≠ 1 → t ≠ 12 → t ≠ 13 → t ≠ 14 → t ≠ 16 → t ≠ 6 → t ≠ 19 → y t i = σ t i) ∧
      (∀ i, i ≠ 138 → y 19 i = σ 19 i) ∧ |y 19 138| ≤ V ∧
      (∀ r ∈ [11, 12, 13, 44, 99], y 1 r = σ 1 r))
      (sideCost K Wb N (N1R N ℓ w) (N2R N ℓ w) (scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q)
        (BfR N ℓ w p q α z) (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z)) cap) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  obtain ⟨hB64, hNB', hZle, hNZ, hqB, hPB, hP0, hwB, hN1B, hN2B, h3B, h2e3B, h2e4B⟩ :=
    x7h_numsR N ℓ w p q Zmax B hN hℓ hw hq hqp hp hNB hZB hpB
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := x7h_dimsR N ℓ hℓ
  have hαB : α ≤ B := (le_of_lt hα).trans hpB
  have hβB : β ≤ B := (le_of_lt hβ).trans hpB
  have hτB : |τ| ≤ (B : ℤ) := le_trans hτ (Nat.cast_le.mpr hZle)
  have hP2m1 := x7h_P2m1 (p / q) hP0
  have h6B : N / 6 ≤ B := d12.trans hNB'
  have aT1 : ∀ k, tnz (N / 6) (tc1R N ℓ w k) ≤ w := fun k => m7_tnz_getD _ _ _
  have aT2 : ∀ k, tnz (N / 6) (tc2R N ℓ w k) ≤ w := fun k => m7_tnz_getD _ _ _
  have aH1 : ∀ k, |hkey (zf z) 0 (N / 6) (crR N ℓ) (e3R N ℓ) (tc1R N ℓ w k) (k % 2 ^ e3R N ℓ)|
      ≤ (B : ℤ) := fun k =>
    x7h_hk (zf z) Zmax B hZ 0 (N / 6) (crR N ℓ) (e3R N ℓ) _ _ N
      d13 hNZ
  have aH2 : ∀ k, |hkey (zf z) (N / 6) (N / 6) (rmR N ℓ) (e4R N ℓ) (tc2R N ℓ w k)
      (k % 2 ^ e4R N ℓ)| ≤ (B : ℤ) := fun k =>
    x7h_hk (zf z) Zmax B hZ (N / 6) (N / 6) (rmR N ℓ) (e4R N ℓ) _ _ N
      d14 hNZ
  have aX1 : ∀ k, X1R N ℓ w p α z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aX2 : ∀ k, X2R N ℓ w p α β τ z k ≤ B := fun k => x7h_xlt _ p B hp hpB
  have aBf : ∀ k, BfR N ℓ w p q α z k ≤ B * B + B := fun k =>
    x7h_bfb _ _ q _ (p / q) B rfl (aX1 k) ((aT1 k).trans hwB) hPB
  have aAf : ∀ k, AfR N ℓ w p q α β τ z k ≤ B * B + B := fun k =>
    x7h_afb _ w _ (p / q) B _ rfl (aT2 k) hwB hP0 hPB
  have aBbf : ∀ k, BbfR N ℓ w p q α β τ z k ≤ B * B + B := fun k =>
    x7h_afb _ w _ (p / q) B _ rfl (aT2 k) hwB hP0 hPB
  have hcV := x7h_cV (N1R N ℓ w) (N2R N ℓ w) (twOf p q) cap B V hB64 hBV hN1B hN2B
    (twOf_le p q) hcapB
  exact Sem_side (K := K) (Wb := Wb) (low := low) (n := N) (t1 := 0) (l1 := N / 6)
    (c1 := crR N ℓ) (d1 := e3R N ℓ) (t2 := N / 6) (l2 := N / 6) (c2 := rmR N ℓ) (d2 := e4R N ℓ)
    (TC1 := 8) (TC2 := 8) (RF := 16) (SF := 6) (ZT := 3) (V := V) (Zmax := Zmax) (X1F := 12)
    (CF := 13) (GF := 14) (N1 := N1R N ℓ w) (N2 := N2R N ℓ w) (p := p) (q := q) (gw := w)
    (gm := 1) (P := p / q) (P2m1 := p / q * 2 - 1) (tw := twOf p q) (cap := cap) (PF := 19)
    (pb := 120) (Zf := zf z) (tcf1 := tc1R N ℓ w) (tcf2 := tc2R N ℓ w)
    (X1f := X1R N ℓ w p α z) (X2f := X2R N ℓ w p α β τ z) (Bf := BfR N ℓ w p q α z)
    (Af := AfR N ℓ w p q α β τ z) (Bbf := BbfR N ℓ w p q α β τ z) (E := ER N ℓ w)
    (sα := -(α : ℤ)) (c01 := 0) (c02 := (α : ℤ) * τ + β) (σ := σ)
    (hdis1 := Or.inl d1) (hn11 := d2) (hn12 := d3)
    (hdis2 := Or.inl d4) (hn21 := d5) (hn22 := d6)
    (hdj := d7) (hE := fun k1 k2 j => rfl) (hn0 := hN) (htw := twOf_le p q) (hp := hp)
    (hfr := by decide) (hfr2 := by decide) (hfrK := x7h_KR K hK) (hZf := hZf) (hZ := hZ)
    (htc1 := fun k hk => by
      have := helem_codes (tl := N / 6) (bl := e3R N ℓ) (w := w) (k := k) hk
      exact ⟨by rw [h8]; rfl, (mem_tcodes.mp this.1).1⟩)
    (htc2 := fun k hk => by
      have := helem_codes (tl := N / 6) (bl := e4R N ℓ) (w := w) (k := k) hk
      exact ⟨by rw [h8]; rfl, (mem_tcodes.mp this.1).1⟩)
    (hC0 := h13) (hR0 := h16)
    (hX1 := fun k _ => x7h_x1 _ p _ hp rfl)
    (hBf := fun k _ => x7h_bf _ q _ (p / q) _ rfl)
    (hX2 := fun k _ => x7h_x2 _ p _ hp rfl)
    (hA := fun k _ => x7h_A w _ 1 (p / q) _ q _ rfl (aT2 k) hP0 rfl)
    (hB := fun k _ => x7h_B w _ 1 (p / q) _ _ q _ rfl (aT2 k) hP0 hP2m1 rfl)
    (hKV1 := fun k _ => x7h_kv1 B V p q _ (p / q) _ _ _ _ _ 0 hB64 hBV (aH1 k)
      (x7h_hkmn _ α B (aH1 k) hαB) (x7h_absn α B hαB) (x7h_abs0 B) hpB hqB
      ((aT1 k).trans hwB) hPB (aBf k) hN1B (aX1 k))
    (hKV2 := fun k _ => x7h_kv2 B V p q _ 1 w (p / q) _ _ _ _ _ _ _ _ _ _ hB64 hBV (aH2 k)
      (x7h_hkmn _ α B (aH2 k) hαB) (x7h_absn α B hαB) (x7h_ατ α β B τ hαB hβB hτB) hpB hqB
      ((aT2 k).trans hwB) le_rfl hwB ((Nat.mul_one _).le.trans (aT2 k)) hPB (x7h_P2 _ B hPB)
      (aAf k) (aBbf k) (aX2 k) hN1B hN2B (twOf_le p q))
    (hBN := fun k _ => x7h_bn _ _ _ p q 12 14 B V hB64 hBV (aAf k) (aBbf k) hN1B hpB hqB
      (x7h_c1 B hB64 _ (by norm_num)) (x7h_c1 B hB64 _ (by norm_num)))
    (hcV := hcV) (hN2V := x7h_N2V _ _ B V hB64 hBV hN1B hN2B) (hVW := hVW)
    (hV := x7h_hV (N / 6) (e3R N ℓ) (N / 6) (e4R N ℓ) _ _ N cap 16 6 3 8 8 Zmax 12 13 14
      (p / q) 0 (crR N ℓ) (N / 6) (rmR N ℓ) 19 120 1 B V hB64 hBV h3B h2e3B h3B h2e4B hN1B hN2B
      hNB' (Nat.mul_le_mul hcapB hNB') (x7h_c4 B hB64 _ (by norm_num)) hZle hNZ hPB
      (Nat.zero_le B) h6B (d8.trans hNB') (d9.trans hNB') h6B h6B (d10.trans hNB')
      (d11.trans hNB'))
    (hPFV := hPFV)
    (hP0 := hL 0 (by norm_num)) (hP1 := hL 1 (by norm_num))
    (hP2 := hL 2 (by norm_num)) (hP3 := hL 3 (by norm_num))
    (hP4 := hL 4 (by norm_num)) (hP5 := hL 5 (by norm_num))
    (hP6 := hL 6 (by norm_num)) (hP7 := hL 7 (by norm_num))
    (hP8 := hL 8 (by norm_num)) (hP9 := hL 9 (by norm_num))
    (hP10 := hL 10 (by norm_num)) (hP11 := hL 11 (by norm_num))
    (hP12 := hL 12 (by norm_num)) (hP13 := hL 13 (by norm_num))
    (hP14 := hL 14 (by norm_num))
    (hP15 := (hL 15 (by norm_num)).trans (congrArg Nat.cast (Nat.mul_comm _ _)))
    (hP16 := hL 16 (by norm_num)) (hP17 := hL 17 (by norm_num))
    (hG0 := hG0) (hG1 := hG1) (hG2 := hG2) (hG3 := hG3.trans hP2m1.symm) (hG4 := hG4)
    (hG5 := hG5) (hpb := by norm_num) (h11 := r11) (h12 := r12) (h13 := r13) (h44 := r44)
    (h99 := h99)

end SIDEL

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

section BB
variable (N E ℓ w B V : ℕ)

def bbB : ℕ := 16 ^ N * 1024 * (N + 1) ^ 2 * (E + 1)

theorem bb_X4 : 16 ^ N = (2 ^ N) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem bb_le (x : ℕ) (hB : bbB N E ≤ B)
    (hx : x ≤ (2 ^ N) ^ 4 * 1024 * ((N + 1) * (N + 1)) * (E + 1)) : x ≤ B := by
  refine hx.trans (le_trans (le_of_eq ?_) hB)
  unfold bbB; rw [bb_X4]; ring

theorem bb_one (hB : bbB N E ≤ B) : 1024 ≤ B := by
  refine bb_le N E B _ hB ?_
  have h1 : 1 ≤ (2 ^ N) ^ 4 := Nat.one_le_pow _ _ (Nat.one_le_two_pow)
  calc 1024 = 1 * 1024 * (1 * 1) * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem bb_V (x : ℕ) (hBV : 64 * B ^ 3 ≤ V) (hB1 : 1 ≤ B) (hx : x ≤ 64 * B) : x ≤ V := by
  refine hx.trans (le_trans ?_ hBV)
  have : B ≤ B ^ 3 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
  omega

theorem bb_VB2 (x : ℕ) (hBV : 64 * B ^ 3 ≤ V) (hB1 : 1 ≤ B) (hx : x ≤ 4 * (B * B)) : x ≤ V := by
  refine hx.trans (le_trans ?_ hBV)
  have : B * B ≤ B ^ 3 := by
    calc B * B = B ^ 2 := (sq B).symm
      _ ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
  omega

theorem bb_A1 (hB : bbB N E ≤ B) (hBV : 64 * B ^ 3 ≤ V) :
    2 ^ N * 64 * (N + 1) * (E + 1) ≤ V := by
  have hB1 := bb_one N E B hB
  refine bb_V B V _ hBV (by omega) ?_
  have : 2 ^ N * (N + 1) * (E + 1) ≤ B := by
    refine bb_le N E B _ hB ?_
    have h1 : 2 ^ N ≤ (2 ^ N) ^ 4 := Nat.le_self_pow (by norm_num) _
    calc 2 ^ N * (N + 1) * (E + 1) = 2 ^ N * 1 * ((N + 1) * 1) * (E + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  calc 2 ^ N * 64 * (N + 1) * (E + 1) = 64 * (2 ^ N * (N + 1) * (E + 1)) := by ring
    _ ≤ 64 * B := by omega

theorem bb_4N (hB : bbB N E ≤ B) : 4 ^ N * 64 * (N + 1) ≤ B := by
  refine bb_le N E B _ hB ?_
  have e : 4 ^ N = (2 ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : (2 ^ N) ^ 2 ≤ (2 ^ N) ^ 4 := Nat.pow_le_pow_right (Nat.one_le_two_pow) (by norm_num)
  rw [e]
  calc (2 ^ N) ^ 2 * 64 * (N + 1) = (2 ^ N) ^ 2 * 64 * ((N + 1) * 1) * 1 := by ring
    _ ≤ _ := by gcongr <;> omega

theorem bb_A2 (hB : bbB N E ≤ B) (hBV : 64 * B ^ 3 ≤ V) : 4 ^ N * 1024 * (N + 1) ≤ V := by
  have hB1 := bb_one N E B hB
  refine bb_V B V _ hBV (by omega) ?_
  have := bb_4N N E B hB
  calc 4 ^ N * 1024 * (N + 1) = 16 * (4 ^ N * 64 * (N + 1)) := by ring
    _ ≤ 64 * B := by omega

theorem bb_NE (hB : bbB N E ≤ B) : (N + 1) * (E + 1) ≤ B := by
  refine bb_le N E B _ hB ?_
  have h1 : 1 ≤ (2 ^ N) ^ 4 := Nat.one_le_pow _ _ (Nat.one_le_two_pow)
  calc (N + 1) * (E + 1) = 1 * 1 * ((N + 1) * 1) * (E + 1) := by ring
    _ ≤ _ := by gcongr <;> omega

theorem bb_p (hB : bbB N E ≤ B) : 4 * 2 ^ (N / 3) * (E + 1) ≤ B := by
  refine bb_le N E B _ hB ?_
  have h1 : 2 ^ (N / 3) ≤ (2 ^ N) ^ 4 :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (Nat.le_self_pow (by norm_num) _)
  calc 4 * 2 ^ (N / 3) * (E + 1) = 2 ^ (N / 3) * 4 * (1 * 1) * (E + 1) := by ring
    _ ≤ _ := by gcongr <;> omega

theorem bb_cube (x : ℕ) (hB : bbB N E ≤ B) (hx : x ≤ (2 ^ N) ^ 3) : N * N * 16 * x ≤ B := by
  refine bb_le N E B _ hB ?_
  have h1 : (2 ^ N) ^ 3 ≤ (2 ^ N) ^ 4 := Nat.pow_le_pow_right (Nat.one_le_two_pow) (by norm_num)
  calc N * N * 16 * x ≤ (2 ^ N) ^ 4 * 16 * (N * N) * 1 := by
        rw [mul_one]; nlinarith [Nat.zero_le (N * N)]
    _ ≤ _ := by gcongr <;> omega

theorem bb_sq (x : ℕ) (hB : bbB N E ≤ B) (hx : x ≤ (2 ^ N) ^ 3) : x ≤ B := by
  refine bb_le N E B _ hB ?_
  have h : 1 ≤ 1024 * ((N + 1) * (N + 1)) * (E + 1) := Nat.succ_le_of_lt (by positivity)
  have h4 : (2 ^ N) ^ 3 ≤ (2 ^ N) ^ 4 := Nat.pow_le_pow_right (Nat.one_le_two_pow) (by norm_num)
  calc x ≤ (2 ^ N) ^ 4 * 1 := by rw [mul_one]; omega
    _ ≤ (2 ^ N) ^ 4 * (1024 * ((N + 1) * (N + 1)) * (E + 1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem bb_lmL (hℓ : N / 3 + ℓ ≤ N) : 2 ^ lmL N ℓ * 2 ^ e2L N ℓ ≤ 2 ^ N := by
  rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold lmL e2L; omega)

theorem bb_e3R (hℓ : N / 3 + ℓ ≤ N) : 2 ^ e3R N ℓ * 2 ^ e4R N ℓ ≤ 2 ^ N := by
  rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold e3R e4R rmR; omega)

theorem bb_len (w : ℕ) : (tcodes (N / 6) w).length ≤ 2 ^ N := by
  calc (tcodes (N / 6) w).length ≤ (List.range (3 ^ (N / 6))).length := List.length_filter_le _ _
    _ = 3 ^ (N / 6) := List.length_range
    _ ≤ 4 ^ (N / 6) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * (N / 6)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem bb_rprod (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) :
    2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w ≤ (2 ^ N) ^ 3 := by
  have h1 := bb_e3R N ℓ hℓ
  have h2 : 2 ^ w ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (N / 3).choose w ≤ 2 ^ N :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _))
  calc _ ≤ 2 ^ N * 2 ^ N * 2 ^ N := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = (2 ^ N) ^ 3 := by ring

theorem bb_lprod (hℓ : N / 3 + ℓ ≤ N) : 2 ^ lmL N ℓ * 2 ^ e2L N ℓ ≤ (2 ^ N) ^ 3 :=
  (bb_lmL N ℓ hℓ).trans (Nat.le_self_pow (by norm_num) _)

theorem bb_capL (t : ℕ) (hB : bbB N E ≤ B) (hℓ : N / 3 + ℓ ≤ N) :
    N * N * 16 * (2 ^ lmL N ℓ * 2 ^ e2L N ℓ) / t ≤ B :=
  (Nat.div_le_self _ _).trans (bb_cube N E B _ hB (bb_lprod N ℓ hℓ))

theorem bb_capR (t : ℕ) (hB : bbB N E ≤ B) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) :
    N * N * 16 * (2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w) / t ≤ B :=
  (Nat.div_le_self _ _).trans (bb_cube N E B _ hB (bb_rprod N ℓ w hℓ hw))

theorem bb_V12 (hB : bbB N E ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hw : w ≤ N / 6) :
    3 ^ (N / 6) + N / 6 + E + N / 6 * E + N / 6 + w + 120 ≤ V := by
  have hB1 := bb_one N E B hB
  refine bb_V B V _ hBV (by omega) ?_
  have h3 : 3 ^ (N / 6) ≤ B := bb_sq N E B _ hB (by
    calc 3 ^ (N / 6) ≤ 4 ^ (N / 6) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (N / 6)) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _)
  have hNE := bb_NE N E B hB
  have h6 : N / 6 * E ≤ (N + 1) * (E + 1) := Nat.mul_le_mul (by omega) (by omega)
  have : N + 1 ≤ (N + 1) * (E + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have : E + 1 ≤ (N + 1) * (E + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem bb_V13 (t α β : ℕ) (hB : bbB N E ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hℓ : N / 3 + ℓ ≤ N)
    (hw : w ≤ N / 6) (ht : t ≤ 2 ^ N) (hα : α ≤ B) (hβ : β ≤ B) :
    N * N * 16 + 2 ^ lmL N ℓ * 2 ^ e2L N ℓ + N * N * 16 * (2 ^ lmL N ℓ * 2 ^ e2L N ℓ) +
      2 ^ e3R N ℓ * 2 ^ e4R N ℓ + 2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w +
      2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w +
      N * N * 16 * (2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w) +
      (tcodes (N / 6) w).length * 2 ^ e3R N ℓ + (tcodes (N / 6) w).length * 2 ^ e4R N ℓ * 2 +
      2 ^ e2L N ℓ * 2 + α + β + N + t + 2 ^ lmL N ℓ + 2 ^ e2L N ℓ + 2 ^ e3R N ℓ + 2 ^ e4R N ℓ +
      2 ^ w + (N / 3).choose w + (tcodes (N / 6) w).length + 100 ≤ V := by
  have hB1 := bb_one N E B hB
  refine bb_V B V _ hBV (by omega) ?_
  have X1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have c1 : (2 ^ N) ≤ (2 ^ N) ^ 3 := Nat.le_self_pow (by norm_num) _
  have c2 : (2 ^ N) ^ 2 ≤ (2 ^ N) ^ 3 := Nat.pow_le_pow_right X1 (by norm_num)
  have hl := bb_lmL N ℓ hℓ
  have hr := bb_e3R N ℓ hℓ
  have hrp := bb_rprod N ℓ w hℓ hw
  have hlen := bb_len N w
  have a1 : 1 ≤ 2 ^ lmL N ℓ := Nat.one_le_two_pow
  have a2 : 1 ≤ 2 ^ e2L N ℓ := Nat.one_le_two_pow
  have b1 : 1 ≤ 2 ^ e3R N ℓ := Nat.one_le_two_pow
  have b2 : 1 ≤ 2 ^ e4R N ℓ := Nat.one_le_two_pow
  have p1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hpw : 2 ^ w ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbn : (N / 3).choose w ≤ 2 ^ N :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _))
  generalize 2 ^ lmL N ℓ = A1 at *
  generalize 2 ^ e2L N ℓ = A2 at *
  generalize 2 ^ e3R N ℓ = B1 at *
  generalize 2 ^ e4R N ℓ = B2 at *
  generalize 2 ^ w = PW at *
  generalize (N / 3).choose w = BN at *
  generalize (tcodes (N / 6) w).length = LN at *
  have t1 : N * N * 16 ≤ B := by simpa using bb_cube N E B 1 hB (Nat.one_le_pow _ _ X1)
  have t2 : A1 * A2 ≤ B := bb_sq N E B _ hB (hl.trans c1)
  have t3 : N * N * 16 * (A1 * A2) ≤ B := bb_cube N E B _ hB (hl.trans c1)
  have t4 : B1 * B2 ≤ B := bb_sq N E B _ hB (hr.trans c1)
  have t5' : B1 * B2 * PW ≤ (2 ^ N) ^ 3 := by
    calc B1 * B2 * PW ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hr hpw
      _ = (2 ^ N) ^ 2 := (sq _).symm
      _ ≤ _ := c2
  have t5 : B1 * B2 * PW ≤ B := bb_sq N E B _ hB t5'
  have t6 : B1 * B2 * PW * BN ≤ B := bb_sq N E B _ hB hrp
  have t7 : N * N * 16 * (B1 * B2 * PW * BN) ≤ B := bb_cube N E B _ hB hrp
  have hB1' : B1 ≤ B1 * B2 := Nat.le_mul_of_pos_right _ (by omega)
  have hB2' : B2 ≤ B1 * B2 := Nat.le_mul_of_pos_left _ (by omega)
  have hA1' : A1 ≤ A1 * A2 := Nat.le_mul_of_pos_right _ (by omega)
  have hA2' : A2 ≤ A1 * A2 := Nat.le_mul_of_pos_left _ (by omega)
  have t8 : LN * B1 ≤ B := bb_sq N E B _ hB (by
    calc LN * B1 ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hlen (hB1'.trans hr)
      _ = (2 ^ N) ^ 2 := (sq _).symm
      _ ≤ _ := c2)
  have t9 : LN * B2 ≤ B := bb_sq N E B _ hB (by
    calc LN * B2 ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hlen (hB2'.trans hr)
      _ = (2 ^ N) ^ 2 := (sq _).symm
      _ ≤ _ := c2)
  have t10 : 2 ^ N ≤ B := bb_sq N E B _ hB c1
  have hN : N ≤ N * N * 16 := by nlinarith
  have e9 : LN * B2 * 2 = 2 * (LN * B2) := by ring
  have hX : N * N * 16 + A1 * A2 + N * N * 16 * (A1 * A2) + B1 * B2 + B1 * B2 * PW +
      B1 * B2 * PW * BN + N * N * 16 * (B1 * B2 * PW * BN) + LN * B1 + LN * B2 * 2 + A2 * 2 + α + β +
      N + t + A1 + A2 + B1 + B2 + PW + BN + LN + 100 ≤ 64 * B := by
    clear c1 c2 hrp hl hr
    generalize 2 ^ N = X at *
    linarith
  exact hX

theorem bb_tau (α β : ℕ) (τ : ℤ) (hB : bbB N E ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hα : α ≤ B)
    (hβ : β ≤ B) (hτ : τ.natAbs ≤ E) : |(α : ℤ) * τ| + β ≤ V := by
  have hB1 := bb_one N E B hB
  have hE : E + 1 ≤ B := by have := bb_NE N E B hB; nlinarith
  have h2 : α * τ.natAbs ≤ B * B := Nat.mul_le_mul hα (by omega)
  have h3 : B ≤ B * B := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : α * τ.natAbs + β ≤ V := bb_VB2 B V (α * τ.natAbs + β) hBV (by omega) (by omega)
  rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs]; exact_mod_cast h1

theorem bb_out (A A' n' w' ℓ' : ℕ) (hB : bbB N E ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hA : A ≤ B)
    (hA' : A' ≤ B) (hn' : n' ≤ N) (hw : w' ≤ N) (hℓ : ℓ' ≤ N) :
    A * n' + A' * n' + n' + w' + ℓ' + A + A' + 200 ≤ V := by
  have hB1 := bb_one N E B hB
  have hNB : N + 1 ≤ B := by have := bb_NE N E B hB; nlinarith
  refine bb_VB2 B V _ hBV (by omega) ?_
  have h1 : A * n' ≤ B * B := Nat.mul_le_mul hA (by omega)
  have h2 : A' * n' ≤ B * B := Nat.mul_le_mul hA' (by omega)
  have h3 : 1024 * B ≤ B * B := Nat.mul_le_mul_right _ hB1
  omega

end BB

theorem pM_le {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    hashModulus (padZ z) τ ≤ 4 * 2 ^ (padLen n / 3) * (En z τ + 1) := by
  rw [hashModulus_eq]
  have h1 := Nsum_pos z
  have h2 := Nsum_le z
  have hX : 1 ≤ Nsum (padZ z) * (En z τ + 1) * 2 := by
    have : 1 ≤ Nsum (padZ z) * (En z τ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have h3 := Nat.pow_log_le_self 2 (show Nsum (padZ z) * (En z τ + 1) * 2 ≠ 0 by omega)
  have h4 : Nsum (padZ z) * (En z τ + 1) ≤ 2 ^ (padLen n / 3) * (En z τ + 1) :=
    Nat.mul_le_mul_right _ h2
  rw [pow_succ]
  generalize 2 ^ Nat.log 2 (Nsum (padZ z) * (En z τ + 1) * 2) = A at *
  have : 4 * 2 ^ (padLen n / 3) * (En z τ + 1) = 4 * (2 ^ (padLen n / 3) * (En z τ + 1)) := by ring
  rw [this]
  have : Nsum (padZ z) * (En z τ + 1) * 2 = 2 * (Nsum (padZ z) * (En z τ + 1)) := by ring
  rw [this] at h3
  generalize 2 ^ (padLen n / 3) * (En z τ + 1) = Y at *
  generalize Nsum (padZ z) * (En z τ + 1) = Z at *
  omega

theorem pM_pos {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) : 0 < hashModulus (padZ z) τ := by
  rw [hashModulus_eq]; positivity

theorem qW_dvd {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    hashWindow (padZ z) τ ∣ hashModulus (padZ z) τ ∧ 0 < hashWindow (padZ z) τ := by
  unfold hashWindow
  rw [hashModulus_eq]
  have h1 : Nat.log 2 (Nsum (padZ z)) ≤ Nat.log 2 (Nsum (padZ z) * (En z τ + 1) * 2) + 1 := by
    have := Nat.log_mono_right (b := 2) (show Nsum (padZ z) ≤ Nsum (padZ z) * (En z τ + 1) * 2 by
      have := Nsum_pos z
      nlinarith)
    omega
  rw [Nat.pow_div h1 (by norm_num)]
  exact ⟨Nat.pow_dvd_pow 2 (by omega), by positivity⟩

theorem tw_eq (P : ℕ) (hP : 1 ≤ P) :
    (1 : ℤ) - 1 / (P : ℤ) = ((if P = 1 then 0 else 1 : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge P 2 with h | h
  · have : P = 1 := by omega
    subst this; simp
  · rw [if_neg (by omega)]
    have : (1 : ℤ) / (P : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by norm_num) (by omega)
    rw [this]; simp

theorem tL_le {n : ℕ} (z : Fin n → ℤ) : 2 ^ Nat.log 2 (Nsum (padZ z)) ≤ 2 ^ padLen n :=
  (Nat.pow_log_le_self 2 (by have := Nsum_pos z; omega)).trans
    ((Nsum_le z).trans (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)))

theorem tau_le_En {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) : τ.natAbs ≤ En z τ := by
  unfold En; omega

theorem zf_le_En {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (j : ℕ) : |zf z j| ≤ ((En z τ : ℕ) : ℤ) := by
  have := zf_abs_le z j
  have : ((Dn z : ℕ) : ℤ) ≤ ((En z τ : ℕ) : ℤ) := by unfold En; push_cast; have := abs_nonneg τ; omega
  linarith

theorem hv_abs (t0 tl b0 bl tc bc j : ℕ) : |hv t0 tl b0 bl tc bc j| ≤ 1 := by
  unfold hv; split_ifs
  · exact val_abs_le _ (dig_lt 3 _ _ (by norm_num))
  · exact val_abs_le _ ((dig_lt 2 _ _ (by norm_num)).trans (by norm_num))
  · simp

theorem recF_abs (n : ℕ) (E : ℕ → ℕ → ℕ → ℤ) (ps : List (ℕ × ℕ)) (i : ℕ)
    (hE : ∀ a b j, |E a b j| ≤ 2) : |recF n E ps i| ≤ 2 := by
  unfold recF; split_ifs
  · exact hE _ _ _
  · simp

theorem EL_abs (N ℓ a b j : ℕ) : |EL N ℓ a b j| ≤ 2 := by
  unfold EL; refine (abs_add_le _ _).trans ?_; linarith [hv_abs 0 0 0 (lmL N ℓ) 0 (a % 2 ^ lmL N ℓ) j,
    hv_abs 0 0 (lmL N ℓ) (e2L N ℓ) 0 (b % 2 ^ e2L N ℓ) j]

theorem ER_abs (N ℓ w a b j : ℕ) : |ER N ℓ w a b j| ≤ 2 := by
  unfold ER; refine (abs_add_le _ _).trans ?_
  linarith [hv_abs 0 (N / 6) (crR N ℓ) (e3R N ℓ) (tc1R N ℓ w a) (a % 2 ^ e3R N ℓ) j,
    hv_abs (N / 6) (N / 6) (rmR N ℓ) (e4R N ℓ) (tc2R N ℓ w b) (b % 2 ^ e4R N ℓ) j]

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem fa_card_HS {n t0 tl b0 bl w : ℕ} (hG : HGood n t0 tl b0 bl w) :
    (HS n t0 tl b0 bl w).card = hlen tl bl w := by
  obtain ⟨hnd, hm⟩ := hlist_enum hG
  have : HS n t0 tl b0 bl w = (hlist n t0 tl b0 bl w).toFinset := by
    ext v; rw [List.mem_toFinset, hm]
  rw [this, List.toFinset_card_of_nodup hnd]; simp [hlist]

theorem fa_tcodes_zero (w : ℕ) : tcodes 0 w = [0] := by
  unfold tcodes tnz; simp

theorem fa_cards (N ℓ w : ℕ) (h6 : 6 ∣ N) (hℓ : N / 3 + ℓ ≤ N) :
    (leftHalf1 N ℓ).card = 2 ^ lmL N ℓ ∧ (leftHalf2 N ℓ).card = 2 ^ e2L N ℓ ∧
      (rightHalf1 N ℓ w).card = N1R N ℓ w ∧ (rightHalf2 N ℓ w).card = N2R N ℓ w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [leftHalf1_eq, fa_card_HS (good_left1 N ℓ hℓ)]
    simp [hlen, fa_tcodes_zero, lmL, leftMid]
  · rw [leftHalf2_eq N ℓ (by unfold leftMid; omega), fa_card_HS (good_left2 N ℓ hℓ)]
    simp [hlen, fa_tcodes_zero, e2L, leftMid]
  · rw [rightHalf1_eq N ℓ w (by unfold rightMid; omega), fa_card_HS (good_right1 N ℓ w hℓ)]
    have : rightMid N ℓ - (N / 3 + ℓ) = e3R N ℓ := by unfold rightMid e3R; omega
    rw [this]; rfl
  · rw [rightHalf2_eq N ℓ w (by unfold rightMid; omega), fa_card_HS (good_right2 N ℓ w hℓ)]
    have h1 : N / 3 - N / 6 = N / 6 := by omega
    have h2 : N - rightMid N ℓ = e4R N ℓ := by unfold rightMid e4R rmR; omega
    rw [h1, h2]; rfl

theorem fa_capL (N ℓ M : ℕ) (hℓ : N / 3 + ℓ ≤ N) :
    N * N * 16 * (2 ^ lmL N ℓ * 2 ^ e2L N ℓ) / 2 ^ Nat.log 2 M = capLeft N ℓ M := by
  unfold capLeft
  rw [← pow_add, lm_e2']
  congr 1; ring
where lm_e2' : lmL N ℓ + e2L N ℓ = N / 3 + ℓ := by unfold lmL e2L; omega

theorem fa_capR (N ℓ w M : ℕ) (hℓ : N / 3 + ℓ ≤ N) :
    N * N * 16 * (2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w) / 2 ^ Nat.log 2 M =
      capRight N ℓ w M := by
  unfold capRight
  have : e3R N ℓ + e4R N ℓ = N - N / 3 - ℓ := by unfold e3R e4R rmR; omega
  rw [← pow_add, this]
  congr 1; ring

theorem fa_wordLen_le (x : ℤ) (m : ℕ) (h : x.natAbs < 2 ^ m) : wordLen x ≤ m + 1 := by
  unfold wordLen
  have := Nat.size_le.mpr h
  omega

theorem fa_natAbs_lt (x : ℤ) : x.natAbs + 1 ≤ 2 ^ wordLen x := by
  unfold wordLen
  have := Nat.lt_size_self x.natAbs
  rw [pow_succ]; omega

theorem fa_sum_lt (ws : List ℤ) : (ws.map Int.natAbs).sum + 1 ≤ 2 ^ wordsLen ws := by
  induction ws with
  | nil => simp [wordsLen]
  | cons x ws ih =>
    simp only [List.map_cons, List.sum_cons, wordsLen] at ih ⊢
    rw [pow_add]
    have hx := fa_natAbs_lt x
    have h3 := Nat.mul_le_mul hx ih
    have h2 : x.natAbs + (ws.map Int.natAbs).sum + 1 ≤
        (x.natAbs + 1) * ((ws.map Int.natAbs).sum + 1) := by
      calc _ ≤ x.natAbs * (ws.map Int.natAbs).sum + (x.natAbs + (ws.map Int.natAbs).sum + 1) :=
            Nat.le_add_left _ _
        _ = _ := by ring
    omega

theorem fa_En_bits {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) : En z τ + 1 ≤ 2 ^ instanceBits z τ := by
  have h := fa_sum_lt (instanceWords z τ)
  unfold instanceBits
  refine le_trans ?_ h
  have e : Dn z = ∑ i : Fin n, (z i).natAbs := by
    unfold Dn
    rw [← Fin.sum_univ_eq_sum_range (fun j => (zf z j).natAbs)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [zf]
  have e2 : ((List.ofFn z).map Int.natAbs).sum = ∑ i : Fin n, (z i).natAbs := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  simp only [instanceWords, List.map_cons, List.sum_cons, e2]
  unfold En; rw [e]; omega

theorem fa_mem_le {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) (x : ℤ)
    (hx : x ∈ attWords z τ w α β) : x.natAbs ≤ n + En z τ + w + α + β := by
  simp only [attWords, instanceWords, List.cons_append, List.mem_cons, List.mem_append,
    List.mem_ofFn, List.mem_singleton] at hx
  have hz : ∀ i : Fin n, (z i).natAbs ≤ En z τ := fun i => by
    have := zf_le_En z τ i.val
    simp only [zf, i.isLt, dite_true] at this
    have : ((z i).natAbs : ℤ) ≤ (En z τ : ℤ) := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast this
  have hτ := tau_le_En z τ
  rcases hx with rfl | rfl | ⟨i, rfl⟩ | (rfl | rfl | rfl | h)
  · simp; omega
  · omega
  · have := hz i; omega
  · simp; omega
  · simp; omega
  · simp
  · simp at h

theorem fa_initMem_le {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) (k : ℕ) :
    (initMem (attWords z τ w α β) k).natAbs ≤ 2 * n + En z τ + w + α + β + 5 := by
  cases k with
  | zero => simp [initMem, attWords, instanceWords]; omega
  | succ k =>
    simp only [initMem]
    rcases Nat.lt_or_ge k (attWords z τ w α β).length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      have := fa_mem_le z τ w α β _ (List.getElem_mem h)
      omega
    · rw [List.getD_eq_default _ _ h]; simp

theorem fa_len {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) :
    (attWords z τ w α β).length = n + 5 := by
  simp [attWords, instanceWords] <;> omega

theorem fa_wordsLen {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) :
    wordsLen (attWords z τ w α β) = instanceBits z τ + wordLen w + wordLen α + wordLen β := by
  simp [attWords, wordsLen, instanceBits, List.map_append, List.sum_append]; ring

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem fc_sq (N : ℕ) : N * N ≤ 4 ^ N := by
  have h : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  calc N * N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul h h
    _ = 4 ^ N := by rw [← mul_pow]; norm_num

theorem fc_cube (N : ℕ) : N * N * N ≤ 4 ^ N := by
  rcases Nat.lt_or_ge N 2 with h | h
  · interval_cases N <;> norm_num
  induction N, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    have : (m + 1) * (m + 1) * (m + 1) ≤ m * m * m * 4 := by
      have h1 : 2 * (m + 1) ≤ 3 * m := by omega
      have h3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
      have e1 : 2 * (m + 1) * (2 * (m + 1)) * (2 * (m + 1)) = 8 * ((m + 1) * (m + 1) * (m + 1)) := by ring
      have e2 : 3 * m * (3 * m) * (3 * m) = 27 * (m * m * m) := by ring
      have e3 : m * m * m * 4 = 4 * (m * m * m) := by ring
      rw [e1, e2] at h3; rw [e3]
      generalize (m + 1) * (m + 1) * (m + 1) = X at *; generalize m * m * m = Y at *
      omega
    omega

theorem fc_rprod (N ℓ w : ℕ) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) :
    2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w ≤ 4 ^ N := by
  have h3 : (N / 3).choose w ≤ 2 ^ (N / 3) := Nat.choose_le_two_pow _ _
  calc _ ≤ 2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * 2 ^ (N / 3) := Nat.mul_le_mul_left _ h3
    _ = 2 ^ (e3R N ℓ + e4R N ℓ + w + N / 3) := by rw [pow_add, pow_add, pow_add]
    _ ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by unfold e3R e4R rmR; omega)
    _ = 4 ^ N := by rw [pow_mul]; norm_num

theorem fc_capL (N ℓ t : ℕ) (hℓ : N / 3 + ℓ ≤ N) :
    N * N * 16 * (2 ^ lmL N ℓ * 2 ^ e2L N ℓ) / t ≤ 16 * (N * N * 4 ^ N) := by
  refine (Nat.div_le_self _ _).trans ?_
  have h := bb_lmL N ℓ hℓ
  have h2 : 2 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by norm_num) _
  calc N * N * 16 * (2 ^ lmL N ℓ * 2 ^ e2L N ℓ) ≤ N * N * 16 * 4 ^ N :=
        Nat.mul_le_mul_left _ (h.trans h2)
    _ = _ := by ring

theorem fc_capR (N ℓ w t : ℕ) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) :
    N * N * 16 * (2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w) / t ≤
      16 * (N * N * 4 ^ N) := by
  refine (Nat.div_le_self _ _).trans ?_
  calc _ ≤ N * N * 16 * 4 ^ N := Nat.mul_le_mul_left _ (fc_rprod N ℓ w hℓ hw)
    _ = _ := by ring

def fS (N ℓ w M : ℕ) : ℕ := 2 ^ (N / 3) + 2 ^ lmL N ℓ + 2 ^ e2L N ℓ + N1R N ℓ w + N2R N ℓ w +
  capLeft N ℓ M + capRight N ℓ w M

theorem fc_S (N ℓ w M : ℕ) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) :
    1 ≤ fS N ℓ w M ∧ fS N ℓ w M ≤ 64 * 16 ^ N := by
  have hL := fc_capL N ℓ (2 ^ Nat.log 2 M) hℓ
  have hR := fc_capR N ℓ w (2 ^ Nat.log 2 M) hℓ hw
  rw [fa_capL N ℓ M hℓ] at hL
  rw [fa_capR N ℓ w M hℓ] at hR
  have h16 : 4 ^ N * 4 ^ N = 16 ^ N := by rw [← mul_pow]; norm_num
  have hsq := fc_sq N
  have hNN : N * N * 4 ^ N ≤ 16 ^ N := by rw [← h16]; exact Nat.mul_le_mul_right _ hsq
  have p1 : 2 ^ N ≤ 16 ^ N := Nat.pow_le_pow_left (by norm_num) _
  have p0 : 2 ^ (N / 3) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
  have pl := bb_lmL N ℓ hℓ
  have hl1 : 2 ^ lmL N ℓ ≤ 2 ^ N := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) pl
  have hl2 : 2 ^ e2L N ℓ ≤ 2 ^ N := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) pl
  have pr := bb_e3R N ℓ hℓ
  have hr1 : 2 ^ e3R N ℓ ≤ 2 ^ N := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) pr
  have hr2 : 2 ^ e4R N ℓ ≤ 2 ^ N := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) pr
  have hlen := bb_len N w
  have n1 : N1R N ℓ w ≤ 16 ^ N := by
    unfold N1R; rw [← h16]
    exact Nat.mul_le_mul (hlen.trans (Nat.pow_le_pow_left (by norm_num) _))
      (hr1.trans (Nat.pow_le_pow_left (by norm_num) _))
  have n2 : N2R N ℓ w ≤ 16 ^ N := by
    unfold N2R; rw [← h16]
    exact Nat.mul_le_mul (hlen.trans (Nat.pow_le_pow_left (by norm_num) _))
      (hr2.trans (Nat.pow_le_pow_left (by norm_num) _))
  have h1 : 1 ≤ 2 ^ (N / 3) := Nat.one_le_two_pow
  unfold fS
  generalize N * N * 4 ^ N = Z at *
  generalize N1R N ℓ w = R1 at *
  generalize N2R N ℓ w = R2 at *
  generalize 2 ^ (N / 3) = P0 at *
  generalize 2 ^ lmL N ℓ = P1 at *
  generalize 2 ^ e2L N ℓ = P2 at *
  generalize 2 ^ N = P3 at *
  generalize 16 ^ N = P4 at *
  constructor
  · omega
  · omega

theorem fc_nE (N A A' cL cR n : ℕ) (hN : N ≤ n + 5) (hA : A * N ≤ cL * N) (hA' : A' * N ≤ cR * N)
    (hcL : cL ≤ 16 * (N * N * 4 ^ N)) (hcR : cR ≤ 16 * (N * N * 4 ^ N)) :
    10 + (N + 6 + (A + A') * N) < 16 ^ (n + 5 + 16) := by
  have h16 : 4 ^ N * 4 ^ N = 16 ^ N := by rw [← mul_pow]; norm_num
  have hc := fc_cube N
  have e1 : (A + A') * N ≤ 32 * (N * N * N * 4 ^ N) := by
    have : (A + A') * N = A * N + A' * N := by ring
    rw [this]
    have h1 : cL * N ≤ 16 * (N * N * 4 ^ N) * N := Nat.mul_le_mul_right _ hcL
    have h2 : cR * N ≤ 16 * (N * N * 4 ^ N) * N := Nat.mul_le_mul_right _ hcR
    have e : 16 * (N * N * 4 ^ N) * N = 16 * (N * N * N * 4 ^ N) := by ring
    linarith
  have e2 : N * N * N * 4 ^ N ≤ 16 ^ N := by rw [← h16]; exact Nat.mul_le_mul_right _ hc
  have e4 : 16 ^ N ≤ 16 ^ (n + 5) := Nat.pow_le_pow_right (by norm_num) hN
  have hN16 : N + 16 ≤ 16 ^ (n + 5) := by
    have h1 := (Nat.lt_pow_self (show 1 < 16 by norm_num) : n < 16 ^ n)
    have h2 : 16 ^ (n + 5) = 16 ^ n * 1048576 := by rw [pow_add]; norm_num
    rw [h2]; omega
  have e5 : 16 ^ (n + 5 + 16) = 16 ^ (n + 5) * 16 ^ 16 := by rw [pow_add]
  rw [e5, show (16 : ℕ) ^ 16 = 18446744073709551616 by norm_num]
  generalize (A + A') * N = P at *
  generalize N * N * N * 4 ^ N = Q at *
  generalize 16 ^ (n + 5) = X at *
  generalize 16 ^ N = Y at *
  omega

set_option maxHeartbeats 400000 in
theorem fc_coef (X Y3 a1 a2 b1 b2 mL mR pt N Wb s m : ℕ) (hX : X ≤ s) (hY : Y3 ≤ s)
    (ha1 : a1 ≤ s) (ha2 : a2 ≤ s) (hb1 : b1 ≤ s) (hb2 : b2 ≤ s) (hmL : mL ≤ s) (hmR : mR ≤ s)
    (hpt : pt ≤ 7 * (N + 2 * (s * N)) + 200) (hN : N ≤ 6 * m) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    11 + ((X + 1) * (18 * N + 40) + 40 * (N + 1) + 8 * Wb + 200) + (40 * N + 200) +
      ((Y3 + 1) * (18 * (N / 6) + 40) + 300) + 2 + ((a1 + 3 * a2 + mL + 4) * (108 * N + 250) + 200) +
      ((b1 + 3 * b2 + mR + 4) * (108 * N + 250) + 200) + pt ≤
      40000 * (m ^ 2 * (Wb + 1) * s) := by
  have hms : m * s ≤ m * (Wb + 1) * s := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hY1 : m * (Wb + 1) * s ≤ m ^ 2 * (Wb + 1) * s :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) m))
  have hWs : Wb ≤ m * (Wb + 1) * s := by
    calc Wb ≤ 1 * (Wb + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) hs
  have hm1 : m ≤ m * s := Nat.le_mul_of_pos_right _ (by omega)
  have t1 : (X + 1) * (18 * N + 40) ≤ (2 * s) * (148 * m) := Nat.mul_le_mul (by omega) (by omega)
  have t2 : (Y3 + 1) * (18 * (N / 6) + 40) ≤ (2 * s) * (58 * m) := Nat.mul_le_mul (by omega) (by omega)
  have t3 : (a1 + 3 * a2 + mL + 4) * (108 * N + 250) ≤ (9 * s) * (898 * m) :=
    Nat.mul_le_mul (by omega) (by omega)
  have t4 : (b1 + 3 * b2 + mR + 4) * (108 * N + 250) ≤ (9 * s) * (898 * m) :=
    Nat.mul_le_mul (by omega) (by omega)
  have t5 : s * N ≤ s * (6 * m) := Nat.mul_le_mul_left _ hN
  have e1 : (2 * s) * (148 * m) = 296 * (m * s) := by ring
  have e2 : (2 * s) * (58 * m) = 116 * (m * s) := by ring
  have e3 : (9 * s) * (898 * m) = 8082 * (m * s) := by ring
  have e5 : s * (6 * m) = 6 * (m * s) := by ring
  have e6 : 40000 * (m ^ 2 * (Wb + 1) * s) = 40000 * (m ^ 2 * (Wb + 1) * s) := rfl
  clear hX hY ha1 ha2 hb1 hb2 hmL hmR e6
  rw [e1] at t1; rw [e2] at t2; rw [e3] at t3 t4; rw [e5] at t5
  have hNm : N ≤ 6 * (m * s) := hN.trans (by omega)
  have hlast : m ^ 2 * (Wb + 1) * s = m ^ 2 * (Wb + 1) * s := rfl
  linarith

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def P15S : Stm := .seq (.ops [.set 0 0]) (.seq (sideS 100 7 7 9 10 11 15 6 3 1)
  (sideS 120 8 8 12 13 14 16 6 3 1))

def frP15 : List ℕ := [1, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19]

section P15
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
theorem Sem_P15 (N ℓ w p q α β capL capR Zmax B V : ℕ) (τ : ℤ) (z : Fin N → ℤ) (σ : St)
    (hN : 0 < N) (h6 : 6 ∣ N) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) (hq : 0 < q) (hqp : q ∣ p)
    (hp : 0 < p) (hα : α < p) (hβ : β < p) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hG0 : σ 19 0 = p) (hG1 : σ 19 1 = q) (hG2 : σ 19 2 = ((p / q : ℕ) : ℤ))
    (hG3 : σ 19 3 = ((p / q : ℕ) : ℤ) * 2 - 1) (hG4 : σ 19 4 = twOf p q) (hG5 : σ 19 5 = N)
    (hLl : ∀ k < 18, σ 19 (100 + k) = ([((2 ^ lmL N ℓ : ℕ) : ℤ), 0, 0, 0, (lmL N ℓ : ℤ), α, 0,
      ((2 ^ lmL N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ : ℕ) : ℤ), 0, 0, (lmL N ℓ : ℤ), (e2L N ℓ : ℤ), β,
      ((2 ^ e2L N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ * 2 : ℕ) : ℤ), 0, capL] : List ℤ).getD k 0)
    (hLr : ∀ k < 18, σ 19 (120 + k) = ([((2 ^ e3R N ℓ : ℕ) : ℤ), 0, ((N / 6 : ℕ) : ℤ),
      (crR N ℓ : ℤ), (e3R N ℓ : ℤ), -(α : ℤ), 0, ((N1R N ℓ w : ℕ) : ℤ), ((2 ^ e4R N ℓ : ℕ) : ℤ),
      ((N / 6 : ℕ) : ℤ), ((N / 6 : ℕ) : ℤ), (rmR N ℓ : ℤ), (e4R N ℓ : ℤ), (α : ℤ) * τ + β,
      ((N2R N ℓ w : ℕ) : ℤ), ((N2R N ℓ w * 2 : ℕ) : ℤ), (w : ℤ), capR] : List ℤ).getD k 0)
    (hZf : ∀ j, σ 3 j = zf z j) (hZ : ∀ j, |zf z j| ≤ Zmax) (hτ : |τ| ≤ Zmax)
    (h7 : σ 7 0 = 0) (h8 : ∀ i, σ 8 i = (tcodes (N / 6) w).getD i 0)
    (h10 : ∀ i, σ 10 i = 0) (h13 : ∀ i, σ 13 i = 0) (h15 : ∀ i, σ 15 i = 0)
    (h16 : ∀ i, σ 16 i = 0)
    (hNB : 4 ^ N * 64 * (N + 1) ≤ B) (hZB : (N + 1) * (Zmax + 1) ≤ B) (hpB : p ≤ B)
    (hcLB : capL ≤ B) (hcRB : capR ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low P15S σ (fun y =>
      (y 1 0 = if capR < scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q) (BfR N ℓ w p q α z)
          (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z) then 1 else
        if capL < scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) (BfL N ℓ p q α z)
          (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z) then 1 else 0) ∧
      (scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) (BfL N ℓ p q α z)
          (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z) ≤ capL →
        (∀ i, y 15 i = recF N (EL N ℓ) (psL N ℓ p q α β z) i) ∧
        y 19 118 = (psL N ℓ p q α β z).length) ∧
      (scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q) (BfR N ℓ w p q α z)
          (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z) ≤ capR →
        (∀ i, y 16 i = recF N (ER N ℓ w) (psR N ℓ w p q α β τ z) i) ∧
        y 19 138 = (psR N ℓ w p q α β τ z).length) ∧
      RegK y ∧ y 1 99 = 19 ∧ (∀ i, i ≠ 118 → i ≠ 138 → y 19 i = σ 19 i) ∧
      (∀ t i, t ∉ frP15 → y t i = σ t i))
      (U K Wb + (sideCost K Wb N (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ)
        (twOf p q) (BfL N ℓ p q α z) (AfL N ℓ p q α β z) (BbfL N ℓ p q α β z)) capL +
        sideCost K Wb N (N1R N ℓ w) (N2R N ℓ w) (scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q)
        (BfR N ℓ w p q α z) (AfR N ℓ w p q α β τ z) (BbfR N ℓ w p q α β τ z)) capR)) := by
  obtain ⟨r11, r12, r13, r44⟩ := hR
  have hx : ∀ t i, ¬ (t = 1 ∧ i = 0) → runOps low [.set 0 0] σ t i = σ t i := fun t i h => by
    simp only [runOps, Op.sem, vupd_apply, List.foldl]; rw [if_neg h]
  have hx0 : runOps low [.set 0 0] σ 1 0 = 0 := by simp [runOps, Op.sem, vupd_apply]
  have h4N : 2 ^ N * 64 * (N + 1) ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by norm_num) N))) hNB
  refine Sem.seq' (Sem_opsI [.set 0 0] σ (fun y => y = runOps low [.set 0 0] σ) (1 * U K Wb)
    (by simp [Op.regs]) ⟨by simp [Op.ok]; exact le_trans (by simp [wordLen]) (show wordLen (0 : ℤ) ≤ Wb from
      le_trans (wordLen_le_of_abs_le (by simp)) hVW), trivial⟩ rfl (by simp)) ?_ |>.cost_mono
    (by rw [one_mul])
  rintro x0 rfl
  have hR0 : RegK (runOps low [.set 0 0] σ) := ⟨by rw [hx 1 11 (by omega), r11],
    by rw [hx 1 12 (by omega), r12], by rw [hx 1 13 (by omega), r13], by rw [hx 1 44 (by omega), r44]⟩
  have hf : ∀ t i, t ≠ 1 → runOps low [.set 0 0] σ t i = σ t i := fun t i ht => hx t i (by omega)
  refine Sem.seq' (Sem_sideL (K := K) (Wb := Wb) (low := low) N ℓ p q α β capL Zmax B V z _ hN hℓ
    hq hqp hp hα hβ hK hVW hR0 (by rw [hx 1 99 (by omega), h99]) (by rw [hf 19 0 (by omega), hG0])
    (by rw [hf 19 1 (by omega), hG1]) (by rw [hf 19 2 (by omega), hG2])
    (by rw [hf 19 3 (by omega), hG3]) (by rw [hf 19 4 (by omega), hG4])
    (by rw [hf 19 5 (by omega), hG5]) (fun k hk => by rw [hf 19 _ (by omega), hLl k hk])
    (fun j => by rw [hf 3 j (by omega), hZf]) hZ (by rw [hf 7 0 (by omega), h7])
    (fun i => by rw [hf 10 i (by omega), h10]) (fun i => by rw [hf 15 i (by omega), h15])
    h4N hZB hpB hcLB hBV (fun i => by rw [hf 19 i (by omega)]; exact hPFV i)) ?_
  rintro x1 ⟨y0, yL, yfr, yPF, yPFb, yreg⟩
  have hR1 : RegK x1 := ⟨by rw [yreg 11 (by simp), hx 1 11 (by omega), r11],
    by rw [yreg 12 (by simp), hx 1 12 (by omega), r12], by rw [yreg 13 (by simp), hx 1 13 (by omega), r13],
    by rw [yreg 44 (by simp), hx 1 44 (by omega), r44]⟩
  have g19 : ∀ i, i ≠ 118 → x1 19 i = σ 19 i := fun i hi => by rw [yPF i hi, hf 19 i (by omega)]
  have gf : ∀ t i, t ≠ 1 → t ≠ 9 → t ≠ 10 → t ≠ 11 → t ≠ 15 → t ≠ 6 → t ≠ 19 → x1 t i = σ t i :=
    fun t i h1 h2 h3 h4 h5 h6 h7 => by rw [yfr t i h1 h2 h3 h4 h5 h6 h7, hf t i h1]
  refine Sem.post_mono (Sem_sideR (K := K) (Wb := Wb) (low := low) N ℓ w p q α β capR Zmax B V τ z
    x1 hN h6 hℓ hw hq hqp hp hα hβ hK hVW hR1 (by rw [yreg 99 (by simp), hx 1 99 (by omega), h99])
    (by rw [g19 0 (by omega), hG0]) (by rw [g19 1 (by omega), hG1]) (by rw [g19 2 (by omega), hG2])
    (by rw [g19 3 (by omega), hG3]) (by rw [g19 4 (by omega), hG4]) (by rw [g19 5 (by omega), hG5])
    (fun k hk => by rw [g19 _ (by omega), hLr k hk])
    (fun j => by rw [gf 3 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hZf])
    hZ hτ
    (fun i => by rw [gf 8 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h8])
    (fun i => by rw [gf 13 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h13])
    (fun i => by rw [gf 16 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h16])
    hNB hZB hpB hcRB hBV (fun i => by
      by_cases hi : i = 118
      · subst hi; exact yPFb
      · rw [g19 i hi]; exact hPFV i)) ?_
  rintro y ⟨z0, zR, zfr, zPF, -, zreg⟩
  refine ⟨by rw [z0, y0, hx0], fun h => ⟨fun i => ?_, ?_⟩, zR, ⟨?_, ?_, ?_, ?_⟩,
    by rw [zreg 99 (by simp), yreg 99 (by simp), hx 1 99 (by omega), h99],
    fun i h1 h2 => by rw [zPF i h2, g19 i h1], fun t i ht => ?_⟩
  · rw [zfr 15 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact (yL h).1 i
  · rw [zPF 118 (by omega)]; exact (yL h).2
  · rw [zreg 11 (by simp), yreg 11 (by simp), hx 1 11 (by omega), r11]
  · rw [zreg 12 (by simp), yreg 12 (by simp), hx 1 12 (by omega), r12]
  · rw [zreg 13 (by simp), yreg 13 (by simp), hx 1 13 (by omega), r13]
  · rw [zreg 44 (by simp), yreg 44 (by simp), hx 1 44 (by omega), r44]
  · simp only [frP15, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    rw [zfr t i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      gf t i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]

end P15

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def SLg (N ℓ p q α β : ℕ) (Z : Fin N → ℤ) : ℕ :=
  scntS (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (twOf p q) (BfL N ℓ p q α Z) (AfL N ℓ p q α β Z) (BbfL N ℓ p q α β Z)

def SRg (N ℓ w p q α β : ℕ) (τ : ℤ) (Z : Fin N → ℤ) : ℕ :=
  scntS (N1R N ℓ w) (N2R N ℓ w) (twOf p q) (BfR N ℓ w p q α Z) (AfR N ℓ w p q α β τ Z)
    (BbfR N ℓ w p q α β τ Z)

section TAIL
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem_tail (N ℓ w p q α β capL capR Zmax B V : ℕ) (τ : ℤ) (Z : Fin N → ℤ) (σ : St)
    (hN : 0 < N) (h6 : 6 ∣ N) (hℓ : N / 3 + ℓ ≤ N) (hw : w ≤ N / 6) (hq : 0 < q) (hqp : q ∣ p)
    (hp : 0 < p) (hα : α < p) (hβ : β < p) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hR : RegK σ) (h99 : σ 1 99 = 19)
    (hG0 : σ 19 0 = p) (hG1 : σ 19 1 = q) (hG2 : σ 19 2 = ((p / q : ℕ) : ℤ))
    (hG3 : σ 19 3 = ((p / q : ℕ) : ℤ) * 2 - 1) (hG4 : σ 19 4 = twOf p q) (hG5 : σ 19 5 = N)
    (hG7 : σ 19 7 = w) (hG10 : σ 19 10 = τ) (hG12 : σ 19 12 = ℓ)
    (hLl : ∀ k < 18, σ 19 (100 + k) = ([((2 ^ lmL N ℓ : ℕ) : ℤ), 0, 0, 0, (lmL N ℓ : ℤ), α, 0,
      ((2 ^ lmL N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ : ℕ) : ℤ), 0, 0, (lmL N ℓ : ℤ), (e2L N ℓ : ℤ), β,
      ((2 ^ e2L N ℓ : ℕ) : ℤ), ((2 ^ e2L N ℓ * 2 : ℕ) : ℤ), 0, capL] : List ℤ).getD k 0)
    (hLr : ∀ k < 18, σ 19 (120 + k) = ([((2 ^ e3R N ℓ : ℕ) : ℤ), 0, ((N / 6 : ℕ) : ℤ),
      (crR N ℓ : ℤ), (e3R N ℓ : ℤ), -(α : ℤ), 0, ((N1R N ℓ w : ℕ) : ℤ), ((2 ^ e4R N ℓ : ℕ) : ℤ),
      ((N / 6 : ℕ) : ℤ), ((N / 6 : ℕ) : ℤ), (rmR N ℓ : ℤ), (e4R N ℓ : ℤ), (α : ℤ) * τ + β,
      ((N2R N ℓ w : ℕ) : ℤ), ((N2R N ℓ w * 2 : ℕ) : ℤ), (w : ℤ), capR] : List ℤ).getD k 0)
    (hZf : ∀ j, σ 3 j = zf Z j) (hZ : ∀ j, |zf Z j| ≤ Zmax) (hτ : |τ| ≤ Zmax)
    (h7 : σ 7 0 = 0) (h8 : ∀ i, σ 8 i = (tcodes (N / 6) w).getD i 0)
    (h10 : ∀ i, σ 10 i = 0) (h13 : ∀ i, σ 13 i = 0) (h15 : ∀ i, σ 15 i = 0)
    (h16 : ∀ i, σ 16 i = 0) (h17 : ∀ i, σ 17 i = 0)
    (hB : bbB N Zmax ≤ B) (hpB : p ≤ B) (hcLB : capL ≤ B) (hcRB : capR ≤ B)
    (hBV : 64 * B ^ 3 ≤ V) (hPFV : ∀ i, |σ 19 i| ≤ V) :
    Sem K Wb low (.seq P15S P16S) σ
      (FinSt (if capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z then 0 else
          N + 6 + ((psL N ℓ p q α β Z).length + (psR N ℓ w p q α β τ Z).length) * N) 17 Wb
        (if capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z then abortWords else
          matchWords Z τ w ℓ (vecsOf N (EL N ℓ) (psL N ℓ p q α β Z))
            (vecsOf N (ER N ℓ w) (psR N ℓ w p q α β τ Z))))
      ((U K Wb + (sideCost K Wb N (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (SLg N ℓ p q α β Z) capL +
        sideCost K Wb N (N1R N ℓ w) (N2R N ℓ w) (SRg N ℓ w p q α β τ Z) capR)) +
        (U K Wb + (if capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z then
          ((9 : ℕ) : ℝ) * U K Wb else
          ((7 * (N + (psL N ℓ p q α β Z).length * N + (psR N ℓ w p q α β τ Z).length * N) + 200 : ℕ) : ℝ)
            * U K Wb))) := by
  have hU := U_nonneg (K := K) Wb
  have hB1 := bb_one N Zmax B hB
  have hBV' : B ≤ V := bb_V B V B hBV (by omega) (by omega)
  have hV1 : 1024 ≤ V := by omega
  have hZB := bb_NE N Zmax B hB
  have hZmB : Zmax ≤ B := by nlinarith
  have hZV : (Zmax : ℤ) ≤ V := by exact_mod_cast hZmB.trans hBV'
  obtain ⟨gL1, -, gL3⟩ := left_glue_proved N ℓ p q α β Z hN h6 hℓ hq hqp hα hβ
  obtain ⟨gR1, -, gR3⟩ := right_glue_G2 N ℓ w p q α β τ Z hN h6 hℓ hw hq hqp hα hβ
  refine Sem.seq' (Sem_P15 (K := K) (Wb := Wb) (low := low) N ℓ w p q α β capL capR Zmax B V τ Z σ
    hN h6 hℓ hw hq hqp hp hα hβ hK hVW hR h99 hG0 hG1 hG2 hG3 hG4 hG5 hLl hLr hZf hZ hτ h7 h8
    h10 h13 h15 h16 (bb_4N N Zmax B hB) hZB hpB hcLB hcRB hBV hPFV) ?_
  rintro y ⟨y0, yL, yR, yreg, y99, yPF, yfr⟩
  change y 1 0 = (if capR < SRg N ℓ w p q α β τ Z then 1 else
    if capL < SLg N ℓ p q α β Z then 1 else 0) at y0
  have y17 : ∀ i, y 17 i = 0 := fun i => by rw [yfr 17 i (by simp [frP15]), h17]
  refine ⟨by norm_num, ?_, fun hpos => ?_, fun hneg => ?_⟩
  · refine wlV hVW ?_
    rw [y0]; split_ifs <;> simp <;> omega
  · have hab : capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z := by
      by_contra hc
      rw [not_or] at hc
      rw [y0, if_neg hc.1, if_neg hc.2] at hpos
      exact lt_irrefl _ hpos
    rw [if_pos hab, if_pos hab, if_pos hab]
    refine Sem.mono _ _ _ _ _ _ (Sem_abort (K := K) (Wb := Wb) (low := low) V y (by omega) hVW
      (by omega)) ?_ ?_
    · rintro x ⟨x98, x99, x0, x1, xj⟩
      refine ⟨by rw [x98]; norm_num, x99, by rw [x0]; norm_num, by rw [x0]; norm_num,
        fun i hi => wlV hVW ?_, ?_⟩
      · rcases Nat.lt_or_ge i 2 with h | h
        · interval_cases i
          · rw [x0]; simp; omega
          · rw [x1]; simp; omega
        · rw [xj i h, y17]; simp
      · rw [x0]; simp [abortWords, x1]
    · linarith
  · have hnab : ¬ (capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z) := by
      intro hab
      by_cases h' : capR < SRg N ℓ w p q α β τ Z
      · rw [y0, if_pos h'] at hneg; norm_num at hneg
      · have h2 := hab.resolve_left h'
        rw [y0, if_neg h', if_pos h2] at hneg; norm_num at hneg
    rw [if_neg hnab, if_neg hnab, if_neg hnab]
    rw [not_or, not_lt, not_lt] at hnab
    obtain ⟨hRc, hLc⟩ := hnab
    obtain ⟨yL15, yL118⟩ := yL hLc
    obtain ⟨yR16, yR138⟩ := yR hRc
    have hA : (psL N ℓ p q α β Z).length ≤ B := (gL3.trans_eq gL1.symm).trans (hLc.trans hcLB)
    have hA' : (psR N ℓ w p q α β τ Z).length ≤ B :=
      (gR3.trans_eq gR1.symm).trans (hRc.trans hcRB)
    have hPF' : ∀ i, |y 19 i| ≤ V := fun i => by
      by_cases h1 : i = 118
      · subst h1; rw [yL118]; simp; exact_mod_cast hA.trans hBV'
      by_cases h2 : i = 138
      · subst h2; rw [yR138]; simp; exact_mod_cast hA'.trans hBV'
      rw [yPF i h1 h2]; exact hPFV i
    have hy5 : y 19 5 = N := by rw [yPF 5 (by omega) (by omega), hG5]
    have hy7 : y 19 7 = w := by rw [yPF 7 (by omega) (by omega), hG7]
    have hy10 : y 19 10 = τ := by rw [yPF 10 (by omega) (by omega), hG10]
    have hy12 : y 19 12 = ℓ := by rw [yPF 12 (by omega) (by omega), hG12]
    have hy3 : ∀ j, y 3 j = zf Z j := fun j => by rw [yfr 3 j (by simp [frP15]), hZf]
    have hwN : w ≤ N := by omega
    have hℓN : ℓ ≤ N := by omega
    refine Sem.mono _ _ _ _ _ _ (Sem_P16N (K := K) (Wb := Wb) (low := low) N w ℓ
      (psL N ℓ p q α β Z).length (psR N ℓ w p q α β τ Z).length V τ y yreg y99 hy5 hy10 hy7 hy12
      yL118 yR138 y17 (fun j => by rw [hy3]; exact (hZ j).trans hZV)
      (fun j => by rw [yL15]; exact (recF_abs _ _ _ _ (EL_abs N ℓ)).trans (by norm_cast; omega))
      (fun j => by rw [yR16]; exact (recF_abs _ _ _ _ (ER_abs N ℓ w)).trans (by norm_cast; omega))
      (by omega) hVW (bb_out N Zmax B V _ _ N w ℓ hB hBV hA hA' le_rfl hwN hℓN)
      (hτ.trans hZV) hPF') ?_ ?_
    · rintro x ⟨x98, x99, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, xb⟩
      refine ⟨x98, x99, by rw [x0]; positivity, by rw [x0]; simp, fun i _ => wlV hVW (xb i), ?_⟩
      rw [x0, Int.toNat_natCast]
      exact G3.out_words N Z τ w ℓ (EL N ℓ) (ER N ℓ w) _ _ (x 17) hN x1 x2
        (fun j hj => by rw [x3 j hj, hy3]; simp [zf, hj]) x4 x5 x6 x7
        (fun i hi => by rw [x8 i hi, yL15]) (fun i hi => by rw [x9 i hi, yR16])
    · linarith

end TAIL

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def bodyS (Q : Program) : Stm := .seq bodyA1 (.seq (bodyA2 Q) (.seq bodyA3 (.seq P15S P16S)))

def mainS (Q : Program) : Stm := .seq (.ops [.rd 20 12 11]) (.ite 20 (bodyS Q) abortS)

def capLg (N ℓ t : ℕ) : ℕ := N * N * 16 * (2 ^ lmL N ℓ * 2 ^ e2L N ℓ) / t

def capRg (N ℓ w t : ℕ) : ℕ := N * N * 16 * (2 ^ e3R N ℓ * 2 ^ e4R N ℓ * 2 ^ w * (N / 3).choose w) / t

def nEg (N ℓ w p q α β capL capR : ℕ) (τ : ℤ) (Z : Fin N → ℤ) : ℕ :=
  if capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z then 0 else
    N + 6 + ((psL N ℓ p q α β Z).length + (psR N ℓ w p q α β τ Z).length) * N

def outG (N ℓ w p q α β capL capR : ℕ) (τ : ℤ) (Z : Fin N → ℤ) : List ℤ :=
  if capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z then abortWords else
    matchWords Z τ w ℓ (vecsOf N (EL N ℓ) (psL N ℓ p q α β Z))
      (vecsOf N (ER N ℓ w) (psR N ℓ w p q α β τ Z))

def tailCost (K Wb N ℓ w p q α β capL capR : ℕ) (τ : ℤ) (Z : Fin N → ℤ) : ℝ :=
  (U K Wb + (sideCost K Wb N (2 ^ lmL N ℓ) (2 ^ e2L N ℓ) (SLg N ℓ p q α β Z) capL +
    sideCost K Wb N (N1R N ℓ w) (N2R N ℓ w) (SRg N ℓ w p q α β τ Z) capR)) +
    (U K Wb + (if capR < SRg N ℓ w p q α β τ Z ∨ capL < SLg N ℓ p q α β Z then
      ((9 : ℕ) : ℝ) * U K Wb else
      ((7 * (N + (psL N ℓ p q α β Z).length * N + (psR N ℓ w p q α β τ Z).length * N) + 200 : ℕ) : ℝ)
        * U K Wb))

theorem sideCost_nonneg (K Wb a b c d e : ℕ) : 0 ≤ sideCost K Wb a b c d e := by
  have hU := U_nonneg (K := K) Wb
  unfold sideCost
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hU))
    (mul_nonneg (by norm_num) hU)

theorem tailCost_nonneg (K Wb N ℓ w p q α β capL capR : ℕ) (τ : ℤ) (Z : Fin N → ℤ) :
    0 ≤ tailCost K Wb N ℓ w p q α β capL capR τ Z := by
  have hU := U_nonneg (K := K) Wb
  unfold tailCost
  refine add_nonneg (add_nonneg hU (add_nonneg (sideCost_nonneg _ _ _ _ _ _ _)
    (sideCost_nonneg _ _ _ _ _ _ _))) (add_nonneg hU ?_)
  split_ifs <;> exact mul_nonneg (Nat.cast_nonneg _) hU

section BODY
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem Sem_body (Q : Program) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β ℓ B V : ℕ) (T : ℝ) (σ : St)
    (hn : 0 < n) (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hKr : Kregs (n + 5) σ) (h2 : ∀ i, σ 2 i = initMem (attWords z τ w α β) i)
    (h20 : σ 1 20 = n) (h0 : ∀ t i, t ≠ 1 → t ≠ 2 → σ t i = if t = 5 ∧ i = 0 then 1 else 0)
    (hw : w ≤ padLen n / 6) (hα : α < hashModulus (padZ z) τ) (hβ : β < hashModulus (padZ z) τ)
    (hQ : Deterministic Q) (hOut : Outputs Q blankTape [(padLen n : ℤ), (w : ℤ)] [(ℓ : ℤ)])
    (hCost : CostWithin Q blankTape [(padLen n : ℤ), (w : ℤ)] T)
    (hℓ : padLen n / 3 + ℓ ≤ padLen n)
    (hB : bbB (padLen n) (En z τ) ≤ B) (hBV : 64 * B ^ 3 ≤ V) :
    Sem K Wb low (bodyS Q) σ
      (FinSt (nEg (padLen n) ℓ w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
          (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
          (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)) 17 Wb
        (outG (padLen n) ℓ w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
          (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
          (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)))
      (costA1 K Wb n + (costA2 K Wb (padLen n) T + (costA3 K Wb (padLen n / 6) +
        tailCost K Wb (padLen n) ℓ w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
          (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
          (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)))) := by
  have hN : 0 < padLen n := lt_of_lt_of_le hn padLen_ge
  obtain ⟨hqp, hq⟩ := qW_dvd z τ
  have hp := pM_pos z τ
  have hPq := P_pos hp hq hqp
  have hB1 := bb_one _ _ B hB
  have hBV' : B ≤ V := bb_V B V B hBV (by omega) (by omega)
  have hpB : hashModulus (padZ z) τ ≤ B := (pM_le z τ).trans (bb_p _ _ B hB)
  have hαV : α ≤ V := by omega
  have hβV : β ≤ V := by omega
  have hwn : w ≤ n := by have : padLen n / 6 ≤ n := by unfold padLen; omega
                         omega
  have hZB := bb_NE (padLen n) (En z τ) B hB
  have hEB : En z τ ≤ B := by nlinarith
  have hτV : |τ| ≤ V := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (tau_le_En z τ).trans (hEB.trans hBV')
  unfold bodyS
  refine Sem.bud (Sem_A1 (K := K) (Wb := Wb) (low := low) z τ w α β V σ hn hK hVW hKr h2 h20 h0
    hwn hαV hβV (bb_A1 _ _ B V hB hBV)) ?_
  rintro x1 ⟨r1, a99, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a13, a14, a18, a19, a39,
    a40, a60, aidx, a3f, afr, aPF⟩
  refine Sem.bud (Sem_A2 (K := K) (Wb := Wb) (low := low) Q (padLen n) w ℓ V T x1 r1 a99 a5 a7 a18
    a39 (fun i => by rw [afr 18 i (by omega) (by omega) (by omega) (by omega) (by omega),
      h0 18 i (by omega) (by omega)]; simp) hQ hOut hCost hℓ (by omega) hK hVW
    (bb_A2 _ _ B V hB hBV) aPF) ?_
  rintro x2 ⟨k2, b12, b61, b62, b63, b64, b65, b66, b67, b68, b69, b71, b72, b73, b74, bPF⟩
  have p2 : ∀ i, i ∉ idxA2 → x2 19 i = x1 19 i := k2.2.2.1
  have f2 : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 18 → x2 t i = x1 t i := fun t i h1 h2 h3 =>
    k2.2.2.2 t i h1 h2 (by simp; omega)
  have z8 : ∀ i, x2 8 i = 0 := fun i => by
    rw [f2 8 i (by omega) (by omega) (by omega),
      afr 8 i (by omega) (by omega) (by omega) (by omega) (by omega), h0 8 i (by omega) (by omega)]
    simp
  refine Sem.bud (Sem_A3 (K := K) (Wb := Wb) (low := low) (padLen n) w (padLen n / 6)
    (2 ^ Nat.log 2 (Nsum (padZ z))) (2 ^ lmL (padLen n) ℓ) (2 ^ e2L (padLen n) ℓ)
    (2 ^ e3R (padLen n) ℓ) (2 ^ e4R (padLen n) ℓ) (2 ^ w) ((padLen n / 3).choose w) α β
    (lmL (padLen n) ℓ) (e2L (padLen n) ℓ) (crR (padLen n) ℓ) (e3R (padLen n) ℓ) (rmR (padLen n) ℓ)
    (e4R (padLen n) ℓ) (En z τ) V τ x2 k2.1 k2.2.1
    (by rw [p2 5 (by decide), a5]) (by rw [p2 7 (by decide), a7]) (by rw [p2 39 (by decide), a39])
    b73 (by rw [p2 60 (by decide), a60]) b67 b68 b69 b71 b72 b74 (by rw [p2 8 (by decide), a8])
    (by rw [p2 9 (by decide), a9]) (by rw [p2 10 (by decide), a10]) b61 b62 b63 b64 b65 b66
    (fun i => by rw [f2 3 i (by omega) (by omega) (by omega), a3f]; exact zf_le_En z τ i)
    z8
    hK hVW (bb_V12 _ _ w B V hB hBV hw)
    (bb_V13 _ _ ℓ w B V _ α β hB hBV hℓ hw (tL_le z) (by omega) (by omega)) hτV
    (bb_tau _ _ B V α β τ hB hBV (by omega) (by omega) (tau_le_En z τ)) (by omega) bPF) ?_
  rintro x3 ⟨k3, c17, c8, cL, cR, cPF⟩
  have p3 : ∀ i, i ∉ idxA2 → i ∉ idxA3 → x3 19 i = x1 19 i := fun i h1 h2 => by
    rw [k3.2.2.1 i h2, p2 i h1]
  have f3 : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 18 → t ≠ 8 → t ≠ 6 → x3 t i = x1 t i :=
    fun t i h1 h2 h3 h4 h5 => by rw [k3.2.2.2 t i h1 h2 (by simp; omega), f2 t i h1 h2 h3]
  have g3 : ∀ t i, t ≠ 1 → t ≠ 19 → t ≠ 18 → t ≠ 8 → t ≠ 6 → t ≠ 3 → t ≠ 4 → t ≠ 2 → x3 t i = 0 ∨
      (t = 5 ∧ i = 0) := fun t i h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [f3 t i h1 h2 h3 h4 h5, afr t i h1 h2 h6 h7 h5, h0 t i h1 h8]
    split_ifs with h
    · exact Or.inr h
    · exact Or.inl rfl
  have z3 : ∀ t, t ≠ 1 → t ≠ 19 → t ≠ 18 → t ≠ 8 → t ≠ 6 → t ≠ 3 → t ≠ 4 → t ≠ 2 → t ≠ 5 →
      ∀ i, x3 t i = 0 := fun t h1 h2 h3 h4 h5 h6 h7 h8 h9 i => by
    rcases g3 t i h1 h2 h3 h4 h5 h6 h7 h8 with h | h
    · exact h
    · exact absurd h.1 h9
  refine Sem.mono _ _ _ _ _ _ (Sem_tail (K := K) (Wb := Wb) (low := low) (padLen n) ℓ w
    (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
    (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
    (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) (En z τ) B V τ (padZ z) x3
    hN padLen_dvd hℓ hw hq hqp hp hα hβ hK hVW k3.1 k3.2.1
    (by rw [p3 0 (by decide) (by decide), a0]) (by rw [p3 1 (by decide) (by decide), a1])
    (by rw [p3 2 (by decide) (by decide), a2]) (by rw [p3 3 (by decide) (by decide), a3])
    (by rw [p3 4 (by decide) (by decide), a4, tw_eq _ hPq]; rfl)
    (by rw [p3 5 (by decide) (by decide), a5]) (by rw [p3 7 (by decide) (by decide), a7])
    (by rw [p3 10 (by decide) (by decide), a10]) (by rw [k3.2.2.1 12 (by decide), b12])
    cL cR (fun j => by rw [f3 3 j (by omega) (by omega) (by omega) (by omega) (by omega), a3f,
      zf_padZ])
    (fun j => by rw [zf_padZ]; exact zf_le_En z τ j)
    (by rw [Int.abs_eq_natAbs]; exact_mod_cast tau_le_En z τ)
    (z3 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) 0) c8
    (z3 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    (z3 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    (z3 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    (z3 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    (z3 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega))
    hB hpB (bb_capL _ _ ℓ B _ hB hℓ) (bb_capR _ _ ℓ w B _ hB hℓ hw) hBV cPF) ?_ ?_
  · intro x hx; exact hx
  · unfold tailCost; linarith

set_option maxHeartbeats 4000000 in
theorem Sem_main (Q : Program) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β ℓ B V : ℕ) (T : ℝ) (σ : St)
    (hK : 200 < K) (hVW : wordLen (V : ℤ) ≤ Wb) (hI : InitSt (attWords z τ w α β) σ)
    (hw : w ≤ padLen n / 6) (hα : α < hashModulus (padZ z) τ) (hβ : β < hashModulus (padZ z) τ)
    (hQ : Deterministic Q) (hOut : 0 < n → Outputs Q blankTape [(padLen n : ℤ), (w : ℤ)] [(ℓ : ℤ)])
    (hCost : 0 < n → CostWithin Q blankTape [(padLen n : ℤ), (w : ℤ)] T)
    (hℓ : padLen n / 3 + ℓ ≤ padLen n)
    (hB : bbB (padLen n) (En z τ) ≤ B) (hBV : 64 * B ^ 3 ≤ V) (hT : 0 ≤ T) :
    Sem K Wb low (mainS Q) σ
      (FinSt (if n = 0 then 0 else nEg (padLen n) ℓ w (hashModulus (padZ z) τ)
          (hashWindow (padZ z) τ) α β (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
          (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)) 17 Wb
        (if n = 0 then abortWords else outG (padLen n) ℓ w (hashModulus (padZ z) τ)
          (hashWindow (padZ z) τ) α β (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
          (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)))
      (U K Wb + (U K Wb + (((9 : ℕ) : ℝ) * U K Wb + (costA1 K Wb n + (costA2 K Wb (padLen n) T +
        (costA3 K Wb (padLen n / 6) +
        tailCost K Wb (padLen n) ℓ w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
          (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
          (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z))))))) := by
  obtain ⟨hKr, h2, h0⟩ := hI
  have hlen : (attWords z τ w α β).length = n + 5 := by simp [attWords, instanceWords] <;> omega
  rw [hlen] at hKr
  have hKr' := hKr
  obtain ⟨k10, k11, k12, k13, k14, k45, k46, k43, k51, k15, k48, k49, k41, k44⟩ := hKr'
  have hU := U_nonneg (K := K) Wb
  have hB1 := bb_one _ _ B hB
  have hBV' : B ≤ V := bb_V B V B hBV (by omega) (by omega)
  have hZB := bb_NE (padLen n) (En z τ) B hB
  have hnB : n ≤ B := by have := (padLen_ge (n := n)); nlinarith
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have h21 : σ 2 1 = n := by rw [h2]; simp [initMem, attWords, instanceWords]
  have hx : ∀ t i, ¬ (t = 1 ∧ i = 20) → runOps low [.rd 20 12 11] σ t i = σ t i := fun t i h => by
    simp only [runOps, Op.sem, vupd_apply, List.foldl]; rw [if_neg h]
  have hx20 : runOps low [.rd 20 12 11] σ 1 20 = n := by
    simp [runOps, Op.sem, vupd_apply, k12, k11, h21]
  refine Sem.seq' (Sem_opsI [.rd 20 12 11] σ (fun y => y = runOps low [.rd 20 12 11] σ)
    (1 * U K Wb) (by simp [Op.regs]) ⟨?_, trivial⟩ rfl (by simp)) ?_ |>.cost_mono
    (by rw [one_mul])
  · simp only [Op.ok, k12, k11, h21]
    refine ⟨by norm_num, by omega, by norm_num, hb _ (by simp; omega), hb _ (by simp; omega),
      hb _ (by simp [h21]; omega)⟩
  rintro x rfl
  refine ⟨by norm_num, hb _ (by rw [hx20]; simp; omega), fun hpos => ?_, fun hneg => ?_⟩
  · have hn : 0 < n := by rw [hx20] at hpos; exact_mod_cast hpos
    rw [if_neg (by omega), if_neg (by omega)]
    refine Sem.cost_mono (Sem_body (K := K) (Wb := Wb) (low := low) Q z τ w α β ℓ B V T _ hn hK hVW
      ?_ (fun i => by rw [hx 2 i (by omega), h2]) hx20
      (fun t i h1 h2' => by rw [hx t i (by omega), h0 t i h1 h2']) hw hα hβ hQ (hOut hn) (hCost hn) hℓ hB hBV) ?_
    · exact ⟨by rw [hx 1 10 (by omega), k10], by rw [hx 1 11 (by omega), k11],
        by rw [hx 1 12 (by omega), k12], by rw [hx 1 13 (by omega), k13],
        by rw [hx 1 14 (by omega), k14], by rw [hx 1 45 (by omega), k45],
        by rw [hx 1 46 (by omega), k46], by rw [hx 1 43 (by omega), k43],
        by rw [hx 1 51 (by omega), k51], by rw [hx 1 15 (by omega), k15],
        by rw [hx 1 48 (by omega), k48], by rw [hx 1 49 (by omega), k49],
        by rw [hx 1 41 (by omega), k41], by rw [hx 1 44 (by omega), k44]⟩
    · have : (0 : ℝ) ≤ ((9 : ℕ) : ℝ) * U K Wb := mul_nonneg (Nat.cast_nonneg _) hU
      linarith
  · have hn : n = 0 := by rw [hx20] at hneg; omega
    rw [if_pos hn, if_pos hn]
    refine Sem.mono _ _ _ _ _ _ (Sem_abort (K := K) (Wb := Wb) (low := low) V _ (by omega) hVW
      (by omega)) ?_ ?_
    · rintro y ⟨y98, y99, y0, y1, yj⟩
      refine ⟨by rw [y98]; norm_num, y99, by rw [y0]; norm_num, by rw [y0]; norm_num,
        fun i hi => wlV hVW ?_, ?_⟩
      · rcases Nat.lt_or_ge i 2 with h | h
        · interval_cases i
          · rw [y0]; simp; omega
          · rw [y1]; simp; omega
        · rw [yj i h, hx 17 i (by omega), h0 17 i (by omega) (by omega)]; simp
      · rw [y0]; simp [abortWords, y1]
    · have e1 : 0 ≤ costA1 K Wb n := by unfold costA1; exact mul_nonneg (Nat.cast_nonneg _) hU
      have e2 : 0 ≤ costA2 K Wb (padLen n) T :=
        add_nonneg (mul_nonneg (by positivity) hT) (mul_nonneg (Nat.cast_nonneg _) hU)
      have e3 : 0 ≤ costA3 K Wb (padLen n / 6) := by
        unfold costA3; exact mul_nonneg (Nat.cast_nonneg _) hU
      have e4 : 0 ≤ tailCost K Wb (padLen n) ℓ w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
          (capLg (padLen n) ℓ (2 ^ Nat.log 2 (Nsum (padZ z))))
          (capRg (padLen n) ℓ w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z) := by
        exact tailCost_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _
      linarith

end BODY

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

noncomputable def fOut (l r : ℚ) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) : List ℤ :=
  if n = 0 then abortWords else outG (padLen n) (attSplit l r n w) w (hashModulus (padZ z) τ)
    (hashWindow (padZ z) τ) α β (capLg (padLen n) (attSplit l r n w) (2 ^ Nat.log 2 (Nsum (padZ z))))
    (capRg (padLen n) (attSplit l r n w) w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)

noncomputable def fnE (l r : ℚ) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) : ℕ :=
  if n = 0 then 0 else nEg (padLen n) (attSplit l r n w) w (hashModulus (padZ z) τ)
    (hashWindow (padZ z) τ) α β (capLg (padLen n) (attSplit l r n w) (2 ^ Nat.log 2 (Nsum (padZ z))))
    (capRg (padLen n) (attSplit l r n w) w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)

theorem fin_out_spec (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2) {n : ℕ}
    (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) (hw : w ≤ padLen n / 6)
    (hα : α < hashModulus (padZ z) τ) (hβ : β < hashModulus (padZ z) τ) :
    (fOut l r z τ w α β = abortWords ∨
      ∃ LA LB : List (Fin (padLen n) → ℤ),
        Enumerates LA (survivingLeft (padZ z) τ (attSplit l r n w) α β) ∧
        Enumerates LB (survivingRight (padZ z) τ (attSplit l r n w) w α β) ∧
        LA.length ≤ capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) ∧
        LB.length ≤ capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) ∧
        fOut l r z τ w α β = matchWords (padZ z) τ w (attSplit l r n w) LA LB) ∧
    (0 < n →
      scanLeft (padZ z) (attSplit l r n w) (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β ≤
        capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) →
      scanRight (padZ z) τ (attSplit l r n w) w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β ≤
        capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) →
      fOut l r z τ w α β ≠ abortWords) := by
  have hℓ := attSplit_le l r hl hr hlr n w hw
  by_cases hn : n = 0
  · refine ⟨Or.inl (by simp [fOut, hn]), fun h => absurd h (by omega)⟩
  have hN : 0 < padLen n := lt_of_lt_of_le (Nat.pos_of_ne_zero hn) padLen_ge
  obtain ⟨hqp, hq⟩ := qW_dvd z τ
  have hp := pM_pos z τ
  obtain ⟨gL1, gL2, gL3⟩ := left_glue_proved (padLen n) (attSplit l r n w) _ _ α β (padZ z) hN
    padLen_dvd hℓ hq hqp hα hβ
  obtain ⟨gR1, gR2, gR3⟩ := right_glue_G2 (padLen n) (attSplit l r n w) w _ _ α β τ (padZ z) hN
    padLen_dvd hℓ hw hq hqp hα hβ
  have cL := fa_capL (padLen n) (attSplit l r n w) (Nsum (padZ z)) hℓ
  have cR := fa_capR (padLen n) (attSplit l r n w) w (Nsum (padZ z)) hℓ
  unfold fOut outG capLg capRg SLg SRg
  rw [if_neg hn, cL, cR, gL1, gR1]
  constructor
  · by_cases hab : capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) <
        scanRight (padZ z) τ (attSplit l r n w) w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β ∨
      capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) <
        scanLeft (padZ z) (attSplit l r n w) (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
    · left; rw [if_pos hab]
    · right
      rw [if_neg hab]
      rw [not_or, not_lt, not_lt] at hab
      refine ⟨_, _, gL2, gR2, ?_, ?_, rfl⟩
      · simp only [vecsOf, List.length_map]; exact gL3.trans hab.2
      · simp only [vecsOf, List.length_map]; exact gR3.trans hab.1
  · intro _ hsl hsr
    rw [if_neg (by rw [not_or, not_lt, not_lt]; exact ⟨hsr, hsl⟩)]
    simp [matchWords, instanceWords, abortWords]

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

theorem fd_costWithin_mono {P : Program} {ω : ℕ → Bool} {inp : List ℤ} {T T' : ℝ}
    (h : CostWithin P ω inp T) (hT : T ≤ T') : CostWithin P ω inp T' := by
  obtain ⟨t, h1, h2⟩ := h; exact ⟨t, h1, h2.trans hT⟩

theorem fd_pow3 (N : ℕ) : 3 ^ (N / 6) ≤ 2 ^ (N / 3) := by
  calc 3 ^ (N / 6) ≤ 4 ^ (N / 6) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * (N / 6)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (N / 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem fd_Wb {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    wordLen ((64 * bbB (padLen n) (En z τ) ^ 3 : ℕ) : ℤ) ≤
      18 * padLen n + 38 + 3 * instanceBits z τ := by
  have hE := fa_En_bits z τ
  have hN1 : padLen n + 1 ≤ 2 ^ padLen n := Nat.lt_two_pow_self
  have hB : bbB (padLen n) (En z τ) ≤ 2 ^ (6 * padLen n + 10 + instanceBits z τ) := by
    unfold bbB
    have e : 2 ^ (6 * padLen n + 10 + instanceBits z τ) =
        16 ^ padLen n * 1024 * (2 ^ padLen n) ^ 2 * 2 ^ instanceBits z τ := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, show (1024 : ℕ) = 2 ^ 10 by norm_num,
        ← pow_add, ← pow_add, ← pow_add]; ring_nf
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN1 2)) hE
  have hV : 64 * bbB (padLen n) (En z τ) ^ 3 < 2 ^ (18 * padLen n + 37 + 3 * instanceBits z τ) := by
    have h3 := Nat.pow_le_pow_left hB 3
    have e : 2 ^ (18 * padLen n + 37 + 3 * instanceBits z τ) =
        2 * (64 * (2 ^ (6 * padLen n + 10 + instanceBits z τ)) ^ 3) := by
      rw [← pow_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add, ← pow_succ']; ring_nf
    rw [e]
    have : 0 < bbB (padLen n) (En z τ) := by unfold bbB; positivity
    have : 0 < bbB (padLen n) (En z τ) ^ 3 := by positivity
    omega
  have := fa_wordLen_le _ _ (by rw [Int.natAbs_natCast]; exact hV)
  omega

theorem fd_cost (K Wb n N1L N2L SL cL N1 N2 SR cR P16 : ℕ) (T : ℝ) (s : ℕ)
    (hX : 2 ^ (padLen n / 3) ≤ s) (ha1 : N1L ≤ s) (ha2 : N2L ≤ s) (hb1 : N1 ≤ s) (hb2 : N2 ≤ s)
    (hmL : (if SL ≤ cL then SL else 0) ≤ s) (hmR : (if SR ≤ cR then SR else 0) ≤ s)
    (hpt : P16 ≤ 7 * (padLen n + 2 * (s * padLen n)) + 200) (hs : 1 ≤ s) :
    U K Wb + (U K Wb + (((9 : ℕ) : ℝ) * U K Wb + (costA1 K Wb n + (costA2 K Wb (padLen n) T +
      (costA3 K Wb (padLen n / 6) + ((U K Wb + (sideCost K Wb (padLen n) N1L N2L SL cL +
        sideCost K Wb (padLen n) N1 N2 SR cR)) + (U K Wb + (P16 : ℝ) * U K Wb))))))) ≤
      ((40000 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2 * ((Wb : ℝ) + 1) * (s : ℝ) * U K Wb +
        200 * (2 * (wordLen (K : ℤ) : ℝ) + 20) * T := by
  have hU := U_nonneg (K := K) Wb
  have hc := fc_coef (2 ^ (padLen n / 3)) (3 ^ (padLen n / 6)) N1L N2L N1 N2
    (if SL ≤ cL then SL else 0) (if SR ≤ cR then SR else 0) P16 (padLen n) Wb s (n + 1) hX
    ((fd_pow3 _).trans hX) ha1 ha2 hb1 hb2 hmL hmR hpt (by have := (padLen_le (n := n)); omega) hs
    (by omega)
  have hcR : ((11 + ((2 ^ (padLen n / 3) + 1) * (18 * padLen n + 40) + 40 * (padLen n + 1) +
      8 * Wb + 200) + (40 * padLen n + 200) + ((3 ^ (padLen n / 6) + 1) * (18 * (padLen n / 6) + 40) +
      300) + 2 + ((N1L + 3 * N2L + (if SL ≤ cL then SL else 0) + 4) * (108 * padLen n + 250) + 200) +
      ((N1 + 3 * N2 + (if SR ≤ cR then SR else 0) + 4) * (108 * padLen n + 250) + 200) + P16 : ℕ) : ℝ) ≤
      ((40000 * ((n + 1) ^ 2 * (Wb + 1) * s) : ℕ) : ℝ) := by exact_mod_cast hc
  have hm := mul_le_mul_of_nonneg_right hcR hU
  unfold costA1 costA2 costA3 sideCost
  push_cast at hm ⊢
  linarith [hm]

theorem fd_S_ge (N ℓ w M : ℕ) : 2 ^ (N / 3) ≤ fS N ℓ w M ∧ 2 ^ lmL N ℓ ≤ fS N ℓ w M ∧
    2 ^ e2L N ℓ ≤ fS N ℓ w M ∧ N1R N ℓ w ≤ fS N ℓ w M ∧ N2R N ℓ w ≤ fS N ℓ w M ∧
    capLeft N ℓ M ≤ fS N ℓ w M ∧ capRight N ℓ w M ≤ fS N ℓ w M := by
  unfold fS
  generalize 2 ^ (N / 3) = a; generalize 2 ^ lmL N ℓ = b; generalize 2 ^ e2L N ℓ = c
  generalize N1R N ℓ w = d; generalize N2R N ℓ w = e; generalize capLeft N ℓ M = f
  generalize capRight N ℓ w M = g
  omega

set_option maxHeartbeats 4000000 in
theorem fin_key (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2) (Q : Program)
    (hQ : Deterministic Q) (C k : ℕ)
    (hQs : ∀ n w : ℕ, 6 ∣ n → 0 < n → w ≤ n / 6 →
      Outputs Q blankTape [(n : ℤ), (w : ℤ)]
          [((splitPoint n (l : ℝ) (r : ℝ) (density n w) : ℕ) : ℤ)] ∧
        CostWithin Q blankTape [(n : ℤ), (w : ℤ)] ((C : ℝ) * ((n : ℝ) + 1) ^ k))
    {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) (hw : w ≤ padLen n / 6)
    (hα : α < hashModulus (padZ z) τ) (hβ : β < hashModulus (padZ z) τ) :
    Outputs (progBlk (mainS Q)).toProgram blankTape (attWords z τ w α β) (fOut l r z τ w α β) ∧
    ∃ Wb Lw nE : ℕ, Wb ≤ 40000 * (n + instanceBits z τ + 1) ∧
      Lw ≤ 40000 * (n + instanceBits z τ + 1) ∧
      (nE : ℝ) ≤ 40000 * ((n : ℝ) + 1) * (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℝ) ∧
      CostWithin (progBlk (mainS Q)).toProgram blankTape (attWords z τ w α β)
        (totalCost n Wb Lw nE 40000 C k (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℝ)) := by
  have hℓ := attSplit_le l r hl hr hlr n w hw
  have hlen := fa_len z τ w α β
  have hNle : padLen n ≤ n + 5 := padLen_le
  obtain ⟨hS1, -⟩ := fc_S (padLen n) (attSplit l r n w) w (Nsum (padZ z)) hℓ hw
  obtain ⟨B, hBd⟩ : ∃ B, B = bbB (padLen n) (En z τ) := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V, V = 64 * B ^ 3 := ⟨_, rfl⟩
  have hB1 : 1024 ≤ B := bb_one _ _ B hBd.ge
  have hBV : 64 * B ^ 3 ≤ V := hVd.ge
  have hBV' : B ≤ V := bb_V B V B hBV (by omega) (by omega)
  have hBV8 : 16 * B ≤ V := bb_V B V (16 * B) hBV (by omega) (by omega)
  have hZB := bb_NE (padLen n) (En z τ) B hBd.ge
  have hEB : En z τ ≤ B := by
    have : En z τ + 1 ≤ (padLen n + 1) * (En z τ + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hNB : padLen n ≤ B := by
    have : padLen n + 1 ≤ (padLen n + 1) * (En z τ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpB : hashModulus (padZ z) τ ≤ B := (pM_le z τ).trans (bb_p _ _ B hBd.ge)
  obtain ⟨Wb, hWbd⟩ : ∃ Wb, Wb = wordLen (V : ℤ) + 10 := ⟨_, rfl⟩
  have hVW : wordLen (V : ℤ) ≤ Wb := by omega
  have hT : (0 : ℝ) ≤ (C : ℝ) * ((padLen n : ℝ) + 1) ^ k :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
  have hinp : ∀ i, (initMem (attWords z τ w α β) i).natAbs ≤ V := fun i => by
    have := fa_initMem_le z τ w α β i
    have : n ≤ padLen n := padLen_ge
    omega
  have hK200 : 200 < KofE (attWords z τ w α β).length := by
    have := KofE_ge1024 (attWords z τ w α β).length; omega

  have hps := prog_spec (mainS Q) (attWords z τ w α β) (by rw [hlen]; omega) V Wb hinp
    (by rw [hlen]; have : n ≤ padLen n := padLen_ge; omega) hVW (by omega) (fOut l r z τ w α β)
    (U (KofE (attWords z τ w α β).length) Wb + (U (KofE (attWords z τ w α β).length) Wb +
      (((9 : ℕ) : ℝ) * U (KofE (attWords z τ w α β).length) Wb +
      (costA1 (KofE (attWords z τ w α β).length) Wb n +
      (costA2 (KofE (attWords z τ w α β).length) Wb (padLen n) ((C : ℝ) * ((padLen n : ℝ) + 1) ^ k) +
      (costA3 (KofE (attWords z τ w α β).length) Wb (padLen n / 6) +
      tailCost (KofE (attWords z τ w α β).length) Wb (padLen n) (attSplit l r n w) w
        (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
        (capLg (padLen n) (attSplit l r n w) (2 ^ Nat.log 2 (Nsum (padZ z))))
        (capRg (padLen n) (attSplit l r n w) w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)))))))
    (fnE l r z τ w α β) 17 Wb (by have := KofE_ge1024 (attWords z τ w α β).length; omega)
    ?hnE ?hc (fun low σ hI => Sem_main (K := KofE (attWords z τ w α β).length) (Wb := Wb)
      (low := low) Q z τ w α β (attSplit l r n w) B V ((C : ℝ) * ((padLen n : ℝ) + 1) ^ k) σ hK200
      hVW hI hw hα hβ hQ (fun hn => (hQs (padLen n) w padLen_dvd (lt_of_lt_of_le hn padLen_ge) hw).1)
      (fun hn => (hQs (padLen n) w padLen_dvd (lt_of_lt_of_le hn padLen_ge) hw).2) hℓ hBd.ge hBV hT)
  case hnE =>
    have hK : KofE (n + 5) = 16 ^ (n + 5 + 16) := rfl
    have h16 : 16 ≤ 16 ^ (n + 5 + 16) := Nat.le_self_pow (by omega) 16
    rw [hlen, hK]; unfold fnE
    split_ifs with hn0
    · generalize 16 ^ (n + 5 + 16) = M at *; omega
    unfold nEg
    split_ifs with hab
    · generalize 16 ^ (n + 5 + 16) = M at *; omega
    rw [not_or, not_lt, not_lt] at hab
    have hN : 0 < padLen n := lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) padLen_ge
    obtain ⟨hqp, hq⟩ := qW_dvd z τ
    obtain ⟨gL1, -, gL3⟩ := left_glue_proved (padLen n) (attSplit l r n w) _ _ α β (padZ z) hN
      padLen_dvd hℓ hq hqp hα hβ
    obtain ⟨gR1, -, gR3⟩ := right_glue_G2 (padLen n) (attSplit l r n w) w _ _ α β τ (padZ z) hN
      padLen_dvd hℓ hw hq hqp hα hβ
    exact fc_nE _ _ _ _ _ n hNle
      (Nat.mul_le_mul_right _ ((gL3.trans_eq gL1.symm).trans hab.2))
      (Nat.mul_le_mul_right _ ((gR3.trans_eq gR1.symm).trans hab.1))
      (fc_capL _ _ _ hℓ) (fc_capR _ _ _ _ hℓ hw)
  case hc =>
    generalize KofE (attWords z τ w α β).length = K
    have hU := U_nonneg (K := K) Wb
    have e1 : 0 ≤ costA1 (K) Wb n := by
      unfold costA1; exact mul_nonneg (Nat.cast_nonneg _) hU
    have e2 : 0 ≤ costA2 (K) Wb (padLen n)
        ((C : ℝ) * ((padLen n : ℝ) + 1) ^ k) :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num)
        (Nat.cast_nonneg _)) (by norm_num))) hT) (mul_nonneg (Nat.cast_nonneg _) hU)
    have e3 : 0 ≤ costA3 (K) Wb (padLen n / 6) := by
      unfold costA3; exact mul_nonneg (Nat.cast_nonneg _) hU
    have e4 := tailCost_nonneg (K) Wb (padLen n) (attSplit l r n w) w
      (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
      (capLg (padLen n) (attSplit l r n w) (2 ^ Nat.log 2 (Nsum (padZ z))))
      (capRg (padLen n) (attSplit l r n w) w (2 ^ Nat.log 2 (Nsum (padZ z)))) τ (padZ z)
    have e9 : (0 : ℝ) ≤ ((9 : ℕ) : ℝ) * U (K) Wb :=
      mul_nonneg (Nat.cast_nonneg _) hU
    linarith
  rw [hlen] at hps
  obtain ⟨hO, hCW⟩ := hps
  have hbits := fa_En_bits z τ
  refine ⟨hO, Wb, wordsLen (attWords z τ w α β), fnE l r z τ w α β, ?_, ?_, ?_, ?_⟩
  · have := fd_Wb z τ
    rw [← hBd, ← hVd] at this
    omega
  · rw [fa_wordsLen]
    have hw2 : wordLen (w : ℤ) ≤ padLen n + 1 := fa_wordLen_le _ _ (by
      rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self))
    have hp2 : hashModulus (padZ z) τ ≤ 2 ^ (padLen n + 2 + instanceBits z τ) := by
      refine (pM_le z τ).trans ?_
      rw [pow_add, pow_add]
      have : 2 ^ (padLen n / 3) ≤ 2 ^ padLen n :=
        Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
      calc 4 * 2 ^ (padLen n / 3) * (En z τ + 1) ≤ 4 * 2 ^ padLen n * 2 ^ instanceBits z τ :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ this) hbits
        _ = _ := by ring
    have ha2 : wordLen (α : ℤ) ≤ padLen n + 2 + instanceBits z τ + 1 := fa_wordLen_le _ _ (by
      rw [Int.natAbs_natCast]; omega)
    have hb2 : wordLen (β : ℤ) ≤ padLen n + 2 + instanceBits z τ + 1 := fa_wordLen_le _ _ (by
      rw [Int.natAbs_natCast]; omega)
    omega
  · have hnat : fnE l r z τ w α β ≤ 40000 * (n + 1) * fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) := by
      unfold fnE
      split_ifs with hn0
      · exact Nat.zero_le _
      unfold nEg
      split_ifs with hab
      · exact Nat.zero_le _
      rw [not_or, not_lt, not_lt] at hab
      have hN : 0 < padLen n := lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) padLen_ge
      obtain ⟨hqp, hq⟩ := qW_dvd z τ
      obtain ⟨gL1, -, gL3⟩ := left_glue_proved (padLen n) (attSplit l r n w) _ _ α β (padZ z) hN
        padLen_dvd hℓ hq hqp hα hβ
      obtain ⟨gR1, -, gR3⟩ := right_glue_G2 (padLen n) (attSplit l r n w) w _ _ α β τ (padZ z) hN
        padLen_dvd hℓ hw hq hqp hα hβ
      have hA := (gL3.trans_eq gL1.symm).trans hab.2
      have hA' := (gR3.trans_eq gR1.symm).trans hab.1
      unfold capLg at hA; unfold capRg at hA'
      rw [fa_capL _ _ _ hℓ] at hA; rw [fa_capR _ _ _ _ hℓ] at hA'
      have hSA : (psL (padLen n) (attSplit l r n w) (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β
          (padZ z)).length + (psR (padLen n) (attSplit l r n w) w (hashModulus (padZ z) τ)
          (hashWindow (padZ z) τ) α β τ (padZ z)).length ≤
          fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) +
            fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) :=
              le_trans (Nat.add_le_add hA hA') (Nat.add_le_add (by unfold fS; exact le_add_right (Nat.le_add_left _ _))
                (by unfold fS; exact Nat.le_add_left _ _))
      have h1 := Nat.mul_le_mul hSA (show padLen n ≤ 6 * (n + 1) by omega)
      have e : (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) +
          fS (padLen n) (attSplit l r n w) w (Nsum (padZ z))) * (6 * (n + 1)) =
          12 * ((n + 1) * fS (padLen n) (attSplit l r n w) w (Nsum (padZ z))) := by ring
      have h2 : n + 1 ≤ (n + 1) * fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have e2 : 40000 * (n + 1) * fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) =
          40000 * ((n + 1) * fS (padLen n) (attSplit l r n w) w (Nsum (padZ z))) := by ring
      rw [e] at h1; rw [e2]
      generalize (n + 1) * fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) = Y at *
      omega
    have : ((fnE l r z τ w α β : ℕ) : ℝ) ≤
        ((40000 * (n + 1) * fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this; exact this
  · refine fd_costWithin_mono hCW ?_
    unfold totalCost
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    obtain ⟨sX, sa1, sa2, sb1, sb2, scL, scR⟩ :=
      fd_S_ge (padLen n) (attSplit l r n w) w (Nsum (padZ z))
    have ecL := fa_capL (padLen n) (attSplit l r n w) (Nsum (padZ z)) hℓ
    have ecR := fa_capR (padLen n) (attSplit l r n w) w (Nsum (padZ z)) hℓ
    unfold capLg at ⊢; unfold capRg at ⊢
    rw [ecL, ecR]
    have hpt : (if capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) < SRg (padLen n) (attSplit l r n w) w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ)
      α β τ (padZ z) ∨
        capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) < SLg (padLen n) (attSplit l r n w)
          (hashModulus (padZ z) τ) (hashWindow (padZ z) τ) α β (padZ z) then 9 else
        7 * (padLen n + (psL (padLen n) (attSplit l r n w) (hashModulus (padZ z) τ) (hashWindow (padZ z) τ)
          α β (padZ z)).length * padLen n + (psR (padLen n) (attSplit l r n w) w (hashModulus (padZ z) τ)
          (hashWindow (padZ z) τ) α β τ (padZ z)).length * padLen n) + 200) ≤
        7 * (padLen n + 2 * (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) * padLen n)) + 200 := by
      split_ifs with hab
      · omega
      rw [not_or, not_lt, not_lt] at hab
      have key : ∀ a b : ℕ, (0 < padLen n → a ≤ b) → a * padLen n ≤ b * padLen n := fun a b h => by
        rcases Nat.eq_zero_or_pos (padLen n) with h0 | hN
        · exact (Nat.mul_eq_zero.mpr (Or.inr h0)).le.trans (Nat.zero_le _)
        · exact Nat.mul_le_mul_right _ (h hN)
      have m1 := key _ (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z))) (fun hN => by
        obtain ⟨hqp, hq⟩ := qW_dvd z τ
        obtain ⟨gL1, -, gL3⟩ := left_glue_proved (padLen n) (attSplit l r n w) _ _ α β (padZ z) hN
          padLen_dvd hℓ hq hqp hα hβ
        exact ((gL3.trans_eq gL1.symm).trans hab.2).trans scL)
      have m2 := key _ (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z))) (fun hN => by
        obtain ⟨hqp, hq⟩ := qW_dvd z τ
        obtain ⟨gR1, -, gR3⟩ := right_glue_G2 (padLen n) (attSplit l r n w) w _ _ α β τ (padZ z) hN
          padLen_dvd hℓ hw hq hqp hα hβ
        exact ((gR3.trans_eq gR1.symm).trans hab.1).trans scR)
      generalize fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) * padLen n = Y at *
      omega
    have hmL : (if SLg (padLen n) (attSplit l r n w) (hashModulus (padZ z) τ) (hashWindow (padZ z) τ)
        α β (padZ z) ≤ capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) then SLg (padLen n) (attSplit l r n w) (hashModulus (padZ z) τ)
        (hashWindow (padZ z) τ) α β (padZ z) else 0) ≤
        fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) := by
      split_ifs with h
      · exact h.trans scL
      · exact Nat.zero_le _
    have hmR : (if SRg (padLen n) (attSplit l r n w) w (hashModulus (padZ z) τ) (hashWindow (padZ z) τ)
        α β τ (padZ z) ≤ capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) then SRg (padLen n) (attSplit l r n w) w (hashModulus (padZ z) τ)
        (hashWindow (padZ z) τ) α β τ (padZ z) else 0) ≤
        fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) := by
      split_ifs with h
      · exact h.trans scR
      · exact Nat.zero_le _
    have hfc := fd_cost (KofE (n + 5)) Wb n _ _ _ _ _ _ _ _ _
      ((C : ℝ) * ((padLen n : ℝ) + 1) ^ k) _ sX sa1 sa2 sb1 sb2 hmL hmR hpt hS1
    refine le_trans (le_of_eq ?_) hfc
    unfold tailCost
    split_ifs <;> rfl

end VM
end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.VM

theorem solution (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2) :
    ∃ P : Program, Deterministic P ∧
      (∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ), w ≤ padLen n / 6 →
        α < hashModulus (padZ z) τ → β < hashModulus (padZ z) τ →
        ∃ out : List ℤ, Outputs P blankTape (attWords z τ w α β) out ∧
          (out = abortWords ∨
            ∃ LA LB : List (Fin (padLen n) → ℤ),
              Enumerates LA (survivingLeft (padZ z) τ (attSplit l r n w) α β) ∧
              Enumerates LB (survivingRight (padZ z) τ (attSplit l r n w) w α β) ∧
              LA.length ≤ capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) ∧
              LB.length ≤ capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) ∧
              out = matchWords (padZ z) τ w (attSplit l r n w) LA LB) ∧
          (0 < n →
            scanLeft (padZ z) (attSplit l r n w) (hashModulus (padZ z) τ)
                (hashWindow (padZ z) τ) α β ≤
              capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) →
            scanRight (padZ z) τ (attSplit l r n w) w (hashModulus (padZ z) τ)
                (hashWindow (padZ z) τ) α β ≤
              capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) →
            out ≠ abortWords)) ∧
      ∀ B : ℕ → ℕ, IsSubexpEnvelope B →
        ∃ g : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop g (fun n : ℕ => (n : ℝ)) ∧
          ∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n →
            ∀ w ≤ padLen n / 6, ∀ α < hashModulus (padZ z) τ, ∀ β < hashModulus (padZ z) τ,
              CostWithin P blankTape (attWords z τ w α β)
                ((2 : ℝ) ^ g n *
                  ((2 : ℝ) ^ (padLen n / 3) +
                    (leftHalf1 (padLen n) (attSplit l r n w)).card +
                    (leftHalf2 (padLen n) (attSplit l r n w)).card +
                    (rightHalf1 (padLen n) (attSplit l r n w) w).card +
                    (rightHalf2 (padLen n) (attSplit l r n w) w).card +
                    capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) +
                    capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)))) := by
  obtain ⟨Q, hQ, C0, k, hQs0⟩ := att_split_program l r hl hr hlr
  have hQs : ∀ n w : ℕ, 6 ∣ n → 0 < n → w ≤ n / 6 →
      Outputs Q blankTape [(n : ℤ), (w : ℤ)]
          [((splitPoint n (l : ℝ) (r : ℝ) (density n w) : ℕ) : ℤ)] ∧
        CostWithin Q blankTape [(n : ℤ), (w : ℤ)] ((⌈C0⌉₊ : ℝ) * ((n : ℝ) + 1) ^ k) := by
    intro n w h1 h2 h3
    obtain ⟨o, c⟩ := hQs0 n w h1 h2 h3
    refine ⟨o, fd_costWithin_mono c ?_⟩
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C0)
      (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _)
  refine ⟨(progBlk (mainS Q)).toProgram, progBlk_det _, ?_, ?_⟩
  · intro n z τ w α β hw hα hβ
    exact ⟨fOut l r z τ w α β, (fin_key l r hl hr hlr Q hQ _ k hQs z τ w α β hw hα hβ).1,
      fin_out_spec l r hl hr hlr z τ w α β hw hα hβ⟩
  · intro B hB
    obtain ⟨g, hg, hgb⟩ := cost_glue_G4b B hB 40000 ⌈C0⌉₊ k
    refine ⟨g, hg, fun n z τ hbits w hw α hα β hβ => ?_⟩
    have hℓ := attSplit_le l r hl hr hlr n w hw
    obtain ⟨-, Wb, Lw, nE, hWb, hLw, hnE, hCW⟩ := fin_key l r hl hr hlr Q hQ _ k hQs z τ w α β hw hα hβ
    obtain ⟨hS1, hS2⟩ := fc_S (padLen n) (attSplit l r n w) w (Nsum (padZ z)) hℓ hw
    have hS3 : fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) ≤ 2 ^ (40000 * (n + 1)) := by
      refine hS2.trans ?_
      have hN : padLen n ≤ n + 5 := padLen_le
      calc 64 * 16 ^ padLen n = 2 ^ (6 + 4 * padLen n) := by
            rw [pow_add, pow_mul]; norm_num
        _ ≤ 2 ^ (40000 * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hS3' : (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℝ) ≤
        (2 : ℝ) ^ (40000 * (n + 1)) := by exact_mod_cast hS3
    have hS1' : (1 : ℝ) ≤ (fS (padLen n) (attSplit l r n w) w (Nsum (padZ z)) : ℝ) := by
      exact_mod_cast hS1
    have hb := hgb n (instanceBits z τ) Wb Lw nE _ hbits hWb hLw hS1' hS3' (by exact_mod_cast hnE)
    refine fd_costWithin_mono hCW (hb.trans (le_of_eq ?_))
    obtain ⟨c1, c2, c3, c4⟩ := fa_cards (padLen n) (attSplit l r n w) w padLen_dvd hℓ
    rw [c1, c2, c3, c4]
    unfold fS
    push_cast
    ring

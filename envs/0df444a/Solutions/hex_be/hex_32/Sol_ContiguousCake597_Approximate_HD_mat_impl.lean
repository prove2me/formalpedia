-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.mat_impl
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:34:01.730281+00:00
-- url     : https://prove2.me/submissions/43592a21-db7e-4e66-ae31-efb6a4ee1d50

import Definitions.hex_78.hex_ac.Def_ContiguousCake597_Approximate_HDGlue
import Mathlib

set_option autoImplicit false

namespace ContiguousCake597.Approximate.HTMD
open ContiguousCake597.Approximate.HD

section TMBound
variable {Γ : Type} (M : CookPvsNP.TM Γ)

def sz (c : CookPvsNP.Cfg Γ M.Q) : ℕ := c.left.length + c.right.length

theorem sz_step (c : CookPvsNP.Cfg Γ M.Q) : sz M (M.step c) ≤ sz M c + 1 := by
  unfold CookPvsNP.TM.step
  split_ifs
  · simp [sz]
  · split
    · simp only [sz, List.length_cons, List.length_tail]; omega
    · split <;> simp only [sz, List.length_cons, List.length_nil] <;> simp_all <;> omega

theorem sz_run (n : ℕ) (c : CookPvsNP.Cfg Γ M.Q) : sz M (M.run n c) ≤ sz M c + n := by
  induction n with
  | zero => simp [CookPvsNP.TM.run]
  | succ n ih =>
    have h : M.run (n + 1) c = M.step (M.run n c) := Function.iterate_succ_apply' _ _ _
    rw [h]; have := sz_step M (M.run n c); omega

theorem output_len (c : CookPvsNP.Cfg Γ M.Q) : (M.output c).length ≤ sz M c + 1 := by
  unfold CookPvsNP.TM.output
  rw [List.length_reverse]
  refine (List.length_dropWhile_le _ _).trans ?_
  simp [sz]

theorem init_sz (w : List Γ) : sz M (M.init w) ≤ w.length := by
  simp [sz, CookPvsNP.TM.init]

end TMBound

theorem ptc_len {f : List Bool → List Bool} (hf : CookPvsNP.PolyTimeComputable f) :
    ∃ k : ℕ, ∀ x : List Bool, (f x).length ≤ x.length ^ k + k + x.length + 1 := by
  obtain ⟨Γ, _, ι₁, ι₂, M, k, hM⟩ := hf
  refine ⟨k, fun x => ?_⟩
  have h := congrArg List.length (hM x).2
  simp only [List.length_map] at h
  rw [← h]
  refine (output_len M _).trans ?_
  have h1 := sz_run M (x.length ^ k + k) (M.init (x.map ι₁))
  have h2 := init_sz M (x.map ι₁)
  simp only [List.length_map] at h2
  omega

theorem len_flatMap_ge {α β : Type} (l : List α) (f : α → List β) (hf : ∀ a, f a ≠ []) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_of_ne_nil (hf a); omega

theorem encRat_ne (q : ℚ) : QAlgorithms.LocalHamiltonian.encRat q ≠ [] := by
  unfold QAlgorithms.LocalHamiltonian.encRat QAlgorithms.LocalHamiltonian.encInt
  split_ifs <;> simp

theorem mat_len (n : ℕ) (A : Fin n → Fin n → ℚ) : n ≤ (CardinalMatching.encRatMatrix n A).length := by
  unfold CardinalMatching.encRatMatrix
  rw [List.length_append]
  have : n ≤ ((List.finRange n).flatMap
      (fun i => (List.finRange n).flatMap (fun j => QAlgorithms.LocalHamiltonian.encRat (A i j)))).length := by
    have h := len_flatMap_ge (List.finRange n)
      (fun i => (List.finRange n).flatMap (fun j => QAlgorithms.LocalHamiltonian.encRat (A i j)))
      (fun i => by
        intro e
        have := len_flatMap_ge (List.finRange n) (fun j => QAlgorithms.LocalHamiltonian.encRat (A i j))
          (fun j => encRat_ne _)
        rw [e] at this
        simp at this
        exact absurd i.isLt (by omega))
    simpa using h
  omega

theorem encBin_len (m : ℕ) : (QAlgorithms.LocalHamiltonian.encBin m).length = 2 * m.size + 2 := by
  simp [QAlgorithms.LocalHamiltonian.encBin, ← Nat.size_eq_bits_len]
  omega

def C0 (m : ℕ) : ConstrSOSP.Circuit := ⟨2 ^ (m + 3), [], []⟩
def Cz : ConstrSOSP.Circuit := ⟨0, [], []⟩

theorem in_len (m : ℕ) : (ConstrSOSP.encCircuit (C0 m) ++ ConstrSOSP.encCircuit Cz).length = 2 * m + 20 := by
  simp only [ConstrSOSP.encCircuit, C0, Cz, List.length_append, encBin_len, List.length_nil,
    List.flatMap_nil, Nat.size_pow, Nat.size_zero]
  omega

theorem out_ge (m : ℕ) : 2 ^ m ≤ (kcompile (pcNet (C0 m) ((C0 m).n / 8) 8)).n := by
  show 2 ^ m ≤ 11 * (pcNet (C0 m) ((C0 m).n / 8) 8).length + 1
  have hN : (C0 m).n / 8 = 2 ^ m := by
    simp only [C0, pow_add]; norm_num
  rw [pcNet, List.length_map, List.length_range, hN]
  unfold pcLen pcT0 pcO0 pcC0
  have : 2 ^ m ≤ 2 ^ m * 8 := by omega
  generalize 2 ^ m * 8 = a at this ⊢
  generalize 2 ^ m = b at this ⊢
  omega

theorem poly_lt_exp (c k : ℕ) : ∃ m : ℕ, (2 * m + c) ^ k + k + (2 * m + c) + 1 < 2 ^ m := by

  have ht := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / (4 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨m, hm1, hm2⟩ := ((ht.eventually (gt_mem_nhds hpos)).and
    (Filter.eventually_ge_atTop (c + k + 2))).exists
  refine ⟨m, ?_⟩
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h4 : (0 : ℝ) < 4 ^ (k + 1) := by positivity
  have hr : ((m : ℝ) ^ (k + 1)) * 4 ^ (k + 1) < 2 ^ m := by
    rw [div_lt_div_iff₀ h2m h4] at hm1
    linarith
  have hr' : (4 * m) ^ (k + 1) < 2 ^ m := by
    have : ((4 * m : ℕ) : ℝ) ^ (k + 1) < ((2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [mul_pow]; linarith
    exact_mod_cast this
  have hA : (2 * m + c) ^ k + k + (2 * m + c) + 1 ≤ (2 * m + c + k + 2) ^ (k + 1) := by
    set L := 2 * m + c
    have h1 : L ^ k ≤ (L + k + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ (L + k + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    have h3 : (L + k + 1) ≤ (L + k + 2) ^ k * (L + k + 1) := Nat.le_mul_of_pos_left _ h2
    rw [pow_succ, show L + k + 2 = (L + k + 1) + 1 by omega, Nat.mul_succ]
    rw [show L + k + 1 + 1 = L + k + 2 by omega]
    omega
  have hB : (2 * m + c + k + 2) ^ (k + 1) ≤ (4 * m) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  omega

theorem mat_impl_false : ¬ (∃ fM : List Bool → List Bool, CookPvsNP.PolyTimeComputable fM ∧
    ∀ C1 C2 : ConstrSOSP.Circuit,
      fM (ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2) =
        CardinalMatching.encRatMatrix (kcompile (pcNet C1 (C1.n / 8) 8)).n
          (thrMat (kcompile (pcNet C1 (C1.n / 8) 8)))) := by
  rintro ⟨fM, hp, hs⟩
  obtain ⟨k, hk⟩ := ptc_len hp
  obtain ⟨m, hm⟩ := poly_lt_exp 20 k
  have h1 := hk (ConstrSOSP.encCircuit (C0 m) ++ ConstrSOSP.encCircuit Cz)
  rw [hs, in_len] at h1
  have h2 := mat_len _ (thrMat (kcompile (pcNet (C0 m) ((C0 m).n / 8) 8)))
  have h3 := out_ge m
  omega

end ContiguousCake597.Approximate.HTMD

open ContiguousCake597.Approximate.HD in
theorem solution : ¬ (∃ fM : List Bool → List Bool, CookPvsNP.PolyTimeComputable fM ∧
    ∀ C1 C2 : ConstrSOSP.Circuit,
      fM (ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2) =
        CardinalMatching.encRatMatrix (kcompile (pcNet C1 (C1.n / 8) 8)).n
          (thrMat (kcompile (pcNet C1 (C1.n / 8) 8)))) :=
  ContiguousCake597.Approximate.HTMD.mat_impl_false

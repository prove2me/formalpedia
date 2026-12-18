-- Prove2me | solution 1 for MittenQLDPC.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:44:22.305517+00:00
-- url     : https://prove2.me/submissions/5fb2ef6b-ce11-4be2-ba18-ce75bf83515d

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection
import Theorems.hex_83.hex_75.Thm_MittenQLDPC_lemma_7

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace MagicPortProof

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma GA_add_self (a : GA G) : a + a = 0 := by
  ext g
  simp [zmod2_add_self]

lemma GA_eq_of_add_eq_zero {a b : GA G} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, GA_add_self, add_zero, zero_add] at this
  exact this

lemma star_coeff (b : GA G) (x : G) : (star b).coeff x = b.coeff x⁻¹ := by
  show (MonoidAlgebra.mapDomain (fun g : G => g⁻¹) b).coeff x = b.coeff x⁻¹
  unfold MonoidAlgebra.mapDomain
  rw [MonoidAlgebra.coeff_ofCoeff]
  conv_lhs => rw [show x = (x⁻¹)⁻¹ by simp]
  exact Finsupp.mapDomain_apply inv_injective _ _

lemma mul_coeff (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h
  simp

lemma ofBin_coeff (f : G → ZMod 2) (g : G) : (ofBin f).coeff g = f g := by
  simp [ofBin]

lemma star_one' : star (1 : GA G) = 1 := by
  show MonoidAlgebra.mapDomain (fun g : G => g⁻¹) 1 = 1
  rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single, inv_one]

lemma star_zero' : star (0 : GA G) = 0 := by
  show MonoidAlgebra.mapDomain (fun g : G => g⁻¹) 0 = 0
  ext g
  simp [MonoidAlgebra.mapDomain]

lemma right_cancel_b {b : GA G} (hb : IsUnit (Rrep b)) {z : GA G} (hz : z * b = 0) : z = 0 := by
  have hv : (fun h => z.coeff h) ᵥ* Rrep b = 0 := by
    funext g
    have := congrArg (fun p : GA G => p.coeff g) hz
    simp only [mul_coeff, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [vecMul, dotProduct, Rrep, Pi.zero_apply]
    exact this
  obtain ⟨u, hu⟩ := hb
  have : (fun h => z.coeff h) = 0 := by
    have e : (fun h => z.coeff h) = ((fun h => z.coeff h) ᵥ* Rrep b) ᵥ* (↑u⁻¹ : Matrix G G (ZMod 2)) := by
      rw [vecMul_vecMul, ← hu, Units.mul_inv, vecMul_one]
    rw [e, hv, zero_vecMul]
  ext g
  have := congrFun this g
  simpa using this

/-- `ℕ`-indexed extension (by zero) of a matrix with `Fin k` rows. -/
def ext {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (m : ℕ) (c : n) : GA G :=
  if h : m < k then M ⟨m, h⟩ c else 0

lemma ext_fin {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (i : Fin k) (c : n) :
    ext M i.val c = M i c := by
  simp [ext, i.isLt]

lemma ext_ge {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (m : ℕ) (hm : k ≤ m) (c : n) :
    ext M m c = 0 := by
  simp [ext, not_lt.mpr hm]

lemma repMat_mul {d : ℕ} {n : Type*} (V : Matrix (Fin d) n (GA G)) (k : Fin (d - 1)) (c : n) :
    ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V) k c =
      ext V k.val c + ext V (k.val + 1) c := by
  have hk := k.isLt
  rw [mul_apply]
  have e : ∀ i : Fin d, repMat (G := G) d k i * V i c =
      (if i.val = k.val then ext V i.val c else 0) +
      (if i.val = k.val + 1 then ext V i.val c else 0) := by
    intro i
    rw [ext_fin]
    simp only [repMat]
    by_cases h1 : i.val = k.val
    · have h2 : ¬ i.val = k.val + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i.val = k.val + 1
      · simp [h1, h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = k.val then ext V m c else 0) d,
    Fin.sum_univ_eq_sum_range (fun m => if m = k.val + 1 then ext V m c else 0) d]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  have h1 : k.val ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have h2 : k.val + 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  simp [h1, h2]

lemma conjT_repMat_mul {d : ℕ} {n : Type*} (M : Matrix (Fin (d - 1)) n (GA G)) (i : Fin d)
    (c : n) :
    (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * M) i c =
      ext M i.val c + (if 0 < i.val then ext M (i.val - 1) c else 0) := by
  have hi := i.isLt
  rw [mul_apply]
  have e : ∀ k : Fin (d - 1), conjT (repMat (G := G) d) i k * M k c =
      (if k.val = i.val then ext M k.val c else 0) +
      (if k.val + 1 = i.val then ext M k.val c else 0) := by
    intro k
    rw [ext_fin]
    simp only [conjT, repMat]
    by_cases h1 : i.val = k.val
    · have h2 : ¬ i.val = k.val + 1 := by omega
      have h3 : ¬ k.val + 1 = i.val := by omega
      have h4 : k.val = i.val := h1.symm
      rw [if_pos (Or.inl h1), if_pos h4, if_neg h3, star_one', one_mul, add_zero]
    · by_cases h2 : i.val = k.val + 1
      · have h3 : k.val + 1 = i.val := h2.symm
        have h4 : ¬ k.val = i.val := fun h => h1 h.symm
        rw [if_pos (Or.inr h2), if_neg h4, if_pos h3, star_one', one_mul, zero_add]
      · have h3 : ¬ k.val + 1 = i.val := fun h => h2 h.symm
        have h4 : ¬ k.val = i.val := fun h => h1 h.symm
        have h5 : ¬ (i.val = k.val ∨ i.val = k.val + 1) := by omega
        rw [if_neg h5, if_neg h4, if_neg h3, star_zero', zero_mul, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = i.val then ext M m c else 0) (d - 1),
    Fin.sum_univ_eq_sum_range (fun m => if m + 1 = i.val then ext M m c else 0) (d - 1)]
  rw [Finset.sum_ite_eq']
  congr 1
  · split_ifs with h
    · rfl
    · rw [ext_ge M _ (by simpa using h)]
  · by_cases h0 : 0 < i.val
    · have e2 : ∀ m ∈ Finset.range (d - 1), (if m + 1 = i.val then ext M m c else 0) =
          (if m = i.val - 1 then ext M m c else 0) := by
        intro m _
        by_cases hm : m = i.val - 1
        · have : m + 1 = i.val := by omega
          rw [if_pos this, if_pos hm]
        · have : ¬ m + 1 = i.val := by omega
          rw [if_neg this, if_neg hm]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
      have : i.val - 1 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
      simp [this, h0]
    · rw [if_neg h0]
      apply Finset.sum_eq_zero
      intro m _
      have : ¬ m + 1 = i.val := by omega
      simp [this]

lemma sum_ext_range {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (c : n) (N : ℕ)
    (hN : k ≤ N) : ∑ m ∈ Finset.range N, ext M m c = ∑ m ∈ Finset.range k, ext M m c := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ N ih =>
    by_cases h : k ≤ N
    · rw [Finset.sum_range_succ, ih h, ext_ge M N h, add_zero]
    · have : k = N + 1 := by omega
      subst this
      rfl

lemma colsum_conjT_repMat {d : ℕ} (hd : 1 ≤ d) {n : Type*} (M : Matrix (Fin (d - 1)) n (GA G))
    (c : n) : ∑ i : Fin d, (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * M) i c = 0 := by
  simp only [conjT_repMat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun m => ext M m c + if 0 < m then ext M (m - 1) c else 0) d,
    Finset.sum_add_distrib]
  obtain ⟨n', rfl⟩ : ∃ n', d = n' + 1 := ⟨d - 1, by omega⟩
  rw [Finset.sum_range_succ' (fun m => if 0 < m then ext M (m - 1) c else 0)]
  simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
  rw [sum_ext_range M c (n' + 1) (by omega)]
  have : n' + 1 - 1 = n' := by omega
  simp only [this]
  exact GA_add_self _

lemma qvec_inl {d : ℕ} (V : Matrix (Fin d) (Fin 2) (GA G)) (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (i : Fin d) (j : Fin 2) (g : G) : qvec V U (Sum.inl ((i, j), g)) = (V i j).coeff g := rfl

lemma qvec_inr {d : ℕ} (V : Matrix (Fin d) (Fin 2) (GA G)) (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (k : Fin (d - 1)) (l : Fin 1) (g : G) : qvec V U (Sum.inr ((k, l), g)) = (U k l).coeff g := rfl

lemma mul_row2 {r : ℕ} (T : Matrix (Fin r) (Fin 1) (GA G)) (b₀ b₁ : GA G) (m : Fin r) (j : Fin 2) :
    (T * row2 b₀ b₁) m j = T m 0 * ![b₀, b₁] j := by
  rw [mul_apply, Fin.sum_univ_one]
  rfl

lemma ext_coeff_ne {a : GA G} (h : a ≠ 0) : ∃ g, a.coeff g ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  ext g
  simp [hc g]

/-- Every nontrivial `Z̄` logical has weight at least `d`. -/
lemma zlog_weight (b₀ b₁ : GA G) (d : ℕ)
    (x : LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : IsZLogical (lpHX (repMat d) (row2 b₀ b₁)) (lpHZ (repMat d) (row2 b₀ b₁)) x) :
    d ≤ hammingNorm x := by
  obtain ⟨hbij, -, hkX, -, -, hrsZ⟩ := MittenQLDPC.lemma_7 (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))
    (row2 b₀ b₁)
  obtain ⟨⟨V, U⟩, rfl⟩ := hbij.2 x
  have hX := (hkX V U).mp hx.1
  -- the row recursion
  have hk : ∀ m : ℕ, m + 1 < d → ∀ j : Fin 2,
      ext V (m + 1) j = ext V m j + ext U m 0 * ![b₀, b₁] j := by
    intro m hm j
    have := congrFun (congrFun hX ⟨m, by omega⟩) j
    simp only [Matrix.add_apply, repMat_mul, mul_row2, Matrix.zero_apply] at this
    have e : ext U m 0 = U ⟨m, by omega⟩ 0 := by simp [ext, show m < d - 1 by omega]
    rw [e]
    have := GA_eq_of_add_eq_zero (by rw [← this]; abel : ext V (m + 1) j +
      (ext V m j + U ⟨m, by omega⟩ 0 * ![b₀, b₁] j) = 0)
    exact this
  let s : ℕ → GA G := fun m => ∑ l ∈ Finset.range m, ext U l 0
  have hs : ∀ m : ℕ, m < d → ∀ j : Fin 2, ext V m j = ext V 0 j + s m * ![b₀, b₁] j := by
    intro m
    induction m with
    | zero => intro _ j; simp [s]
    | succ m ih =>
      intro hm j
      rw [hk m hm j, ih (by omega) j]
      simp only [s, Finset.sum_range_succ, add_mul]
      abel
  have hrow : ∀ i : Fin d, V i 0 ≠ 0 ∨ V i 1 ≠ 0 := by
    intro i
    by_contra hc
    push_neg at hc
    obtain ⟨h0, h1⟩ := hc
    have hz : ∀ j : Fin 2, ext V i.val j = 0 := by
      intro j
      rw [ext_fin]
      fin_cases j
      · exact h0
      · exact h1
    have hV0 : ∀ j : Fin 2, ext V 0 j = s i.val * ![b₀, b₁] j := by
      intro j
      have := hs i.val i.isLt j
      rw [hz j] at this
      exact (GA_eq_of_add_eq_zero this.symm)
    let T : Matrix (Fin d) (Fin 1) (GA G) := fun m _ => s m.val + s i.val
    have hTB : V = T * row2 b₀ b₁ := by
      funext m j
      rw [mul_row2, ← ext_fin V m j, hs m.val m.isLt j, hV0 j]
      simp only [T, add_mul]
      abel
    have hAT : U = (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * T := by
      funext k l
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      rw [repMat_mul]
      have e1 : ext T k.val 0 = s k.val + s i.val := by
        simp [ext, show k.val < d by omega, T]
      have e2 : ext T (k.val + 1) 0 = s (k.val + 1) + s i.val := by
        simp [ext, show k.val + 1 < d by omega, T]
      rw [e1, e2]
      simp only [s, Finset.sum_range_succ, ext_fin]
      have h1 := GA_add_self (∑ x ∈ Finset.range k.val, ext U x 0)
      have h2 := GA_add_self (∑ x ∈ Finset.range i.val, ext U x 0)
      rw [← ext_fin U k 0]
      calc ext U k.val 0 = ext U k.val 0 + (∑ x ∈ Finset.range k.val, ext U x 0 +
            ∑ x ∈ Finset.range k.val, ext U x 0) + (∑ x ∈ Finset.range i.val, ext U x 0 +
            ∑ x ∈ Finset.range i.val, ext U x 0) := by rw [h1, h2]; simp
        _ = _ := by abel
    exact hx.2 ((hrsZ _).mpr ⟨T, by rw [← hTB, ← hAT]⟩)
  -- counting
  have hsel : ∀ i : Fin d, ∃ j : Fin 2, ∃ g : G, (V i j).coeff g ≠ 0 := by
    intro i
    rcases hrow i with h | h
    · obtain ⟨g, hg⟩ := ext_coeff_ne h
      exact ⟨0, g, hg⟩
    · obtain ⟨g, hg⟩ := ext_coeff_ne h
      exact ⟨1, g, hg⟩
  choose jf gf hjg using hsel
  let f : Fin d → LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G :=
    fun i => Sum.inl ((i, jf i), gf i)
  have hinj : Function.Injective f := by
    intro i i' h
    simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.1.1
  unfold hammingNorm
  calc d = (Finset.univ : Finset (Fin d)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro q hq
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨i, rfl⟩ := hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [qvec_inl]
      exact hjg i

/-- The explicit weight-`d` logical `Z̄`: the identity in every entry of the first column. -/
lemma zlog_example (b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d) :
    ∃ x : LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G → ZMod 2,
      IsZLogical (lpHX (repMat d) (row2 b₀ b₁)) (lpHZ (repMat d) (row2 b₀ b₁)) x ∧
      hammingNorm x ≤ d := by
  obtain ⟨hbij, -, hkX, -, -, hrsZ⟩ := MittenQLDPC.lemma_7 (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))
    (row2 b₀ b₁)
  let V₀ : Matrix (Fin d) (Fin 2) (GA G) := fun _ j => if j = 0 then 1 else 0
  refine ⟨qvec V₀ 0, ⟨?_, ?_⟩, ?_⟩
  · rw [hkX]
    funext k j
    simp only [Matrix.add_apply, repMat_mul, Matrix.zero_mul, Matrix.zero_apply, add_zero]
    have e1 : ext V₀ k.val j = if j = 0 then 1 else 0 := by
      simp [ext, show k.val < d by omega, V₀]
    have e2 : ext V₀ (k.val + 1) j = if j = 0 then 1 else 0 := by
      simp [ext, show k.val + 1 < d by omega, V₀]
    rw [e1, e2, GA_add_self]
  · intro hmem
    obtain ⟨T, hT⟩ := (hrsZ _).mp hmem
    have hinj := hbij.1 (a₁ := (V₀, 0)) (a₂ := (T * row2 b₀ b₁, (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * T)) hT
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨hV, -⟩ := hinj
    let i0 : Fin d := ⟨0, by omega⟩
    have h1 := congrFun (congrFun hV i0) 1
    have h0 := congrFun (congrFun hV i0) 0
    rw [mul_row2] at h1 h0
    have hv1 : V₀ i0 1 = 0 := by simp [V₀]
    have hv0 : V₀ i0 0 = 1 := by simp [V₀]
    have hb1 : ![b₀, b₁] 1 = b₁ := rfl
    have hb0 : ![b₀, b₁] 0 = b₀ := rfl
    rw [hv1, hb1] at h1
    rw [hv0, hb0] at h0
    have hT0 : T i0 0 = 0 := right_cancel_b hb h1.symm
    rw [hT0, zero_mul] at h0
    exact one_ne_zero h0
  · unfold hammingNorm
    let f : Fin d → LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G := fun i => Sum.inl ((i, 0), 1)
    calc _ ≤ (Finset.univ.image f).card := by
          apply Finset.card_le_card
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rcases q with ⟨⟨i, j⟩, g⟩ | ⟨⟨k, l⟩, g⟩
          · rw [qvec_inl] at hq
            simp only [V₀] at hq
            by_cases hj : j = 0
            · subst hj
              by_cases hg : g = 1
              · subst hg
                exact ⟨i, rfl⟩
              · exfalso
                apply hq
                simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
                  Ne.symm hg]
            · exfalso
              apply hq
              simp [hj]
          · exfalso
            apply hq
            rw [qvec_inr]
            simp
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp

lemma lpDZ_eq (b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d) :
    lpDZ (repMat d) (row2 b₀ b₁) = (d : ℕ∞) := by
  unfold lpDZ zDistance
  apply le_antisymm
  · obtain ⟨x, hx, hw⟩ := zlog_example b₀ b₁ hb d hd
    exact (iInf₂_le x hx).trans (by exact_mod_cast hw)
  · apply le_iInf₂
    intro x hx
    exact_mod_cast zlog_weight b₀ b₁ d x hx

lemma coeff_fsum {ι : Type*} (t : Finset ι) (f : ι → GA G) (g : G) :
    (∑ i ∈ t, f i).coeff g = ∑ i ∈ t, (f i).coeff g := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]

/-- The binary kernel equation of `R(B)` in ring form. -/
lemma matR_row2_mulVec (b₀ b₁ : GA G) (w : Fin 2 → GA G) (h : G) :
    (matR (row2 b₀ b₁) *ᵥ bvec w) (0, h) = (∑ j, w j * star (![b₀, b₁] j)).coeff h := by
  rw [coeff_fsum]
  simp only [mulVec, dotProduct, matR, bvec, row2]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_coeff]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]

lemma rowsum_V_conjT (b₀ b₁ : GA G) {d : ℕ} (V : Matrix (Fin d) (Fin 2) (GA G)) (i : Fin d) :
    (V * conjT (row2 b₀ b₁)) i 0 = ∑ j, V i j * star (![b₀, b₁] j) := by
  rw [mul_apply]
  rfl

/-- Every nontrivial `X̄` logical yields a nonzero codeword of `ker R(B)` of no larger weight. -/
lemma xlog_codeword (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : IsXLogical (lpHX (repMat d) (row2 b₀ b₁)) (lpHZ (repMat d) (row2 b₀ b₁)) x) :
    ∃ v : Fin 2 × G → ZMod 2, matR (row2 b₀ b₁) *ᵥ v = 0 ∧ v ≠ 0 ∧ hammingNorm v ≤ hammingNorm x := by
  obtain ⟨hbij, -, -, hkZ, hrsX, -⟩ := MittenQLDPC.lemma_7 (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))
    (row2 b₀ b₁)
  obtain ⟨⟨V, U⟩, rfl⟩ := hbij.2 x
  have hZ := (hkZ V U).mp hx.1
  have hrowEq : ∀ i : Fin d, ∑ j, V i j * star (![b₀, b₁] j) =
      (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * U) i 0 := by
    intro i
    have := congrFun (congrFun hZ i) 0
    simp only [Matrix.add_apply, Matrix.zero_apply] at this
    rw [rowsum_V_conjT] at this
    exact GA_eq_of_add_eq_zero this
  let w : Fin 2 → GA G := fun j => ∑ i, V i j
  have hw : ∑ j, w j * star (![b₀, b₁] j) = 0 := by
    have e : ∑ j, w j * star (![b₀, b₁] j) = ∑ i, ∑ j, V i j * star (![b₀, b₁] j) := by
      simp only [w, Finset.sum_mul]
      exact Finset.sum_comm
    rw [e, Finset.sum_congr rfl (fun i _ => hrowEq i)]
    exact colsum_conjT_repMat hd U 0
  have hker : matR (row2 b₀ b₁) *ᵥ bvec w = 0 := by
    funext p
    obtain ⟨l, h⟩ := p
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    rw [matR_row2_mulVec, hw]
    rfl
  by_cases hw0 : ∀ j, w j = 0
  · -- then `x` is a stabilizer: contradiction
    exfalso
    let S : Matrix (Fin (d - 1)) (Fin 2) (GA G) :=
      fun k j => ∑ l ∈ Finset.range (k.val + 1), ext V l j
    have hextS : ∀ (m : ℕ) (j : Fin 2), ext S m j =
        if m < d - 1 then ∑ l ∈ Finset.range (m + 1), ext V l j else 0 := by
      intro m j
      by_cases hm : m < d - 1
      · simp [ext, hm, S]
      · simp [ext, hm]
    have hwsum : ∀ j : Fin 2, ∑ l ∈ Finset.range d, ext V l j = 0 := by
      intro j
      rw [← Fin.sum_univ_eq_sum_range (fun l => ext V l j) d]
      have := hw0 j
      simp only [w] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => ext_fin V i j)
    have hV : V = conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * S := by
      funext i j
      rw [conjT_repMat_mul, hextS, ← ext_fin V i j]
      have hi := i.isLt
      by_cases hlt : i.val < d - 1
      · rw [if_pos hlt]
        by_cases h0 : 0 < i.val
        · rw [if_pos h0, hextS, if_pos (by omega), show i.val - 1 + 1 = i.val by omega,
            Finset.sum_range_succ]
          have := GA_add_self (∑ x ∈ Finset.range i.val, ext V x j)
          calc ext V i.val j = ext V i.val j + (∑ x ∈ Finset.range i.val, ext V x j +
                ∑ x ∈ Finset.range i.val, ext V x j) := by rw [this, add_zero]
            _ = _ := by abel
        · have : i.val = 0 := by omega
          rw [if_neg h0, this]
          simp
      · rw [if_neg hlt, zero_add]
        have hi' : i.val = d - 1 := by omega
        by_cases h0 : 0 < i.val
        · rw [if_pos h0, hextS, if_pos (by omega), show i.val - 1 + 1 = i.val by omega]
          have := hwsum j
          have hr : Finset.range d = Finset.range (d - 1 + 1) := by congr 1; omega
          rw [hr, Finset.sum_range_succ] at this
          rw [hi']
          exact (GA_eq_of_add_eq_zero (by rw [← this])).symm
        · rw [if_neg h0]
          have h1 : d = 1 := by omega
          have := hwsum j
          have hr : Finset.range d = Finset.range 1 := by rw [h1]
          rw [hr, Finset.sum_range_one] at this
          have h3 : i.val = 0 := by omega
          rw [h3]
          exact this
    have hU : U = S * conjT (row2 b₀ b₁) := by
      funext k l
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      have hk := k.isLt
      rw [rowsum_V_conjT]
      simp only [S, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e : ∀ m ∈ Finset.range (k.val + 1), ∑ j, ext V m j * star (![b₀, b₁] j) =
          ext U m 0 + (if 0 < m then ext U (m - 1) 0 else 0) := by
        intro m hm
        have hm' : m < d := by simp at hm; omega
        have := hrowEq ⟨m, hm'⟩
        rw [conjT_repMat_mul] at this
        simp only at this
        rw [← this]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← ext_fin V ⟨m, hm'⟩ j]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun m => if 0 < m then ext U (m - 1) 0 else 0)]
      simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
      rw [Finset.sum_range_succ, ← ext_fin U k 0]
      have := GA_add_self (∑ x ∈ Finset.range k.val, ext U x 0)
      calc ext U k.val 0 = ext U k.val 0 + (∑ x ∈ Finset.range k.val, ext U x 0 +
            ∑ x ∈ Finset.range k.val, ext U x 0) := by rw [this, add_zero]
        _ = _ := by abel
    exact hx.2 ((hrsX _).mpr ⟨S, by rw [← hV, ← hU]⟩)
  · push_neg at hw0
    obtain ⟨j0, hj0⟩ := hw0
    refine ⟨bvec w, hker, ?_, ?_⟩
    · intro h0
      obtain ⟨g, hg⟩ := ext_coeff_ne hj0
      exact hg (congrFun h0 (j0, g))
    · unfold hammingNorm
      have hsel : ∀ q : Fin 2 × G, bvec w q ≠ 0 → ∃ i : Fin d, (V i q.1).coeff q.2 ≠ 0 := by
        intro q hq
        simp only [bvec, w, coeff_fsum] at hq
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        exact ⟨i, hi⟩
      classical
      let f : Fin 2 × G → LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G := fun q =>
        if hq : bvec w q ≠ 0 then Sum.inl ((Classical.choose (hsel q hq), q.1), q.2)
        else Sum.inl ((⟨0, by omega⟩, q.1), q.2)
      have hinj : Set.InjOn f {q | bvec w q ≠ 0} := by
        intro q hq q' hq' hqq
        simp only [Set.mem_setOf_eq] at hq hq'
        simp only [f, hq, hq', ne_eq, not_false_eq_true, dif_pos, Sum.inl.injEq,
          Prod.mk.injEq] at hqq
        exact Prod.ext hqq.1.2 hqq.2
      calc (Finset.univ.filter fun q => bvec w q ≠ 0).card =
            ((Finset.univ.filter fun q => bvec w q ≠ 0).image f).card := by
              rw [Finset.card_image_of_injOn]
              intro q hq q' hq' hqq
              exact hinj (by simpa using hq) (by simpa using hq') hqq
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hq, ne_eq,
            not_false_eq_true, dif_pos]
          rw [qvec_inl]
          exact Classical.choose_spec (hsel q hq)

/-- A codeword of `ker R(B)` placed in the first row is a nontrivial `X̄` logical. -/
lemma xlog_of_codeword (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d) (v : Fin 2 × G → ZMod 2)
    (hv : matR (row2 b₀ b₁) *ᵥ v = 0) (hv0 : v ≠ 0) :
    ∃ x : LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G → ZMod 2,
      IsXLogical (lpHX (repMat d) (row2 b₀ b₁)) (lpHZ (repMat d) (row2 b₀ b₁)) x ∧
      hammingNorm x ≤ hammingNorm v := by
  obtain ⟨hbij, -, -, hkZ, hrsX, -⟩ := MittenQLDPC.lemma_7 (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G))
    (row2 b₀ b₁)
  let w : Fin 2 → GA G := fun j => ofBin (fun g => v (j, g))
  have hbw : bvec w = v := by
    funext q
    simp [bvec, w, ofBin_coeff]
  have hw : ∑ j, w j * star (![b₀, b₁] j) = 0 := by
    ext h
    rw [← matR_row2_mulVec, hbw, hv]
    rfl
  let V : Matrix (Fin d) (Fin 2) (GA G) := fun i j => if i.val = 0 then w j else 0
  refine ⟨qvec V 0, ⟨?_, ?_⟩, ?_⟩
  · rw [hkZ]
    funext i l
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    simp only [Matrix.add_apply, Matrix.mul_zero, Matrix.zero_apply, add_zero]
    rw [rowsum_V_conjT]
    by_cases hi : i.val = 0
    · simp only [V, hi, if_true]
      exact hw
    · simp [V, hi]
  · intro hmem
    obtain ⟨S, hS⟩ := (hrsX _).mp hmem
    have hinj := hbij.1 (a₁ := (V, 0))
      (a₂ := (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * S, S * conjT (row2 b₀ b₁))) hS
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨hV, -⟩ := hinj
    have hcol : ∀ j, w j = 0 := by
      intro j
      have h1 := colsum_conjT_repMat hd S j
      rw [← hV] at h1
      have h2 : ∑ i : Fin d, V i j = w j := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
        · simp [V]
        · intro i _ hi
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [V, this]
        · simp
      rw [← h2]
      exact h1
    apply hv0
    rw [← hbw]
    funext q
    simp [bvec, hcol]
  · unfold hammingNorm
    let f : Fin 2 × G → LPQubit (Fin (d - 1)) (Fin d) (Fin 1) (Fin 2) G :=
      fun q => Sum.inl ((⟨0, by omega⟩, q.1), q.2)
    calc _ ≤ ((Finset.univ.filter fun q => v q ≠ 0).image f).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases p with ⟨⟨i, j⟩, g⟩ | ⟨⟨k, l⟩, g⟩
          · rw [qvec_inl] at hp
            by_cases hi : i.val = 0
            · refine ⟨(j, g), ?_, ?_⟩
              · simp only [V, hi, if_true, w, ofBin_coeff] at hp
                exact hp
              · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
                rw [hi0]
            · exfalso
              apply hp
              simp [V, hi]
          · exfalso
            apply hp
            rw [qvec_inr]
            simp
      _ ≤ _ := Finset.card_image_le

end MagicPortProof

open MagicPortProof in
theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] (b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d) :
    lpDX (repMat d) (row2 b₀ b₁) = dR (row2 b₀ b₁) ∧
    lpDZ (repMat d) (row2 b₀ b₁) = (d : ℕ∞) ∧
    lpD (repMat d) (row2 b₀ b₁) = min (d : ℕ∞) (dR (row2 b₀ b₁)) := by
  have hX : lpDX (repMat d) (row2 b₀ b₁) = dR (row2 b₀ b₁) := by
    unfold lpDX xDistance dR codeDistance
    apply le_antisymm
    · refine le_iInf fun v => le_iInf fun hv => le_iInf fun hv0 => ?_
      obtain ⟨x, hx, hw⟩ := xlog_of_codeword b₀ b₁ d hd v hv hv0
      exact (iInf₂_le x hx).trans (by exact_mod_cast hw)
    · refine le_iInf₂ fun x hx => ?_
      obtain ⟨v, hv, hv0, hw⟩ := xlog_codeword b₀ b₁ d hd x hx
      have h1 : (⨅ (v : Fin 2 × G → ZMod 2) (_ : matR (row2 b₀ b₁) *ᵥ v = 0) (_ : v ≠ 0),
          (hammingNorm v : ℕ∞)) ≤ hammingNorm v :=
        (iInf₂_le v hv).trans (iInf_le _ hv0)
      exact h1.trans (by exact_mod_cast hw)
  have hZ := lpDZ_eq b₀ b₁ hb d hd
  refine ⟨hX, hZ, ?_⟩
  show min (lpDX (repMat d) (row2 b₀ b₁)) (lpDZ (repMat d) (row2 b₀ b₁)) = _
  rw [hX, hZ, min_comm]

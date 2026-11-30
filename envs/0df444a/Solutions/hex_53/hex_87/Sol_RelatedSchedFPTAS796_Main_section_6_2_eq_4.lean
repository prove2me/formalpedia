-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.section_6_2_eq_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:13:35.636021+00:00
-- url     : https://prove2.me/submissions/d150a394-3183-4eb1-a842-9ee223a7fea0

import Definitions.hex_11.hex_28.Def_RelatedSchedFPTAS796_Main_Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false

open RelatedSchedFPTAS796.Main Int

theorem solution {d : ℕ} (A : Finset (Fin d → ℤ)) (b : Fin d → Fin d → ℤ)
    (hb : IsBarycentricSpanner (toReal '' (A : Set (Fin d → ℤ))) (fun i => toReal (b i))) :
    (A.card : ℝ) / 3 ^ d ≤ Nat.card (modL (latticeGen (Set.range b)) (A : Set (Fin d → ℤ))) := by
  classical
  let B := basisOfLinearIndependentOfCardEqFinrank' (fun i => toReal (b i)) hb.1
    (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hB : (B : Fin d → Fin d → ℝ) = fun i => toReal (b i) :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  let coord (x : Fin d → ℤ) (i : Fin d) := B.repr (toReal x) i
  have hcoordAdd (x y : Fin d → ℤ) (i : Fin d) : coord (x + y) i = coord x i + coord y i := by
    have hxy : toReal (x + y) = toReal x + toReal y := by ext j; simp [toReal]
    simp [coord, hxy]
  have hcoordNeg (x : Fin d → ℤ) (i : Fin d) : coord (-x) i = -coord x i := by
    have hx : toReal (-x) = -toReal x := by ext j; simp [toReal]
    simp [coord, hx]
  have hbasisCoord (j i : Fin d) : coord (b j) i = if i = j then 1 else 0 := by
    have he : toReal (b j) = B j := (congrFun hB j).symm
    simp [coord, he, Finsupp.single_apply, eq_comm]
  let Λ := latticeGen (Set.range b)
  let integerCoords : AddSubgroup (Fin d → ℤ) :=
    { carrier := {x | ∀ i, ∃ n : ℤ, coord x i = (n : ℝ)}
      zero_mem' := fun i => ⟨0, by
        have hz : toReal (0 : Fin d → ℤ) = 0 := by ext j; simp [toReal]
        simp [coord, hz]⟩
      add_mem' := by
        intro x y hx hy i
        obtain ⟨m, hm⟩ := hx i
        obtain ⟨n, hn⟩ := hy i
        exact ⟨m + n, by rw [hcoordAdd, hm, hn, Int.cast_add]⟩
      neg_mem' := by
        intro x hx i
        obtain ⟨m, hm⟩ := hx i
        exact ⟨-m, by rw [hcoordNeg, hm, Int.cast_neg]⟩ }
  have hΛ : Λ ≤ integerCoords := by
    apply (AddSubgroup.closure_le integerCoords).mpr
    rintro _ ⟨j, rfl⟩ i
    by_cases h : i = j
    · exact ⟨1, by simp [hbasisCoord, h]⟩
    · exact ⟨0, by simp [hbasisCoord, h]⟩
  have hcoordBound (x : A) (i : Fin d) : |coord x i| ≤ 1 := by
    obtain ⟨a, ha, hrep⟩ := hb.2.2 (toReal x) ⟨x, x.2, rfl⟩
    have heq : coord x i = a i := by
      change B.repr (toReal x) i = _
      rw [hrep, ← hB]
      simp [Finsupp.single_apply]
    rw [heq]
    exact ha i
  have hfloor (x : A) (i : Fin d) : -1 ≤ ⌊coord x i⌋ ∧ ⌊coord x i⌋ ≤ 1 := by
    have h := abs_le.mp (hcoordBound x i)
    exact ⟨Int.le_floor.mpr (by simpa using h.1), by simpa using Int.floor_mono h.2⟩
  let label (x : A) (i : Fin d) : Fin 3 := ⟨(⌊coord x i⌋ + 1).toNat, by have := hfloor x i; omega⟩
  let residues := modL Λ (A : Set (Fin d → ℤ))
  have : Finite residues := (A.finite_toSet.image _).to_subtype
  let encode (x : A) : residues × (Fin d → Fin 3) :=
    (⟨QuotientAddGroup.mk x.val, ⟨x, x.property, rfl⟩⟩, label x)
  have hinj : Function.Injective encode := by
    intro x y h
    have he : (QuotientAddGroup.mk x.val : (Fin d → ℤ) ⧸ Λ) = QuotientAddGroup.mk y.val :=
      congrArg (fun t : residues × (Fin d → Fin 3) => t.1.val) h
    have hdiff := hΛ (QuotientAddGroup.eq_iff_sub_mem.mp he)
    apply Subtype.ext
    have hreal : toReal x.val = toReal y.val := by
      apply B.repr.injective
      ext i
      change coord x i = coord y i
      obtain ⟨n, hn⟩ := hdiff i
      rw [sub_eq_add_neg, hcoordAdd, hcoordNeg] at hn
      have hf := congrArg (fun t : residues × (Fin d → Fin 3) => (t.2 i).val) h
      change (⌊coord x i⌋ + 1).toNat = (⌊coord y i⌋ + 1).toNat at hf
      have hf' : ⌊coord x i⌋ = ⌊coord y i⌋ := by have := hfloor x i; have := hfloor y i; omega
      have hshift : coord x i = coord y i + (n : ℝ) := by linarith
      rw [hshift, Int.floor_add_intCast] at hf'
      have hn0 : n = 0 := by omega
      simpa [hn0] using hshift
    funext i
    have hi : (x.val i : ℝ) = (y.val i : ℝ) := congrFun hreal i
    exact_mod_cast hi
  have hcard := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod] at hcard
  have hcodes : Nat.card (Fin d → Fin 3) = 3 ^ d := by simp [Nat.card_eq_fintype_card]
  rw [hcodes] at hcard
  apply (div_le_iff₀ (by positivity : 0 < (3 : ℝ) ^ d)).2
  have hc : A.card ≤ Nat.card residues * 3 ^ d := by simpa [Nat.card_eq_fintype_card] using hcard
  exact_mod_cast hc

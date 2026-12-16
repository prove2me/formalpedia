-- Prove2me | solution 1 for GMProbEnc.remark_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:04:17.820506+00:00
-- url     : https://prove2.me/submissions/fef5bdb7-5bd7-4357-b437-2d47b4053062

import Mathlib
import Definitions.hex_12.hex_2a.Def_GMProbEnc_UTP

set_option autoImplicit false

open Polynomial
namespace GMProbEnc

open PPADSIS.SubexpSIS

private def constCircuit (n : ℕ) (hn : 0 < n) (b : Bool) : Circuit n 1 where
  gates := [Gate.not 0, if b then Gate.or 0 n else Gate.and 0 n]
  out := fun _ => n + 1
  wf_gates := by
    intro j hj a ha
    have hj' : j = 0 ∨ j = 1 := by
      simp only [List.length_cons, List.length_nil] at hj
      omega
    rcases hj' with rfl | rfl
    · simp [Gate.args] at ha ⊢
      omega
    · by_cases hb : b
      · subst hb
        simp [Gate.args] at ha ⊢
        omega
      · simp [hb, Gate.args] at ha ⊢
        omega
  wf_out := by
    intro o
    simp only [List.length_cons, List.length_nil]
    omega

private lemma constCircuit_size (n : ℕ) (hn : 0 < n) (b : Bool) :
    (constCircuit n hn b).size = 2 := by
  simp [constCircuit, Circuit.size]

private lemma wireValues_two (n : ℕ) (s : List Bool) (hn : 0 < n) (b : Bool) :
    wireValues (wires n s) (constCircuit n hn b).gates =
      List.ofFn (wires n s) ++
        [Gate.not 0 |>.eval (List.ofFn (wires n s))] ++
        [(if b then Gate.or 0 n else Gate.and 0 n) |>.eval
          (List.ofFn (wires n s) ++ [Gate.not 0 |>.eval (List.ofFn (wires n s))])] := by
  simp [constCircuit, wireValues, List.foldl]

private lemma constCircuit_bit_false (n : ℕ) (hn : 0 < n) (s : List Bool) :
    (constCircuit n hn false).bit s = false := by
  unfold Circuit.bit Circuit.eval
  rw [wireValues_two n s hn false]
  simp [constCircuit, wires, Gate.eval, List.getD, hn]

private lemma constCircuit_bit_true (n : ℕ) (hn : 0 < n) (s : List Bool) :
    (constCircuit n hn true).bit s = true := by
  unfold Circuit.bit Circuit.eval
  rw [wireValues_two n s hn true]
  simp [constCircuit, wires, Gate.eval, List.getD, hn]

private lemma card_Ωv_false_add_true (F : PredFamily) (i : List Bool) :
    (F.Ωv i false).card + (F.Ωv i true).card = (F.Ω i).card := by
  classical
  let s : Finset ℕ := F.Ω i
  have hnot : (s.filter (fun x => ¬ (F.B i x = false))) = s.filter (fun x => F.B i x = true) := by
    ext x
    by_cases h : F.B i x = false <;> simp [h]
  have h := Finset.card_filter_add_card_filter_not (s := s) (p := fun x => F.B i x = false)
  rw [hnot] at h
  simpa [PredFamily.Ωv, s] using h

end GMProbEnc

open GMProbEnc

theorem solution (F : PredFamily) (hF : F.IsUnapproximable) (P₁ P₂ : ℕ[X])
    (hP₁ : PosPoly P₁) (hP₂ : PosPoly P₂) :
    EventuallyIn F.idx fun k =>
      AtLeastFraction (F.S k)
        (fun i => ∀ v : Bool, ((F.Ωv i v).card : ℝ) > (1 / 2 - recip P₂ k) * ((F.Ω i).card : ℝ))
        (1 - recip P₁ k) := by
  classical
  let Pfrac : ℕ[X] := (2 : ℕ[X]) * P₁
  have hPfrac : PosPoly Pfrac := by
    intro k
    have h := hP₁ k
    simp [Pfrac, Polynomial.eval_mul]
    omega
  let R : ℕ[X] := 2
  obtain ⟨K, hK⟩ := hF P₂ Pfrac hP₂ hPfrac R
  refine ⟨max K 1, ?_⟩
  intro k hkidx hkge
  have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hkge
  have hkK : K ≤ k := le_trans (le_max_left K 1) hkge
  have hnpos : 0 < k + k := by omega
  let C0 := constCircuit (k + k) hnpos false
  let C1 := constCircuit (k + k) hnpos true
  have hsize0 : C0.size = 2 := constCircuit_size (k + k) hnpos false
  have hsize1 : C1.size = 2 := constCircuit_size (k + k) hnpos true
  have hNo0 : ¬ AtLeastFraction (F.S k)
      (fun i => Approximates (F.Ω i) (F.B i)
        (fun x => C0.bit (utpInput k x i)) (recip P₂ k)) (recip Pfrac k) := by
    intro h
    have hh := hK k hkidx hkK C0 h
    have hh2 : (2 : ℕ) < C0.size := by simpa [R] using hh
    omega
  have hNo1 : ¬ AtLeastFraction (F.S k)
      (fun i => Approximates (F.Ω i) (F.B i)
        (fun x => C1.bit (utpInput k x i)) (recip P₂ k)) (recip Pfrac k) := by
    intro h
    have hh := hK k hkidx hkK C1 h
    have hh2 : (2 : ℕ) < C1.size := by simpa [R] using hh
    omega
  let θ : List Bool → ℝ := fun i => (1 / 2 - recip P₂ k) * ((F.Ω i).card : ℝ)
  let B0 : Finset (List Bool) :=
    (F.S k).filter (fun i => ¬ (((F.Ωv i false).card : ℝ) > θ i))
  let B1 : Finset (List Bool) :=
    (F.S k).filter (fun i => ¬ (((F.Ωv i true).card : ℝ) > θ i))
  have hB0_approx : ∀ i ∈ B0,
      Approximates (F.Ω i) (F.B i) (fun x => C1.bit (utpInput k x i)) (recip P₂ k) := by
    intro i hi
    have hiS : i ∈ F.S k := (Finset.mem_filter.mp hi).1
    have hle : ((F.Ωv i false).card : ℝ) ≤ θ i := by
      have := (Finset.mem_filter.mp hi).2
      push Not at this
      simpa [θ] using this
    have hsum := card_Ωv_false_add_true F i
    have hsumR : ((F.Ωv i false).card : ℝ) + ((F.Ωv i true).card : ℝ) =
        ((F.Ω i).card : ℝ) := by exact_mod_cast hsum
    have htrue : ((F.Ωv i true).card : ℝ) ≥ (1 / 2 + recip P₂ k) * ((F.Ω i).card : ℝ) := by
      dsimp [θ] at hle
      linarith
    unfold Approximates
    have hfilt : (F.Ω i).filter (fun x => C1.bit (utpInput k x i) = F.B i x) =
        F.Ωv i true := by
      ext x
      rw [PredFamily.Ωv]
      simp only [Finset.mem_filter]
      rw [constCircuit_bit_true]
      constructor
      · rintro ⟨hx, hb⟩; exact ⟨hx, hb.symm⟩
      · rintro ⟨hx, hb⟩; exact ⟨hx, hb.symm⟩
    rw [hfilt]
    simpa using htrue
  have hB1_approx : ∀ i ∈ B1,
      Approximates (F.Ω i) (F.B i) (fun x => C0.bit (utpInput k x i)) (recip P₂ k) := by
    intro i hi
    have hiS : i ∈ F.S k := (Finset.mem_filter.mp hi).1
    have hle : ((F.Ωv i true).card : ℝ) ≤ θ i := by
      have := (Finset.mem_filter.mp hi).2
      push Not at this
      simpa [θ] using this
    have hsum := card_Ωv_false_add_true F i
    have hsumR : ((F.Ωv i false).card : ℝ) + ((F.Ωv i true).card : ℝ) =
        ((F.Ω i).card : ℝ) := by exact_mod_cast hsum
    have hfalse : ((F.Ωv i false).card : ℝ) ≥ (1 / 2 + recip P₂ k) * ((F.Ω i).card : ℝ) := by
      dsimp [θ] at hle
      linarith
    unfold Approximates
    have hfilt : (F.Ω i).filter (fun x => C0.bit (utpInput k x i) = F.B i x) =
        F.Ωv i false := by
      ext x
      rw [PredFamily.Ωv]
      simp only [Finset.mem_filter]
      rw [constCircuit_bit_false]
      constructor
      · rintro ⟨hx, hb⟩; exact ⟨hx, hb.symm⟩
      · rintro ⟨hx, hb⟩; exact ⟨hx, hb.symm⟩
    rw [hfilt]
    simpa using hfalse
  have hcardB0 : ((B0.card : ℕ) : ℝ) < recip Pfrac k * ((F.S k).card : ℝ) := by
    let T : Finset (List Bool) := (F.S k).filter
      (fun i => Approximates (F.Ω i) (F.B i)
        (fun x => C1.bit (utpInput k x i)) (recip P₂ k))
    have hsub : B0 ⊆ T := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hB0_approx i hi⟩
    have hcle : B0.card ≤ T.card := Finset.card_le_card hsub
    have hlt : (T.card : ℝ) < recip Pfrac k * ((F.S k).card : ℝ) := by
      have hnot := hNo1
      simp [AtLeastFraction] at hnot
      exact hnot
    have hleR : ((B0.card : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcle
    linarith
  have hcardB1 : ((B1.card : ℕ) : ℝ) < recip Pfrac k * ((F.S k).card : ℝ) := by
    let T : Finset (List Bool) := (F.S k).filter
      (fun i => Approximates (F.Ω i) (F.B i)
        (fun x => C0.bit (utpInput k x i)) (recip P₂ k))
    have hsub : B1 ⊆ T := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hB1_approx i hi⟩
    have hcle : B1.card ≤ T.card := Finset.card_le_card hsub
    have hlt : (T.card : ℝ) < recip Pfrac k * ((F.S k).card : ℝ) := by
      have hnot := hNo0
      simp [AtLeastFraction] at hnot
      exact hnot
    have hleR : ((B1.card : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcle
    linarith
  let Good : Finset (List Bool) := (F.S k).filter
    (fun i => ∀ v : Bool, ((F.Ωv i v).card : ℝ) > θ i)
  let Bad : Finset (List Bool) := (F.S k).filter
    (fun i => ¬ (∀ v : Bool, ((F.Ωv i v).card : ℝ) > θ i))
  have hBad_sub : Bad ⊆ B0 ∪ B1 := by
    intro i hi
    have hiS : i ∈ F.S k := (Finset.mem_filter.mp hi).1
    have hnot : ¬ (∀ v : Bool, ((F.Ωv i v).card : ℝ) > θ i) := (Finset.mem_filter.mp hi).2
    by_cases h0 : ((F.Ωv i false).card : ℝ) > θ i
    · have h1 : ¬ ((F.Ωv i true).card : ℝ) > θ i := by
        intro h1
        exact hnot (by intro v; cases v <;> assumption)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hiS, h1⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hiS, h0⟩))
  have hBad_card : Bad.card ≤ B0.card + B1.card := by
    calc Bad.card ≤ (B0 ∪ B1).card := Finset.card_le_card hBad_sub
      _ ≤ B0.card + B1.card := Finset.card_union_le B0 B1
  have hBad_lt : ((Bad.card : ℕ) : ℝ) < recip P₁ k * ((F.S k).card : ℝ) := by
    have hRec : (2 : ℝ) * recip Pfrac k = recip P₁ k := by
      have hPpos : (0 : ℝ) < ((P₁.eval k : ℕ) : ℝ) := by
        have h : (0 : ℕ) < P₁.eval k := hP₁ k
        exact_mod_cast h
      have hPne : ((P₁.eval k : ℕ) : ℝ) ≠ 0 := ne_of_gt hPpos
      simp [Pfrac, recip, Polynomial.eval_mul]
      field_simp [hPne]
    have hsum_lt : ((B0.card : ℕ) : ℝ) + ((B1.card : ℕ) : ℝ) <
        2 * (recip Pfrac k * ((F.S k).card : ℝ)) := by linarith
    have hleR : ((Bad.card : ℕ) : ℝ) ≤ ((B0.card : ℕ) : ℝ) + ((B1.card : ℕ) : ℝ) := by
      exact_mod_cast hBad_card
    calc ((Bad.card : ℕ) : ℝ) ≤ ((B0.card : ℕ) : ℝ) + ((B1.card : ℕ) : ℝ) := hleR
      _ < 2 * (recip Pfrac k * ((F.S k).card : ℝ)) := hsum_lt
      _ = recip P₁ k * ((F.S k).card : ℝ) := by
        rw [show 2 * (recip Pfrac k * ((F.S k).card : ℝ)) =
            (2 * recip Pfrac k) * ((F.S k).card : ℝ) by ring, hRec]
  have hcard_split : Good.card + Bad.card = (F.S k).card := by
    simpa [Good, Bad] using Finset.card_filter_add_card_filter_not (s := F.S k)
      (p := fun i => ∀ v : Bool, ((F.Ωv i v).card : ℝ) > θ i)
  have hGood : ((Good.card : ℕ) : ℝ) ≥ (1 - recip P₁ k) * ((F.S k).card : ℝ) := by
    have hsR : ((Good.card : ℕ) : ℝ) + ((Bad.card : ℕ) : ℝ) = ((F.S k).card : ℝ) := by
      exact_mod_cast hcard_split
    linarith
  simpa [AtLeastFraction, Good, θ] using hGood

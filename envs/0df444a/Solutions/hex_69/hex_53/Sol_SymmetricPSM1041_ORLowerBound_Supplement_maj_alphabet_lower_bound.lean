-- Prove2me | solution 1 for SymmetricPSM1041.ORLowerBound.Supplement.maj_alphabet_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-13T03:41:20.289625+00:00
-- url     : https://prove2.me/submissions/e31f0eaf-3adf-4dbb-a8db-4881b23aea80

-- Lean formalization by OpenAI Codex for Barry Zhou.
import Mathlib
import Definitions.hex_8b.hex_ba.Def_SymmetricPSM1041_ORLowerBound_CostsRestrictions
import Definitions.hex_ad.hex_0f.Def_SymmetricPSM1041_ORLowerBound_Supplement_ExplicitFunctions
import Theorems.hex_85.hex_7b.Thm_SymmetricPSM1041_ORLowerBound_Supplement_generalized_agreement_lemma

open SymmetricPSM1041.ORLowerBound SymmetricPSM1041.ORLowerBound.Supplement
open Finset
open scoped Classical

namespace WeightPlateau
set_option maxHeartbeats 1700000

def bits {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ S)

lemma wt {n : ℕ} (S : Finset (Fin n)) : ShallowSym.weight (bits S) = S.card := by
  unfold ShallowSym.weight
  congr 1
  ext i
  simp [bits]

/-- A change of output at p followed by a monochromatic interval of length ℓ. -/
theorem plateau (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n p ℓ : ℕ), 1 ≤ p → 1 ≤ ℓ → p + ℓ ≤ n →
    a * Real.sqrt p ≤ ℓ → ∀ (f : (Fin n → Bool) → Bool) (b : Bool),
    (∀ S : Finset (Fin n), S.card = p → f (bits S) ≠ b) →
    (∀ S : Finset (Fin n), p < S.card → S.card ≤ p + ℓ → f (bits S) = b) →
    ∀ P : PSM (Fin n), PerfectCorrect P f → SupportPrivate P f →
    ∃ i : Fin n, c * Real.sqrt p ≤ ((localAlphabet P i).card : ℝ) := by
  classical
  obtain ⟨c,hc,hagree⟩ := generalized_agreement_lemma a ha
  refine ⟨c,hc,?_⟩
  intro n p ℓ hp hℓ hn hlen f b edge flat P correct priv
  let A := fun i => (localAlphabet P i).card
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨z,_,hz⟩ := exists_mem_eq_sup _ hne A
  have he (i : Fin n) : Nonempty (↥(localAlphabet P i) ↪ Fin (A z)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_fin, ← hz]
    exact le_sup (f := A) (mem_univ i)
  let enc (i : Fin n) := Classical.choice (he i)
  let B := fun j : Fin ℓ => Iic (⟨p + j.val, by omega⟩ : Fin n)
  have hcard (j : Fin ℓ) : (B j).card = p + (j.val + 1) := by
    rw [show B j = Iic (⟨p + j.val, by omega⟩ : Fin n) by rfl, Fin.card_Iic]
    exact Nat.add_assoc _ _ _
  have hmono : StrictMono B := by
    intro j k hjk
    have hjk' : j.val < k.val := hjk
    apply lt_of_le_of_ne
    · exact Iic_subset_Iic.mpr (show (⟨p+j.val,by omega⟩ : Fin n) ≤
        ⟨p+k.val,by omega⟩ from Nat.add_le_add_left hjk'.le _)
    · intro heq
      have h := congrArg Finset.card heq
      rw [hcard, hcard] at h
      omega
  -- Support privacy lets us realize one common transcript on the entire interval.
  let S₀ := B ⟨0,by omega⟩
  let r₀ : Fin P.seedCount := ⟨0,P.seedCount_pos⟩
  let v := transcript P (bits S₀) r₀
  have h₀ : f (bits S₀) = b := by
    apply flat <;> unfold S₀ <;> rw [hcard] <;> omega
  have hr (S : Finset (Fin n)) : ∃ r : Fin P.seedCount,
      f (bits S) = b → transcript P (bits S) r = v := by
    by_cases h : f (bits S) = b
    · have hv : v ∈ transcriptSupport P (bits S) := by
        rw [priv (bits S) (bits S₀) (h.trans h₀.symm)]
        exact ⟨r₀,rfl⟩
      obtain ⟨r,heq⟩ := hv
      exact ⟨r,fun _ => heq⟩
    exact ⟨r₀,fun h' => (h h').elim⟩
  choose seed hseed using hr
  let alt (S : Finset (Fin n)) (i : Fin n) : ↥(localAlphabet P i) :=
    ⟨(P.message i false (seed S)).val, mem_image.mpr ⟨(false,seed S),mem_univ _,rfl⟩⟩
  let α := fun (S : Finset (Fin n)) (i : Fin n) (_ : i ∈ S) => enc i (alt S i)
  refine ⟨z, ?_⟩
  have hh := hagree n p hp (by omega) (Fin (A z)) α ℓ hlen B hmono hcard
  rw [Fintype.card_fin] at hh
  apply hh
  intro j k hjk
  let T := B j
  let S := B k
  have hT : T.card = p + (j.val + 1) := hcard j
  have hS : S.card = p + (k.val + 1) := hcard k
  have hjk' : j.val < k.val := hjk
  have hsub : T ⊆ S := (hmono hjk).le
  let D := univ.filter fun i : Fin n =>
    ∃ (h : i ∈ T) (h' : i ∈ S), α T i h ≠ α S i h'
  suffices h : p < D.card by
    refine lt_of_lt_of_le h (card_le_card ?_)
    intro i hi
    simp only [D,mem_filter,T,S] at hi ⊢
    exact hi
  by_contra! hd
  -- Remove exactly |T|-p common coordinates where the alternative messages agree.
  have hav : T.card - p ≤ (T \ D).card := by
    have := card_le_card_sdiff_add_card (s := T) (t := D)
    omega
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hav
  have huT : U ⊆ T := fun _ h => (mem_sdiff.mp (hU h)).1
  have huS : U ⊆ S := huT.trans hsub
  have hvt := hseed T (flat T (by omega) (by omega))
  have hvs := hseed S (flat S (by omega) (by omega))
  have same : transcript P (bits (T \ U)) (seed T) =
      transcript P (bits (S \ U)) (seed S) := by
    funext i
    by_cases hi : i ∈ U
    · have eq : enc i (alt T i) = enc i (alt S i) := by
        by_contra h
        exact (mem_sdiff.mp (hU hi)).2
          (mem_filter.mpr ⟨mem_univ _,huT hi,huS hi,h⟩)
      apply Subtype.ext
      simpa [transcript,bits,hi,alt] using congrArg Subtype.val ((enc i).injective eq)
    · simpa [transcript,bits,hi] using congrFun (hvt.trans hvs.symm) i
  have hout := congrArg P.decode same
  rw [correct, correct] at hout
  exact edge (T \ U) (by rw [card_sdiff_of_subset huT]; omega)
    (hout.trans (flat (S \ U) (by rw [card_sdiff_of_subset huS]; omega)
      (by rw [card_sdiff_of_subset huS]; omega)))

end WeightPlateau

open WeightPlateau

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ P : PSM (Fin n), PerfectCorrect P (majFunction n) →
        SupportPrivate P (majFunction n) →
        ∃ i : Fin n, c * Real.sqrt n ≤ ((localAlphabet P i).card : ℝ) := by
  obtain ⟨c,hc,H⟩ := plateau 1 (by norm_num)
  refine ⟨c/2,by positivity,4,by norm_num,?_⟩
  intro n hn P corr priv
  let p := (n+1)/2-1
  have hp : 1 ≤ p := by unfold p; omega
  have hi : p ≤ n-p := by unfold p; omega
  have hlen : 1 * Real.sqrt p ≤ ↑(n-p) := by
    rw [one_mul]
    exact (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hp))).trans (by exact_mod_cast hi)
  obtain ⟨i,h⟩ := H n p (n-p) hp (by omega) (by omega) hlen (majFunction n) true
    (by intro S he; simp only [majFunction,wt,he]; unfold p; simp [show ¬ n ≤ 2*((n+1)/2-1) by omega])
    (by intro S hl hu; unfold p at hl; simp [majFunction,wt,show n ≤ 2*S.card by omega])
    P corr priv
  have hnp : (n:ℝ) ≤ 4 * (p:ℝ) := by exact_mod_cast (show n ≤ 4*p by unfold p; omega)
  have hs := Real.sqrt_le_sqrt hnp
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at hs
  refine ⟨i,le_trans ?_ h⟩
  linarith only [mul_le_mul_of_nonneg_left hs hc.le]

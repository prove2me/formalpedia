-- Prove2me | solution 1 for OpenProblems.QEDE018.WindowCount.tileProb_le_allWitness_add_window
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:45:02.031174+00:00
-- url     : https://prove2.me/submissions/667a69a0-6963-41f9-a32f-ec68c9266f94

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window
import Theorems.hex_7f.hex_2f.Thm_OpenProblems_QEDE018_WindowCount_square_witness_or_partition
import Theorems.hex_25.hex_39.Thm_OpenProblems_QEDE018_WindowCount_partitionCount_le
import Theorems.hex_5e.hex_51.Thm_OpenProblems_QEDE018_WindowCount_monoOn_card

/-!
A finite window in a plane tiling supplies either a periodic witness or a monochromatic
partition of the edge slots of its support. Counting these events on each fixed
support gives the window error term.
-/

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
open Classical

/-- Increasing enumeration, fixed once for each support. -/
private noncomputable def coverEmbedding {n m : ℕ} (A : Finset (Fin n)) (hA : A.card = m) :
    Fin m ↪ Fin n := (A.orderEmbOfFin hA).toEmbedding

private def squareLabel {n : ℕ} (f : ℤ × ℤ → Fin n) (i : ℕ)
    (p : Cell (2*i+1)) : Fin n :=
  f ((p.1.val : ℤ) - i, (p.2.val : ℤ) - i)

private noncomputable def squareSupport {n : ℕ} (f : ℤ × ℤ → Fin n) (i : ℕ) :
    Finset (Fin n) := Finset.univ.image (squareLabel f i)

private theorem squareSupport_pos {n : ℕ} (f : ℤ × ℤ → Fin n) (i : ℕ) :
    1 ≤ (squareSupport f i).card := by
  apply Finset.card_pos.mpr
  let p : Cell (2*i+1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  exact ⟨squareLabel f i p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩

private theorem squareSupport_zero {n : ℕ} (f : ℤ × ℤ → Fin n) :
    (squareSupport f 0).card = 1 := by
  classical
  apply le_antisymm
  · unfold squareSupport
    exact Finset.card_image_le.trans (by simp)
  · exact squareSupport_pos f 0

private theorem squareSupport_card {n : ℕ} (f : ℤ × ℤ → Fin n) (i : ℕ) :
    (squareSupport f i).card ≤ area i := by
  classical
  unfold squareSupport area
  exact Finset.card_image_le.trans (by simp [pow_two])

private def shiftCell {k : ℕ} (p : Cell (2*k+1)) : Cell (2*(k+1)+1) :=
  (⟨p.1.val+1, by have := p.1.isLt; omega⟩,
   ⟨p.2.val+1, by have := p.2.isLt; omega⟩)

private theorem shiftCell_inside {k : ℕ} (p : Cell (2*k+1)) :
    inside (shiftCell p) := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  dsimp [inside, shiftCell]
  omega

private theorem shiftCell_label {n k : ℕ} (f : ℤ × ℤ → Fin n)
    (p : Cell (2*k+1)) :
    squareLabel f (k+1) (shiftCell p) = squareLabel f k p := by
  unfold squareLabel
  congr 1
  apply Prod.ext <;> simp [shiftCell]

private theorem squareSupport_subset {n : ℕ} (f : ℤ × ℤ → Fin n) (k : ℕ) :
    squareSupport f k ⊆ squareSupport f (k+1) := by
  classical
  intro s hs
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨shiftCell p, Finset.mem_univ _, (shiftCell_label f p).trans hp⟩

/-- At least one increment has relative size at most the logarithmic average. -/
private theorem logSelection {R : ℕ} (hR : 1 ≤ R) (m : ℕ → ℕ)
    (hm : ∀ k, 1 ≤ m k) (hz : m 0 = 1) (hMono : ∀ k, m k ≤ m (k+1))
    (hM : m R ≤ area R) :
    ∃ k < R, m (k+1) - m k ≤ allowance R (m (k+1)) := by
  classical
  have hp (k : ℕ) : (0 : ℝ) < m k := by exact_mod_cast (hm k)
  have hlog (k : ℕ) :
      ((m (k+1) : ℝ) - m k) / m (k+1) ≤
        Real.log (m (k+1) : ℝ) - Real.log (m k : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hp k) (hp (k+1)))
    rw [Real.log_div (ne_of_gt (hp k)) (ne_of_gt (hp (k+1)))] at h
    rw [sub_div, div_self (ne_of_gt (hp (k+1)))]
    linarith
  by_contra H
  have hstep (k : ℕ) (hk : k < R) :
      boundaryRate R < Real.log (m (k+1) : ℝ) - Real.log (m k : ℝ) := by
    have hc : ¬ m (k+1) - m k ≤ allowance R (m (k+1)) :=
      fun h => H ⟨k, hk, h⟩
    have hd : boundaryRate R * (m (k+1) : ℝ) < (m (k+1) - m k : ℕ) := by
      by_contra H'
      exact hc (Nat.le_floor (le_of_not_gt H'))
    rw [Nat.cast_sub (hMono k)] at hd
    exact (lt_of_lt_of_le ((lt_div_iff₀ (hp (k+1))).mpr hd) (hlog k))
  have hb (i : ℕ) (hi : i ≤ R) :
      (i : ℝ) * boundaryRate R ≤ Real.log (m i : ℝ) := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      have hx := hstep i (by omega)
      have hy := ih (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  have hstrict : (R : ℝ) * boundaryRate R < Real.log (m R : ℝ) := by
    have h := hstep (R-1) (by omega)
    have h' := hb (R-1) (by omega)
    have he : R-1+1 = R := by omega
    rw [he] at h
    have hc : ((R-1 : ℕ) : ℝ) + 1 = R := by
      rw [← Nat.cast_succ]
      exact congrArg (fun j : ℕ => (j : ℝ)) he
    calc
      (R : ℝ) * boundaryRate R =
          ((R-1 : ℕ) : ℝ) * boundaryRate R + boundaryRate R := by
            rw [← hc, add_mul, one_mul]
      _ < Real.log (m R : ℝ) := by linarith
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hupper := Real.log_le_log (hp R) (show (m R : ℝ) ≤ area R by exact_mod_cast hM)
  unfold boundaryRate at hstrict
  have he : (R : ℝ) * (Real.log (area R : ℝ) / (R : ℝ)) = Real.log (area R : ℝ) := by
    field_simp
  rw [he] at hstrict
  exact (not_lt_of_ge hupper) hstrict

/-- Select a window with a small set of labels missing from its interior. -/
private theorem selectedSquare {c n R : ℕ} (hR : 1 ≤ R) (T : Tuple c n) (ht : Tiles T) :
    ∃ (m : ℕ) (A : Finset (Fin n)) (hA : A.card = m) (L : ℕ)
      (g : Cell L → Fin m), 1 ≤ m ∧ m ≤ area R ∧ 1 ≤ L ∧ Function.Surjective g ∧
        squareMatches T (coverEmbedding A hA) g ∧ fringe g ≤ allowance R m := by
  classical
  obtain ⟨f, hf⟩ := ht
  let m (k : ℕ) := (squareSupport f k).card
  obtain ⟨k, hk, hsmall⟩ := logSelection hR m (squareSupport_pos f)
    (squareSupport_zero f) (fun i => Finset.card_le_card (squareSupport_subset f i))
    (squareSupport_card f R)
  let A := squareSupport f (k+1)
  let e := A.orderIsoOfFin rfl
  let g (p : Cell (2*(k+1)+1)) : Fin A.card :=
    e.symm ⟨squareLabel f (k+1) p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  have hdecode (p : Cell (2*(k+1)+1)) :
      coverEmbedding A rfl (g p) = squareLabel f (k+1) p := by
    change (e (g p)).val = _
    simp [g]
  refine ⟨A.card, A, rfl, 2*(k+1)+1, g, squareSupport_pos f _, ?_,
    by omega, ?_, ?_, ?_⟩
  · have h := squareSupport_card f (k+1)
    apply h.trans
    unfold area
    exact Nat.pow_le_pow_left (by omega) _
  · intro s
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (e s).property
    refine ⟨p, e.injective ?_⟩
    apply Subtype.ext
    simpa [coverEmbedding, e] using (hdecode p).trans hp
  · intro p q
    rw [hdecode p, hdecode q]
    constructor
    · rintro ⟨hx, hy⟩
      have he : (q.1.val : ℤ) - (k+1 : ℕ) =
          (p.1.val : ℤ) - (k+1 : ℕ) + 1 := by omega
      have hv : (q.2.val : ℤ) = p.2.val := by rw [hy]
      unfold squareLabel
      rw [he, hv]
      exact (hf ((p.1.val : ℤ) - (k+1 : ℕ)) ((p.2.val : ℤ) - (k+1 : ℕ))).1
    · rintro ⟨hy, hx⟩
      have he : (q.2.val : ℤ) - (k+1 : ℕ) =
          (p.2.val : ℤ) - (k+1 : ℕ) + 1 := by omega
      have hv : (q.1.val : ℤ) = p.1.val := by rw [hx]
      unfold squareLabel
      rw [he, hv]
      exact (hf ((p.1.val : ℤ) - (k+1 : ℕ)) ((p.2.val : ℤ) - (k+1 : ℕ))).2
  · let B := squareSupport f k
    let H := {s : Fin A.card // ¬ ∃ p : Cell (2*(k+1)+1), inside p ∧ g p = s}
    have hB : B ⊆ A := squareSupport_subset f k
    let encode (s : H) : ↑(A \ B) := ⟨e s.val, by
      refine Finset.mem_sdiff.mpr ⟨(e s.val).property, ?_⟩
      intro hs
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hs
      apply s.property
      refine ⟨shiftCell p, shiftCell_inside p, e.injective ?_⟩
      apply Subtype.ext
      change coverEmbedding A rfl (g (shiftCell p)) = (e s.val).val
      exact (hdecode _).trans ((shiftCell_label f p).trans hp)⟩
    have hinj : Function.Injective encode := by
      intro s t he
      apply Subtype.ext
      apply e.injective
      apply Subtype.ext
      exact congrArg (fun x : ↑(A \ B) => (x : Fin n)) he
    have hcount := Nat.card_le_card_of_injective encode hinj
    change Nat.card H ≤ allowance R A.card
    calc
      Nat.card H ≤ Nat.card ↑(A \ B) := hcount
      _ = A.card - B.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_sdiff_of_subset hB]
      _ ≤ allowance R A.card := hsmall

private theorem coverSumCard {m : ℕ} {Q : Blocks m} (hp : part Q) :
    ∑ B ∈ Q, B.card = 4*m := by
  classical
  have hd : (Q : Set (Finset (Slot m))).PairwiseDisjoint id := by
    intro B hB C hC hne
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨K, _, hu⟩ := hp.2 z
    exact hne ((hu B ⟨hB,hz⟩).trans (hu C ⟨hC,hw⟩).symm)
  have hu : Q.biUnion id = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨B, hB, _⟩ := hp.2 z
    exact ⟨B,hB⟩
  change (∑ B ∈ Q, (id B).card) = _
  rw [← Finset.card_biUnion hd, hu]
  simp [Fintype.card_prod, Nat.mul_comm]

/-- The total excess of a partition cannot exceed the number of slots. -/
private theorem coverExcessLe {m : ℕ} {Q : Blocks m} (hp : part Q) :
    excess Q ≤ 4*m := by
  rw [excess, ← coverSumCard hp]
  exact Finset.sum_le_sum fun B _ => Nat.sub_le _ _

private theorem coverRankBound {m D e : ℕ} {Q : Blocks m}
    (hq : admissible Q D e) : 2 * Q.card + e ≤ 4*m + 4*D := by
  classical
  have hsum : ∑ B ∈ Q, (B.card + if B.card = 1 then 1 else 0) =
      ∑ B ∈ Q, (2 + (B.card - 2)) := by
    apply Finset.sum_congr rfl
    intro B hB
    have hb := Finset.card_pos.mpr (hq.1.1 B hB)
    split <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, coverSumCard hq.1] at hsum
  change 4*m + singles Q = Q.card * 2 + excess Q at hsum
  have hs := hq.2.1
  have he := hq.2.2.1
  omega

private theorem coverMonoBound {c n m D e : ℕ} (hc : 1 ≤ c) (hmn : m ≤ n)
    (φ : Fin m ↪ Fin n) {Q : Blocks m} (hq : admissible Q D e) :
    tupleProb c n (fun T => monoOn T φ Q) ≤
      (c : ℝ) ^ (2*D) / ((c : ℝ) ^ (2*m) * Real.sqrt (c : ℝ) ^ e) := by
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  have hC : 1 ≤ Real.sqrt (c : ℝ) := by
    simpa using Real.sqrt_le_sqrt hc'
  have hCpos : 0 < Real.sqrt (c : ℝ) := lt_of_lt_of_le zero_lt_one hC
  have hsq := Real.sq_sqrt (show 0 ≤ (c : ℝ) by positivity)
  unfold tupleProb
  rw [monoOn_card φ Q hq.1, Nat.cast_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = Real.sqrt (c : ℝ) ^ (2*(4*(n-m)+Q.card) + 2*(2*m) + e) := by
      simp only [pow_add, pow_mul, hsq]
      ring
    _ ≤ Real.sqrt (c : ℝ) ^ (2*(2*D)+2*(4*n)) := by
      apply pow_le_pow_right₀ hC
      have hr := coverRankBound hq
      omega
    _ = _ := by simp only [pow_add, pow_mul, hsq]

private theorem coverSupportCard (n m : ℕ) :
    Nat.card {A : Finset (Fin n) // A.card = m} = n.choose m := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : (Finset.univ.filter fun A : Finset (Fin n) => A.card = m) =
      (Finset.univ : Finset (Fin n)).powersetCard m := by
    ext A
    simp
  rw [he, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Uniform bound on the union sum for a given support size, allowance and excess. -/
private theorem coverStratumBound {c n m D e : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m)
    {l : ℝ} (hl : 0 ≤ l) (hn : (n : ℝ) ≤ l * (c : ℝ)^2) :
    (∑ A : {A : Finset (Fin n) // A.card = m},
      ∑ Q : {Q : Blocks m // admissible Q D e},
        tupleProb c n (fun T => monoOn T (coverEmbedding A.1 A.2) Q.1)) ≤
      stratum l c m D e := by
  classical
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hspos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2 hcpos
  by_cases hmn : m ≤ n
  · calc
      _ ≤ ∑ _A : {A : Finset (Fin n) // A.card = m},
          ∑ _Q : {Q : Blocks m // admissible Q D e},
            (c : ℝ) ^ (2*D) / ((c : ℝ) ^ (2*m) * Real.sqrt (c : ℝ)^e) :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun Q _ =>
          coverMonoBound hc hmn (coverEmbedding A.1 A.2) Q.2
      _ = (n.choose m : ℝ) * (Nat.card {Q : Blocks m // admissible Q D e} : ℝ) *
            ((c : ℝ) ^ (2*D) / ((c : ℝ) ^ (2*m) * Real.sqrt (c : ℝ)^e)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          coverSupportCard, mul_assoc]
      _ ≤ (n.choose m : ℝ) * ((m.factorial : ℝ) * (profileBound m : ℝ) *
            (8*(m : ℝ))^(17*D+12*e)) *
            ((c : ℝ) ^ (2*D) / ((c : ℝ) ^ (2*m) * Real.sqrt (c : ℝ)^e)) := by
        gcongr
        exact_mod_cast partitionCount_le m D e hm
      _ = ((n.choose m : ℝ) * m.factorial) * ((profileBound m : ℝ) *
            (8*(m : ℝ))^(17*D+12*e) *
            ((c : ℝ) ^ (2*D) / ((c : ℝ) ^ (2*m) * Real.sqrt (c : ℝ)^e))) := by ring
      _ ≤ (l * (c : ℝ)^2)^m * ((profileBound m : ℝ) *
            (8*(m : ℝ))^(17*D+12*e) *
            ((c : ℝ) ^ (2*D) / ((c : ℝ) ^ (2*m) * Real.sqrt (c : ℝ)^e))) := by
        gcongr
        calc
          (n.choose m : ℝ) * m.factorial ≤ (n : ℝ)^m := by
            exact_mod_cast (show n.choose m * m.factorial ≤ n^m by
              have heq := Nat.descFactorial_eq_factorial_mul_choose n m
              rw [mul_comm, ← heq]
              exact Nat.descFactorial_le_pow _ _)
          _ ≤ (l * (c : ℝ)^2)^m := pow_le_pow_left₀ (by positivity) hn _
      _ = stratum l c m D e := by
        unfold stratum
        rw [pow_add, pow_mul, pow_mul, mul_pow, div_pow, mul_pow, pow_mul, pow_mul]
        field_simp
        ring
  · have : IsEmpty {A : Finset (Fin n) // A.card = m} :=
      ⟨fun A => hmn (A.2 ▸ Finset.card_le_univ A.1 |>.trans_eq (Fintype.card_fin n))⟩
    have he : (Finset.univ : Finset {A : Finset (Fin n) // A.card = m}) = ∅ := by simp
    rw [he, Finset.sum_empty]
    unfold stratum
    positivity

private theorem tupleProb_indicator {c n : ℕ} (P : Tuple c n → Prop) :
    tupleProb c n P = (∑ T, if P T then (1 : ℝ) else 0) / (c : ℝ) ^ (4*n) := by
  simp [tupleProb, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

private theorem tupleProb_union {c n : ℕ} (P U V : Tuple c n → Prop)
    (h : ∀ T, P T → U T ∨ V T) :
    tupleProb c n P ≤ tupleProb c n U + tupleProb c n V := by
  simp only [tupleProb_indicator, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro T _
  by_cases hp : P T
  · rcases h T hp with hu | hv
    · by_cases hv : V T <;> simp [hp, hu, hv]
    · by_cases hu : U T <;> simp [hp, hu, hv]
  · by_cases hu : U T <;> by_cases hv : V T <;> simp [hp, hu, hv]

/-- Pointwise coverage by a finite family bounds the normalized count by the sum. -/
private theorem tupleProb_cover {c n : ℕ} {ι : Type*} (s : Finset ι)
    (P : Tuple c n → Prop) (U : ι → Tuple c n → Prop)
    (h : ∀ T, P T → ∃ i ∈ s, U i T) :
    tupleProb c n P ≤ ∑ i ∈ s, tupleProb c n (U i) := by
  simp only [tupleProb_indicator, ← Finset.sum_div, Finset.sum_comm (s := s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro T _
  by_cases hp : P T
  · obtain ⟨i, hi, hu⟩ := h T hp
    simpa only [if_pos hp, if_pos hu] using
      (Finset.single_le_sum (f := fun j => if U j T then (1 : ℝ) else 0)
        (fun j _ => by split <;> norm_num) hi)
  · rw [if_neg hp]
    exact Finset.sum_nonneg fun j _ => by split <;> norm_num

/-- Some support of size `m` carries a monochromatic admissible partition. -/
private def partitionEvent {c n : ℕ} (m D e : ℕ) (T : Tuple c n) : Prop :=
  ∃ (A : {A : Finset (Fin n) // A.card = m}) (Q : {Q : Blocks m // admissible Q D e}),
    monoOn T (coverEmbedding A.1 A.2) Q.1

private theorem partitionEvent_le {c n m D e : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m)
    {l : ℝ} (hl : 0 ≤ l) (hn : (n : ℝ) ≤ l * (c : ℝ)^2) :
    tupleProb c n (partitionEvent m D e) ≤ stratum l c m D e := by
  apply le_trans _ (coverStratumBound hc hm hl hn)
  let U (A : {A : Finset (Fin n) // A.card = m}) (T : Tuple c n) :=
    ∃ Q : {Q : Blocks m // admissible Q D e}, monoOn T (coverEmbedding A.1 A.2) Q.1
  apply (tupleProb_cover Finset.univ _ U ?_).trans
  · apply Finset.sum_le_sum
    intro A _
    exact tupleProb_cover (Finset.univ : Finset {Q : Blocks m // admissible Q D e}) (U A) (fun Q T => monoOn T (coverEmbedding A.1 A.2) Q.1)
      fun T ⟨Q, hQ⟩ => ⟨Q, Finset.mem_univ _, hQ⟩
  · exact fun T ⟨A, hA⟩ => ⟨A, Finset.mem_univ _, hA⟩

/-- The two contributions distinguish a positive fringe from a zero fringe with excess. -/
private def windowEvent {c n : ℕ} (R m : ℕ) (T : Tuple c n) : Prop :=
  (1 ≤ allowance R m ∧ ∃ e ∈ Finset.Icc 0 (4*m), partitionEvent m (allowance R m) e T) ∨
    ∃ e ∈ Finset.Icc 2 (4*m), partitionEvent m 0 e T

private theorem admissible_mono_bound {m d D e : ℕ} {Q : Blocks m}
    (h : admissible Q d e) (hle : d ≤ D) : admissible Q D e := by
  obtain ⟨hp, hs, he, r, u, hr, hb⟩ := h
  exact ⟨hp, by omega, he, r, u, by omega, hb⟩

private theorem tiles_covered {c n R : ℕ} (hR : 1 ≤ R) (T : Tuple c n) (ht : Tiles T) :
    HasSmallWitness T n ∨ ∃ m ∈ Finset.Icc 1 (area R), windowEvent R m T := by
  obtain ⟨m, A, hA, L, g, hm, hmR, hL, hg, hmatch, hd⟩ := selectedSquare hR T ht
  rcases square_witness_or_partition hm hL T (coverEmbedding A hA) g hg hmatch with hw | hp
  · left
    have hmn : m ≤ n := by simpa only [← hA, Fintype.card_fin] using A.card_le_univ
    exact ⟨m, hm, hmn, coverEmbedding A hA, hw⟩
  · obtain ⟨Q, hQ, hmono, hpos⟩ := hp
    refine Or.inr ⟨m, Finset.mem_Icc.mpr ⟨hm, hmR⟩, ?_⟩
    have he := coverExcessLe hQ.1
    by_cases h : 1 ≤ fringe g
    · exact Or.inl ⟨h.trans hd, excess Q, Finset.mem_Icc.mpr ⟨Nat.zero_le _, he⟩,
        ⟨A, hA⟩, ⟨Q, admissible_mono_bound hQ hd⟩, hmono⟩
    · have hz : fringe g = 0 := by omega
      exact Or.inr ⟨excess Q, Finset.mem_Icc.mpr ⟨hpos.resolve_left h, he⟩,
        ⟨A, hA⟩, ⟨Q, hz ▸ hQ⟩, hmono⟩

private theorem windowEvent_le {c n m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (R : ℕ)
    {l : ℝ} (hl : 0 ≤ l) (hn : (n : ℝ) ≤ l * (c : ℝ)^2) :
    tupleProb c n (windowEvent R m) ≤
      (if 1 ≤ allowance R m then
        ∑ e ∈ Finset.Icc 0 (4*m), stratum l c m (allowance R m) e else 0) +
      ∑ e ∈ Finset.Icc 2 (4*m), stratum l c m 0 e := by
  apply (tupleProb_union _ _ _ (fun _ h => (h : _ ∨ _))).trans
  apply add_le_add
  · split_ifs with hd
    · apply (tupleProb_cover _ _ (fun e => partitionEvent m (allowance R m) e)
        (fun _ h => h.2)).trans
      exact Finset.sum_le_sum fun _ _ => partitionEvent_le hc hm hl hn
    · simp [tupleProb_indicator, hd]
  · apply (tupleProb_cover _ _ (fun e => partitionEvent m 0 e) (fun _ h => h)).trans
    exact Finset.sum_le_sum fun _ _ => partitionEvent_le hc hm hl hn

/-- A tiling yields a periodic witness or a monochromatic partition in a selected square. -/
theorem tileProb_le_allWitness_add_window (c n R : ℕ) (hc : 1 ≤ c)
    (hR : 1 ≤ R) (l : ℝ) (hl : 0 ≤ l) (hn : (n : ℝ) ≤ l * (c : ℝ) ^ 2) :
    tileProb c n ≤ witProb c n n + windowBound l c R := by
  apply (tupleProb_union Tiles (fun T => HasSmallWitness T n) _
    (tiles_covered hR)).trans
  apply add_le_add (le_refl _)
  apply (tupleProb_cover _ _ (windowEvent R) (fun _ h => h)).trans
  exact Finset.sum_le_sum fun m hm =>
    windowEvent_le hc (Finset.mem_Icc.mp hm).1 R hl hn

end OpenProblems.QEDE018.WindowCount

open OpenProblems.QEDE018 OpenProblems.QEDE018.WindowCount in
theorem solution (c n R : ℕ) (hc : 1 ≤ c)
    (hR : 1 ≤ R) (l : ℝ) (hl : 0 ≤ l) (hn : (n : ℝ) ≤ l * (c : ℝ) ^ 2) :
    tileProb c n ≤ witProb c n n + windowBound l c R :=
  tileProb_le_allWitness_add_window c n R hc hR l hl hn

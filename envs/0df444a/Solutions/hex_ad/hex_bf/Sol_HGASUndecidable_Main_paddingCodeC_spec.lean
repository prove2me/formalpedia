-- Prove2me | solution 1 for HGASUndecidable.Main.paddingCodeC_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-04T07:01:50.04205+00:00
-- url     : https://prove2.me/submissions/1975e629-3872-4534-a9c7-2bdd98ee47e3

import Definitions.hex_c1.hex_5f.Def_HGASUndecidable_Main_CanonicalCodes

open Filter Topology MeasureTheory
open scoped BigOperators

namespace HGASUndecidable.Main

/-- Reading an exponent list back as a monomial. -/
private noncomputable def ofList (n : ℕ) (l : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin n => l[j.val]?.getD 0)

private theorem ofList_ofFn {n : ℕ} (m : Fin n →₀ ℕ) : ofList n (List.ofFn (fun i : Fin n => m i)) = m := by
  ext j
  simp [ofList]

/-- The canonical term list represents the polynomial: the sum of its monomials is `p`. -/
private theorem polynomialTermsC_sum {n : ℕ} (p : QPoly n) :
    ((polynomialTermsC p).map (fun t => MvPolynomial.monomial (ofList n t.1) t.2)).sum = p := by
  unfold polynomialTermsC supportExponents
  rw [List.map_map]
  have hnd := Finset.sort_nodup (p.support.image (fun m => List.ofFn (fun i : Fin n => m i))) (· ≤ ·)
  rw [← List.sum_toFinset _ hnd, Finset.sort_toFinset]
  rw [Finset.sum_image]
  · conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
    apply Finset.sum_congr rfl
    intro m _
    simp only [Function.comp]
    rw [ofList_ofFn m]
    congr 1
    have := ofList_ofFn m
    unfold ofList at this
    rw [this]
  · intro a _ b _ hab
    have ha := ofList_ofFn a; have hb := ofList_ofFn b
    simp only at hab
    rw [← ha, ← hb, hab]

private lemma canonical_codePolys {n d : ℕ} (p : Fin n → QPoly n) :
    codePolys (n,d,(List.ofFn (fun i : Fin n =>
      (polynomialTermsC (p i)).map (fun t => (i.val,t)))).flatten) = p := by
  funext i
  have key : ∀ b : Fin n, (((polynomialTermsC (p b)).map (fun t => (b.val,t))).map
      (fun t : ℕ × List ℕ × ℚ => if t.1 = i.val then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (fun j : Fin n => t.2.1[j.val]?.getD 0)) t.2.2 else 0)).sum
      = if b = i then p b else 0 := by
    intro b
    rw [List.map_map]
    by_cases hb : b = i
    · subst hb
      have h := polynomialTermsC_sum (p b)
      unfold ofList at h
      simpa [Function.comp_def] using h
    · have hne : (b : ℕ) ≠ (i : ℕ) := fun h => hb (Fin.ext h)
      rw [if_neg hb]
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map, Function.comp_def] at hx
      obtain ⟨t, -, rfl⟩ := hx
      exact if_neg hne
  simp only [codePolys, List.map_flatten, List.sum_flatten, List.map_ofFn, Function.comp_def]
  rw [List.sum_ofFn]
  simp only [key]
  simp

private lemma paddingPolys_isHomogeneous {m n : ℕ} (h : m ≤ n) (j : ℕ)
    (H : Fin m → QPoly m) (hH : ∀ i, (H i).IsHomogeneous 3) (i : Fin n) :
    (paddingPolys h j H i).IsHomogeneous (3+2*j) := by
  have hs : (∑ k : Fin n, (MvPolynomial.X k : QPoly n) ^ 2).IsHomogeneous 2 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro k hk
    simpa using (MvPolynomial.isHomogeneous_X ℚ k).pow 2
  have hsj := hs.pow j
  rw [paddingPolys]
  split_ifs with hi
  · simpa [Nat.add_comm] using hsj.mul ((hH ⟨i.val, hi⟩).rename_isHomogeneous)
  · simpa [Nat.add_comm] using hsj.mul (((MvPolynomial.isHomogeneous_X ℚ i).pow 3).neg)

private lemma paddingCanonical_valid {m n : ℕ} (h : m ≤ n) (j : ℕ)
    (terms : List (ℕ × List ℕ × ℚ))
    (hv : ValidCode (m, 3, terms)) :
    ValidCode (n, 3+2*j, (List.ofFn (fun i : Fin n =>
      (polynomialTermsC (paddingPolys h j (codePolys (m,3,terms)) i)).map
        (fun t => (i.val,t)))).flatten) := by
  have hcan := canonical_codePolys (d := 3+2*j)
    (paddingPolys h j (codePolys (m,3,terms)))
  constructor
  · exact le_trans hv.1 h
  constructor
  · show 1 ≤ 3+2*j
    omega
  constructor
  · intro t ht
    simp only [List.mem_flatten, List.mem_ofFn] at ht
    obtain ⟨l, ⟨i, rfl⟩, ht⟩ := ht
    simp only [List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp only [polynomialTermsC, supportExponents, List.mem_map, Finset.mem_sort,
      Finset.mem_image] at hu
    obtain ⟨l, ⟨mon, hm, rfl⟩, rfl⟩ := hu
    constructor
    · exact i.isLt
    · simp
  · intro i mon hm
    rw [hcan] at hm
    have hhom : (paddingPolys h j (codePolys (m,3,terms)) i).IsHomogeneous (3+2*j) := by
      apply paddingPolys_isHomogeneous
      intro a mon hmon
      simpa [Finsupp.weight_apply] using hv.2.2.2 a mon (MvPolynomial.mem_support_iff.mpr hmon)
    simpa [Finsupp.weight_apply] using hhom (MvPolynomial.mem_support_iff.mp hm)

private lemma paddingPolys_eval {m n : ℕ} (h : m ≤ n) (j : ℕ) (H : Fin m → QPoly m) :
    evalQField (paddingPolys h j H) = padding h j (evalQField H) := by
  funext x
  ext i
  by_cases hi : i.val < m <;>
    simp [hi, evalQField, paddingPolys, padding, MvPolynomial.eval₂_rename]
  left
  rfl

private theorem paddingCode_spec_aux {m n : ℕ} (h : m ≤ n) (j : ℕ)
    (terms : List (ℕ × List ℕ × ℚ))
    (hv : ValidCode (m, 3, terms)) :
    ∃ outTerms : List (ℕ × List ℕ × ℚ),
      decodeField (paddingCodeC h j terms) = some (n, 3+2*j, outTerms) ∧
      ValidCode (n, 3+2*j, outTerms) ∧
      codeField (n, 3+2*j, outTerms) = padding h j (codeField (m, 3, terms)) := by
  let outTerms := (List.ofFn (fun i : Fin n =>
    (polynomialTermsC (paddingPolys h j (codePolys (m,3,terms)) i)).map
      (fun t => (i.val,t)))).flatten
  refine ⟨outTerms, ?_, ?_, ?_⟩
  · simp [paddingCodeC, encodePolysC, decodeField, outTerms]
  · exact paddingCanonical_valid h j terms hv
  · change evalQField (codePolys (n, 3+2*j, outTerms)) =
      padding h j (evalQField (codePolys (m, 3, terms)))
    rw [show codePolys (n, 3+2*j, outTerms) =
      paddingPolys h j (codePolys (m,3,terms)) from canonical_codePolys _]
    exact paddingPolys_eval h j _

end HGASUndecidable.Main

open HGASUndecidable.Main

theorem solution {m n : ℕ} (h : m ≤ n) (j : ℕ)
    (terms : List (ℕ × List ℕ × ℚ))
    (hv : ValidCode (m, 3, terms)) :
    ∃ outTerms : List (ℕ × List ℕ × ℚ),
      decodeField (paddingCodeC h j terms) = some (n, 3+2*j, outTerms) ∧
      ValidCode (n, 3+2*j, outTerms) ∧
      codeField (n, 3+2*j, outTerms) = padding h j (codeField (m, 3, terms)) := by
  exact paddingCode_spec_aux h j terms hv

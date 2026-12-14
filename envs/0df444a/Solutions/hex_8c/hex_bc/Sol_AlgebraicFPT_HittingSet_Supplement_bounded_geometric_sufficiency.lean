-- Prove2me | solution 1 for AlgebraicFPT.HittingSet.Supplement.bounded_geometric_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:16:32.446499+00:00
-- url     : https://prove2.me/submissions/09244a01-ef30-4fa7-b601-31db33b4abb7

import Definitions.hex_e5.hex_ce.Def_AlgebraicFPT_HittingSet_Supplement_Geometry

set_option autoImplicit false

open AlgebraicFPT.HittingSet.Supplement

namespace P2M_8cbc0a4a

open MvPolynomial

lemma mem_coordinateSpace {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℚ) :
    z ∈ coordinateSpace S ↔ ∀ x ∈ S, z x = 0 := by
  unfold coordinateSpace RSCapacity.zeroSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h x hx
    have := h (X x) ⟨x, hx, rfl⟩
    simpa using this
  · rintro h f ⟨x, hx, rfl⟩
    simpa using h x hx

lemma indicator_mem_coordinateSpace {n : ℕ} (S Q : Finset (Fin n)) :
    indicator Q ∈ coordinateSpace S ↔ Disjoint S Q := by
  rw [mem_coordinateSpace, Finset.disjoint_left]
  unfold AlgebraicFPT.HittingSet.Supplement.indicator
  apply forall₂_congr
  intro x _
  split_ifs with h <;> simp [h]

lemma indicator_mem_familyLocus {n : ℕ} (A : Finset (List (Fin n))) (Q : Finset (Fin n)) :
    indicator Q ∈ familyLocus A ↔ AvoidsQuery A Q := by
  unfold familyLocus AvoidsQuery
  simp only [Set.mem_ofPred_eq, indicator_mem_coordinateSpace]

lemma bound_succ (h q : ℕ) :
    representativeBound h (q + 1) = h * representativeBound h q + 1 := by
  unfold representativeBound
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

theorem exists_rep {n : ℕ} (h : ℕ) : ∀ (q : ℕ) (A : Finset (List (Fin n))),
    (∀ P ∈ A, (support P).card ≤ h) →
    ∃ R ⊆ A, R.card ≤ representativeBound h q ∧
      ∀ Q : Finset (Fin n), Q.card ≤ q → (AvoidsQuery R Q ↔ AvoidsQuery A Q) := by
  intro q
  induction q with
  | zero =>
    intro A _
    rcases A.eq_empty_or_nonempty with hA | ⟨P, hP⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, fun Q _ => ?_⟩
      simp [AvoidsQuery, hA]
    · refine ⟨{P}, Finset.singleton_subset_iff.mpr hP, by simp [representativeBound],
        fun Q hQ => ?_⟩
      have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hQ)
      subst hQ0
      constructor
      · rintro ⟨P', hP', hd⟩
        exact ⟨P', Finset.singleton_subset_iff.mpr hP hP', hd⟩
      · intro _
        exact ⟨P, Finset.mem_singleton_self _, Finset.disjoint_empty_right _⟩
  | succ q ih =>
    intro A hA
    rcases A.eq_empty_or_nonempty with hAe | ⟨P, hP⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, fun Q _ => ?_⟩
      simp [AvoidsQuery, hAe]
    · classical
      have hsub : ∀ x : Fin n, ∀ P' ∈ A.filter (fun P' => x ∉ support P'),
          (support P').card ≤ h :=
        fun x P' hP' => hA P' (Finset.mem_filter.mp hP').1
      choose Rx hRxsub hRxcard hRxrep using
        fun x => ih (A.filter (fun P' => x ∉ support P')) (hsub x)
      have hRsub : insert P ((support P).biUnion Rx) ⊆ A := by
        intro P' hP'
        rcases Finset.mem_insert.mp hP' with rfl | hP'
        · exact hP
        · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hP'
          exact (Finset.mem_filter.mp (hRxsub x hx)).1
      refine ⟨insert P ((support P).biUnion Rx), hRsub, ?_, ?_⟩
      · calc (insert P ((support P).biUnion Rx)).card
            ≤ ((support P).biUnion Rx).card + 1 := Finset.card_insert_le _ _
          _ ≤ (∑ x ∈ support P, (Rx x).card) + 1 := by
            gcongr
            exact Finset.card_biUnion_le
          _ ≤ (∑ x ∈ support P, representativeBound h q) + 1 := by
            gcongr with x hx
            exact hRxcard x
          _ = (support P).card * representativeBound h q + 1 := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ h * representativeBound h q + 1 := by
            gcongr
            exact hA P hP
          _ = representativeBound h (q + 1) := by rw [bound_succ]
      · intro Q hQ
        constructor
        · rintro ⟨P', hP', hd⟩
          exact ⟨P', hRsub hP', hd⟩
        · rintro ⟨P', hP', hd⟩
          by_cases hPQ : Disjoint (support P) Q
          · exact ⟨P, Finset.mem_insert_self _ _, hPQ⟩
          · obtain ⟨x, hxP, hxQ⟩ := Finset.not_disjoint_iff.mp hPQ
            have hxP' : x ∉ support P' := fun hx => Finset.disjoint_left.mp hd hx hxQ
            have hP'x : P' ∈ A.filter (fun P' => x ∉ support P') :=
              Finset.mem_filter.mpr ⟨hP', hxP'⟩
            have hQ' : (Q.erase x).card ≤ q := by
              rw [Finset.card_erase_of_mem hxQ]
              omega
            have hd' : Disjoint (support P') (Q.erase x) :=
              Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd
            obtain ⟨P'', hP'', hd''⟩ := (hRxrep x (Q.erase x) hQ').mpr ⟨P', hP'x, hd'⟩
            have hxP'' : x ∉ support P'' := (Finset.mem_filter.mp (hRxsub x hP'')).2
            refine ⟨P'', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hxP, hP''⟩), ?_⟩
            rw [← Finset.insert_erase hxQ]
            exact Finset.disjoint_insert_right.mpr ⟨hxP'', hd''⟩

/-- Projection killing the variables in `S`. -/
noncomputable def proj {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial {j : Fin n // j ∉ S} ℚ :=
  aeval (fun j => if hj : j ∈ S then 0 else X ⟨j, hj⟩)

/-- Extension by zero. -/
def extZ {n : ℕ} (S : Finset (Fin n)) (w : {j : Fin n // j ∉ S} → ℚ) : Fin n → ℚ :=
  fun j => if hj : j ∈ S then 0 else w ⟨j, hj⟩

lemma eval_proj {n : ℕ} (S : Finset (Fin n)) (w : {j : Fin n // j ∉ S} → ℚ)
    (f : MvPolynomial (Fin n) ℚ) : eval w (proj S f) = eval (extZ S w) f := by
  have h : (aeval w).comp (proj S) = aeval (extZ S w) := by
    apply algHom_ext
    intro j
    simp only [proj, AlgHom.comp_apply, aeval_X, extZ]
    split_ifs <;> simp
  have := congrArg (fun φ => φ f) h
  simpa [coe_aeval_eq_eval] using this

lemma proj_surjective {n : ℕ} (S : Finset (Fin n)) : Function.Surjective (proj S) := by
  intro g
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp [proj]⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | mul_X p j hp =>
    obtain ⟨p', rfl⟩ := hp
    refine ⟨p' * X j.1, ?_⟩
    simp [proj, j.2]

lemma ker_proj {n : ℕ} (S : Finset (Fin n)) :
    RingHom.ker (proj S) = vanishingIdeal ℚ (coordinateSpace S) := by
  ext f
  rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
  constructor
  · intro hf z hz
    have h1 : eval (fun j : {j // j ∉ S} => z j.1) (proj S f) = 0 := by rw [hf, map_zero]
    rw [eval_proj] at h1
    have hze : extZ S (fun j => z j.1) = z := by
      funext j
      unfold extZ
      split_ifs with hj
      · exact ((mem_coordinateSpace S z).mp hz j hj).symm
      · rfl
    rw [hze] at h1
    simpa [coe_aeval_eq_eval] using h1
  · intro hf
    apply MvPolynomial.funext
    intro w
    rw [eval_proj, map_zero]
    have hmem : extZ S w ∈ coordinateSpace S := by
      rw [mem_coordinateSpace]
      intro x hx
      simp [extZ, hx]
    have := hf _ hmem
    simpa [coe_aeval_eq_eval] using this

lemma algDim_coordinateSpace {n : ℕ} (S : Finset (Fin n)) :
    RSCapacity.algDim (coordinateSpace S) = (((n - S.card : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  unfold RSCapacity.algDim
  have e1 : (MvPolynomial (Fin n) ℚ ⧸ vanishingIdeal ℚ (coordinateSpace S)) ≃+*
      MvPolynomial {j : Fin n // j ∉ S} ℚ :=
    (Ideal.quotEquivOfEq (ker_proj S).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (proj_surjective S)).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e1, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℚ), zero_add]
  have hc : Nat.card {j : Fin n // j ∉ S} = n - S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [hc]
  rfl

lemma hasCodimension_coordinateSpace {n : ℕ} (S : Finset (Fin n)) :
    HasCodimension (coordinateSpace S) S.card := by
  refine ⟨n - S.card, algDim_coordinateSpace S, ?_⟩
  have : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  omega

lemma card_support_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ℕ) (s v : Fin n) (P : List (Fin n)) (hP : P ∈ pathFamily G h s v) :
    (support P).card = h := by
  unfold pathFamily at hP
  rw [Finset.mem_filter, Finset.mem_image] at hP
  obtain ⟨⟨f, _, rfl⟩, hnd, _⟩ := hP
  unfold AlgebraicFPT.HittingSet.Supplement.support
  rw [List.toFinset_card_of_nodup hnd, List.length_ofFn]

end P2M_8cbc0a4a

open P2M_8cbc0a4a in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k h : ℕ) (hh : 1 ≤ h) (hhk : h ≤ k) (s v : Fin n) :
    ∃ R : Finset (List (Fin n)),
      R ⊆ pathFamily G h s v ∧
      R.card ≤ representativeBound h (k - h) ∧
      (∀ Q : Finset (Fin n), Q.card ≤ k - h →
        (AvoidsQuery R Q ↔ AvoidsQuery (pathFamily G h s v) Q) ∧
        (indicator Q ∈ familyLocus R ↔ indicator Q ∈ familyLocus (pathFamily G h s v))) ∧
      (∀ P ∈ R, HasCodimension (coordinateSpace (support P)) h) := by
  obtain ⟨R, hRsub, hRcard, hRrep⟩ := exists_rep h (k - h) (pathFamily G h s v)
    (fun P hP => (card_support_of_mem G h s v P hP).le)
  refine ⟨R, hRsub, hRcard, fun Q hQ => ⟨hRrep Q hQ, ?_⟩, fun P hP => ?_⟩
  · rw [indicator_mem_familyLocus, indicator_mem_familyLocus]
    exact hRrep Q hQ
  · have := hasCodimension_coordinateSpace (support P)
    rwa [card_support_of_mem G h s v P (hRsub hP)] at this

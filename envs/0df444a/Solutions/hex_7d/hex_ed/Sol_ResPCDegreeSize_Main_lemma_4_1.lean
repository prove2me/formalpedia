-- Prove2me | solution 1 for ResPCDegreeSize.Main.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:13:30.302002+00:00
-- url     : https://prove2.me/submissions/47855132-f6d1-4aae-80f8-59ca3702afd8

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_c3.hex_c8.Thm_ResPCDegreeSize_Main_fact_2_1

namespace ResPCDegreeSize.AuxL41

open ResPCDegreeSize.Main

/-- slice sizes -/
def bsl {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (j : ℕ) : ℕ := (𝒜.filter (fun A => A.card = j)).card

/-- cumulative sizes -/
def csl {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (k : ℕ) : ℕ := (𝒜.filter (fun A => A.card ≤ k)).card

lemma comb_step {n : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (hdown : ∀ A ∈ 𝒜, ∀ B ⊆ A, B ∈ 𝒜) (j : ℕ) :
    bsl 𝒜 (j + 1) * (j + 1) ≤ bsl 𝒜 j * (n - j) := by
  classical
  by_cases hjn : j < n
  · have hs : ((𝒜.filter (fun A => A.card = j + 1) : Finset _) : Set (Finset (Fin n))).Sized
        (j + 1) := by
      intro A hA; simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA; exact hA.2
    have h := Finset.card_mul_le_card_shadow_mul hs
    simp only [Fintype.card_fin] at h
    have hsub : (𝒜.filter (fun A => A.card = j + 1)).shadow ⊆ 𝒜.filter (fun A => A.card = j) := by
      intro B hB
      rw [Finset.mem_shadow_iff] at hB
      obtain ⟨A, hA, a, ha, rfl⟩ := hB
      simp only [Finset.mem_filter] at hA ⊢
      refine ⟨hdown A hA.1 _ (Finset.erase_subset _ _), ?_⟩
      rw [Finset.card_erase_of_mem ha, hA.2]; rfl
    have h2 : n - (j + 1) + 1 = n - j := by omega
    rw [h2] at h
    unfold bsl
    calc _ ≤ _ := h
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
  · have : bsl 𝒜 (j + 1) = 0 := by
      unfold bsl
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A _ hA
      have := A.card_le_univ
      simp only [Fintype.card_fin] at this
      omega
    simp [this]

lemma comb_ratio {n : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (hdown : ∀ A ∈ 𝒜, ∀ B ⊆ A, B ∈ 𝒜) (j : ℕ) :
    ∀ m, j ≤ m → (bsl 𝒜 m : ℝ) * (n.choose j) ≤ (bsl 𝒜 j : ℝ) * (n.choose m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ m hjm ih =>
    have h1 : (bsl 𝒜 (m + 1) : ℝ) * (m + 1) ≤ (bsl 𝒜 m : ℝ) * ((n - m : ℕ) : ℝ) := by
      exact_mod_cast comb_step 𝒜 hdown m
    have h2 : (n.choose (m + 1) : ℝ) * (m + 1) = (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n m
    have hnm : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcj : (0 : ℝ) ≤ n.choose j := Nat.cast_nonneg _
    have key : (bsl 𝒜 (m + 1) : ℝ) * (n.choose j) * (m + 1) ≤
        (bsl 𝒜 j : ℝ) * (n.choose (m + 1)) * (m + 1) := by
      calc (bsl 𝒜 (m + 1) : ℝ) * (n.choose j) * (m + 1)
          = ((bsl 𝒜 (m + 1) : ℝ) * (m + 1)) * (n.choose j) := by ring
        _ ≤ ((bsl 𝒜 m : ℝ) * ((n - m : ℕ) : ℝ)) * (n.choose j) :=
          mul_le_mul_of_nonneg_right h1 hcj
        _ = ((bsl 𝒜 m : ℝ) * (n.choose j)) * ((n - m : ℕ) : ℝ) := by ring
        _ ≤ ((bsl 𝒜 j : ℝ) * (n.choose m)) * ((n - m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right ih hnm
        _ = (bsl 𝒜 j : ℝ) * ((n.choose m : ℝ) * ((n - m : ℕ) : ℝ)) := by ring
        _ = (bsl 𝒜 j : ℝ) * (n.choose (m + 1)) * (m + 1) := by rw [← h2]; ring
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact le_of_mul_le_mul_right key hpos

lemma csl_eq_sum {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (k : ℕ) :
    csl 𝒜 k = ∑ j ∈ Finset.range (k + 1), bsl 𝒜 j := by
  classical
  unfold csl
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    unfold bsl
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro A _
    simp only [Finset.mem_range] at hj
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  · intro A hA
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

lemma Nn_pos (n k : ℕ) : (0 : ℝ) < Nn n k := by
  have : 1 ≤ Nn n k := by
    unfold Nn
    calc 1 = n.choose 0 := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1), n.choose j :=
        Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _) (by simp)
  exact_mod_cast this

lemma comb_succ {n : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (hdown : ∀ A ∈ 𝒜, ∀ B ⊆ A, B ∈ 𝒜) (k : ℕ) :
    (csl 𝒜 (k + 1) : ℝ) / Nn n (k + 1) ≤ (csl 𝒜 k : ℝ) / Nn n k := by
  rw [div_le_div_iff₀ (Nn_pos n (k + 1)) (Nn_pos n k)]
  have hc1 : (csl 𝒜 (k + 1) : ℝ) = csl 𝒜 k + bsl 𝒜 (k + 1) := by
    rw [csl_eq_sum, csl_eq_sum, Finset.sum_range_succ (n := k + 1)]; push_cast; ring
  have hN1 : (Nn n (k + 1) : ℝ) = Nn n k + n.choose (k + 1) := by
    unfold Nn; rw [Finset.sum_range_succ (n := k + 1)]; push_cast; ring
  have key : (bsl 𝒜 (k + 1) : ℝ) * Nn n k ≤ (csl 𝒜 k : ℝ) * n.choose (k + 1) := by
    rw [csl_eq_sum]; unfold Nn; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    exact comb_ratio 𝒜 hdown j (k + 1) (by omega)
  rw [hc1, hN1]; nlinarith

theorem comb_main {n : ℕ} (𝒜 : Finset (Finset (Fin n)))
    (hdown : ∀ A ∈ 𝒜, ∀ B ⊆ A, B ∈ 𝒜) (k k' : ℕ) (hk : k ≤ k') :
    (csl 𝒜 k' : ℝ) / Nn n k' ≤ (csl 𝒜 k : ℝ) / Nn n k := by
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans (comb_succ 𝒜 hdown m) ih

end ResPCDegreeSize.AuxL41

namespace ResPCDegreeSize.AuxL41

open MvPolynomial MonomialOrder

/-- leading monomials (degLex) of nonzero elements of `W` -/
def LM {n : ℕ} {F : Type*} [Field F] (W : Submodule F (MvPolynomial (Fin n) F)) :
    Set (Fin n →₀ ℕ) :=
  {m | ∃ w ∈ W, w ≠ 0 ∧ degLex.degree w = m}

/-- monomials of degree ≤ k -/
def Mon (n k : ℕ) : Set (Fin n →₀ ℕ) := {m | m.degree ≤ k}

lemma Mon_finite (n k : ℕ) : (Mon n k).Finite := by
  have : {f : Fin n →₀ ℕ | ∀ a, f a ≤ k}.Finite :=
    (Set.Finite.pi' fun _ ↦ Set.finite_le_nat _).preimage DFunLike.coe_injective.injOn
  refine this.subset fun m hm a => le_trans ?_ hm
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

lemma finrank_restrictTotalDegree {F : Type*} [Field F] (n k : ℕ) :
    Module.finrank F (restrictTotalDegree (Fin n) F k) = (Mon n k).ncard := by
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport F _)]
  rfl

lemma LM_subset_Mon {n k : ℕ} {F : Type*} [Field F] (W : Submodule F (MvPolynomial (Fin n) F))
    (hW : W ≤ restrictTotalDegree (Fin n) F k) : LM W ⊆ Mon n k := by
  rintro m ⟨w, hw, -, rfl⟩
  show (degLex.degree w).degree ≤ k
  rw [degree_degLexDegree]; exact (mem_restrictTotalDegree _ _ _).mp (hW hw)

lemma finrank_eq_ncard_LM {n k : ℕ} {F : Type*} [Field F]
    (W : Submodule F (MvPolynomial (Fin n) F))
    (hW : W ≤ restrictTotalDegree (Fin n) F k) : Module.finrank F W = (LM W).ncard := by
  classical
  have hfin := (Mon_finite n k).subset (LM_subset_Mon W hW)
  have : Module.Finite F W :=
    Module.Finite.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set s := hfin.toFinset with hs
  apply le_antisymm
  · let φ : W →ₗ[F] (s → F) := LinearMap.pi fun m => (lcoeff F m.1).comp W.subtype
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      by_contra hw0
      have hw0' : (w : MvPolynomial (Fin n) F) ≠ 0 := fun h => hw0 (Subtype.ext h)
      have hmem : degLex.degree (w : MvPolynomial (Fin n) F) ∈ s := by
        rw [hs, Set.Finite.mem_toFinset]; exact ⟨w, w.2, hw0', rfl⟩
      have := congrFun hw ⟨_, hmem⟩
      simp only [φ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        lcoeff_apply, Pi.zero_apply] at this
      exact (degLex.coeff_degree_ne_zero_iff.mpr hw0') this
    calc Module.finrank F W ≤ Module.finrank F (s → F) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = s.card := by simp
  · have hw : ∀ m : s, ∃ w ∈ W, w ≠ 0 ∧ degLex.degree w = m.1 := fun m => by
      have h := m.2
      have h2 : m.1 ∈ hfin.toFinset := hs ▸ h
      exact (Set.Finite.mem_toFinset hfin).mp h2
    choose w hwW hw0 hwd using hw
    let v : s → W := fun m => ⟨w m, hwW m⟩
    have hli0 : LinearIndependent F (fun m : s => w m) := by
      rw [linearIndependent_iff']
      intro t c hsum i hi
      by_contra hci
      set T := t.filter (fun j => c j ≠ 0) with hT
      have hTne : T.Nonempty := ⟨i, by simp [T, hi, hci]⟩
      obtain ⟨j0, hj0T, hmax⟩ := T.exists_max_image (fun j => degLex.toSyn j.1) hTne
      have hj0' := Finset.mem_filter.mp hj0T
      have hcoef := congrArg (coeff j0.1) hsum
      rw [coeff_sum, coeff_zero] at hcoef
      simp only [coeff_smul, smul_eq_mul] at hcoef
      rw [Finset.sum_eq_single j0] at hcoef
      · have : coeff j0.1 (w j0) ≠ 0 := by
          rw [← hwd j0]; exact degLex.coeff_degree_ne_zero_iff.mpr (hw0 j0)
        exact (mul_ne_zero hj0'.2 this) hcoef
      · intro j hjt hjne
        by_cases hcj : c j = 0
        · simp [hcj]
        · have hjT : j ∈ T := by simp [T, hjt, hcj]
          have hle := hmax j hjT
          have hlt : degLex.toSyn j.1 < degLex.toSyn j0.1 :=
            lt_of_le_of_ne hle (fun h => hjne (Subtype.ext (degLex.toSyn.injective h)))
          have : coeff j0.1 (w j) = 0 := by
            by_contra hne
            have h' := degLex.le_degree (mem_support_iff.mpr hne)
            rw [hwd j] at h'
            exact absurd h' (not_le.mpr hlt)
          simp [this]
      · intro h; exact absurd hj0'.1 h
    have hli : LinearIndependent F v := by
      apply LinearIndependent.of_comp W.subtype
      exact hli0
    have := hli.fintype_card_le_finrank
    simpa using this

end ResPCDegreeSize.AuxL41

namespace ResPCDegreeSize.AuxL41

open MvPolynomial MonomialOrder ResPCDegreeSize.Main

noncomputable def Zs {n p s : ℕ} (Q : Set (Poly n p)) (D : ℕ) (g : Fin s → Poly n p) (P : Poly n p) (k : ℕ) :
    Submodule (ZMod p) (Poly n p) :=
  Submodule.map (V n p k).subtype (LinearMap.ker (errorMap Q D g P k))

section
variable {n p s : ℕ} [Fact p.Prime] {Q : Set (Poly n p)} {D : ℕ} {g : Fin s → Poly n p}
  {P : Poly n p}

lemma mem_Zs {k : ℕ} (f : Poly n p) :
    f ∈ Zs Q D g P k ↔ f.totalDegree ≤ k ∧ ∀ i, P * g i * f ∈ CD Q D := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(mem_restrictTotalDegree _ _ _).mp x.2, fun i => ?_⟩
    have := congrFun (LinearMap.mem_ker.mp hx) i
    simpa [errorMap, mulMap, Submodule.Quotient.mk_eq_zero, mul_assoc] using this
  · rintro ⟨hdeg, hi⟩
    refine ⟨⟨f, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]; funext i
    simpa [errorMap, mulMap, Submodule.Quotient.mk_eq_zero, mul_assoc] using hi i

lemma Zs_le {k : ℕ} : Zs Q D g P k ≤ restrictTotalDegree (Fin n) (ZMod p) k :=
  fun f hf => (mem_restrictTotalDegree _ _ _).mpr ((mem_Zs f).mp hf).1

lemma cRank_add (k : ℕ) :
    cRank Q D g P k + (LM (Zs Q D g P k)).ncard = (Mon n k).ncard := by
  rw [← finrank_eq_ncard_LM _ Zs_le, ← finrank_restrictTotalDegree (F := ZMod p)]
  unfold cRank
  rw [← LinearMap.finrank_range_add_finrank_ker (errorMap Q D g P k)]
  congr 1
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ Subtype.val_injective _)).symm

lemma LM_Zs_eq {k K : ℕ} (hkK : k ≤ K) :
    LM (Zs Q D g P k) = LM (Zs Q D g P K) ∩ Mon n k := by
  ext m; constructor
  · rintro ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨w, ?_, hw0, rfl⟩, LM_subset_Mon _ Zs_le ⟨w, hw, hw0, rfl⟩⟩
    obtain ⟨h1, h2⟩ := (mem_Zs w).mp hw
    exact (mem_Zs w).mpr ⟨h1.trans hkK, h2⟩
  · rintro ⟨⟨w, hw, hw0, rfl⟩, hm⟩
    refine ⟨w, (mem_Zs w).mpr ⟨?_, ((mem_Zs w).mp hw).2⟩, hw0, rfl⟩
    have : (degLex.degree w).degree ≤ k := hm
    rwa [degree_degLexDegree] at this

variable {d a K : ℕ}

lemma mono_closed (hg : ∀ i, (g i).totalDegree ≤ d) (hP : P.totalDegree ≤ a)
    (hD : a + K + d ≤ D)
    {m' m : Fin n →₀ ℕ} (hm' : m' ∈ LM (Zs Q D g P K)) (hle : m' ≤ m) (hm : m.degree ≤ K) :
    m ∈ LM (Zs Q D g P K) := by
  obtain ⟨w', hw', hw'0, hdeg⟩ := hm'
  have hmono0 : (monomial (m - m') (1 : ZMod p)) ≠ 0 := by simp
  refine ⟨monomial (m - m') 1 * w', ?_, mul_ne_zero hmono0 hw'0, ?_⟩
  · obtain ⟨hdw, hCD⟩ := (mem_Zs w').mp hw'
    have htd : w'.totalDegree = m'.degree := by rw [← hdeg, degree_degLexDegree]
    have hsplit : m.degree = (m - m').degree + m'.degree := by
      rw [← map_add, tsub_add_cancel_of_le hle]
    have hmono : (monomial (m - m') (1 : ZMod p)).totalDegree = (m - m').degree := by
      rw [totalDegree_monomial _ one_ne_zero]; rfl
    refine (mem_Zs _).mpr ⟨?_, fun i => ?_⟩
    · calc _ ≤ _ := totalDegree_mul _ _
        _ = m.degree := by rw [hmono, htd, hsplit]
        _ ≤ K := hm
    · have hdegsum : (P * g i * w').totalDegree + (monomial (m - m') (1 : ZMod p)).totalDegree
          ≤ D := by
        have h1 : (P * g i * w').totalDegree ≤ P.totalDegree + (g i).totalDegree +
            w'.totalDegree :=
          (totalDegree_mul _ _).trans (by gcongr; exact totalDegree_mul _ _)
        have := hg i
        rw [hmono]; omega
      have := (fact_2_1 Q D).2 (P * g i * w') (monomial (m - m') 1) (hCD i) hdegsum
      convert this using 1; ring
  · rw [degLex.degree_mul hmono0 hw'0, hdeg, degLex.degree_monomial]
    simp [tsub_add_cancel_of_le hle]

lemma nonML_LM (hQ : boolAxioms n p ⊆ Q) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hP : P.totalDegree ≤ a) (hD : a + K + d ≤ D)
    {m : Fin n →₀ ℕ} (hm : m.degree ≤ K) (i : Fin n) (hi : 2 ≤ m i) :
    m ∈ LM (Zs Q D g P K) := by
  set m1 := m - Finsupp.single i 2 with hm1
  have hle : Finsupp.single i 2 ≤ m := by rw [Finsupp.single_le_iff]; exact hi
  have hm_eq : m = Finsupp.single i 2 + m1 := by
    rw [hm1, add_comm, tsub_add_cancel_of_le hle]
  have hmdeg : m.degree = m1.degree + 2 := by
    rw [hm_eq, map_add, Finsupp.degree_single]; ring
  set B : Poly n p := X i ^ 2 - X i with hB
  have hX2 : (X i ^ 2 : Poly n p) = monomial (Finsupp.single i 2) 1 := X_pow_eq_monomial
  have hX1 : (X i : Poly n p) = monomial (Finsupp.single i 1) 1 := rfl
  have hsne : Finsupp.single i 1 ≠ Finsupp.single i 2 := by
    intro h; have := congrArg (fun f => f i) h; simp at this
  have hB0 : B ≠ 0 := by
    intro h
    have := congrArg (coeff (Finsupp.single i 2)) h
    rw [hB, coeff_sub, hX2, hX1, coeff_monomial, coeff_monomial, if_neg hsne] at this
    simp at this
  have hBdeg : degLex.degree B = Finsupp.single i 2 := by
    have hlt : degLex.degree (X i : Poly n p) ≺[degLex] degLex.degree (X i ^ 2 : Poly n p) := by
      rw [hX2, degLex.degree_X, degLex.degree_monomial]
      simp only [one_ne_zero, if_false]
      rw [degLex_lt_iff, Finsupp.DegLex.lt_iff]; left
      simp [Finsupp.degree_single]
    rw [hB, degLex.degree_sub_of_lt hlt, hX2, degLex.degree_monomial]; simp
  have hmono0 : (monomial m1 (1 : ZMod p)) ≠ 0 := by simp
  have hBtd : B.totalDegree ≤ 2 := by
    rw [hB]
    refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X_pow, totalDegree_X]; simp
  have hmonotd : (monomial m1 (1 : ZMod p)).totalDegree = m1.degree := by
    rw [totalDegree_monomial _ one_ne_zero]; rfl
  refine ⟨B * monomial m1 1, ?_, mul_ne_zero hB0 hmono0, ?_⟩
  · refine (mem_Zs _).mpr ⟨?_, fun j => ?_⟩
    · calc _ ≤ _ := totalDegree_mul _ _
        _ ≤ 2 + m1.degree := by rw [hmonotd]; omega
        _ ≤ K := by omega
    · have hBCD : B ∈ CD Q D := by
        show PCDerivable Q D B
        exact .ax (hQ ⟨i, rfl⟩) (by omega)
      have hdegsum : B.totalDegree + (P * g j * monomial m1 1).totalDegree ≤ D := by
        have h1 : (P * g j * monomial m1 (1 : ZMod p)).totalDegree ≤ P.totalDegree +
            (g j).totalDegree + (monomial m1 (1 : ZMod p)).totalDegree :=
          (totalDegree_mul _ _).trans (by gcongr; exact totalDegree_mul _ _)
        have := hg j
        rw [hmonotd] at h1; omega
      have := (fact_2_1 Q D).2 B (P * g j * monomial m1 1) hBCD hdegsum
      convert this using 1; ring
  · rw [degLex.degree_mul hB0 hmono0, hBdeg, degLex.degree_monomial]
    simp [hm_eq]

end

noncomputable def eF {n : ℕ} (A : Finset (Fin n)) : Fin n →₀ ℕ := ∑ i ∈ A, Finsupp.single i 1

lemma eF_apply {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : eF A i = if i ∈ A then 1 else 0 := by
  classical
  simp [eF, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma eF_degree {n : ℕ} (A : Finset (Fin n)) : (eF A).degree = A.card := by
  simp [eF, map_sum]

lemma eF_le {n : ℕ} {A B : Finset (Fin n)} (h : B ⊆ A) : eF B ≤ eF A := by
  intro i; rw [eF_apply, eF_apply]
  by_cases hB : i ∈ B
  · simp [hB, h hB]
  · simp [hB]

lemma eF_inj {n : ℕ} : Function.Injective (eF (n := n)) := by
  intro A B h
  ext i
  have := congrArg (fun f => f i) h
  simp only [eF_apply] at this
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

lemma eF_support {n : ℕ} (m : Fin n →₀ ℕ) (hm : ∀ i, m i ≤ 1) : eF m.support = m := by
  ext i; rw [eF_apply]
  have := hm i
  by_cases h : m i = 0
  · simp [h]
  · simp [Finsupp.mem_support_iff, h]; omega

theorem main_L41 {n p s d a D K : ℕ} [Fact p.Prime]
    (Q : Set (Poly n p)) (hQ : boolAxioms n p ⊆ Q)
    (g : Fin s → Poly n p) (hg : ∀ i, (g i).totalDegree ≤ d)
    (P : Poly n p) (hP : P.totalDegree ≤ a) (hD : a + K + d ≤ D) :
    (∀ k k' : ℕ, k ≤ k' → k' ≤ K →
      (cRank Q D g P k' : ℝ) / (Nn n k' : ℝ) ≤ (cRank Q D g P k : ℝ) / (Nn n k : ℝ)) ∧
    (d ≤ K →
      (Nn n (K - d) : ℝ) / (Nn n K : ℝ) * (cRank Q D g P K : ℝ) ≤
        (cRank Q D g P (K - d) : ℝ)) := by
  classical
  let 𝒜 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun A => A.card ≤ K ∧ eF A ∉ LM (Zs Q D g P K))
  have hmem𝒜 : ∀ A, A ∈ 𝒜 ↔ A.card ≤ K ∧ eF A ∉ LM (Zs Q D g P K) := by
    intro A; simp [𝒜]
  have hdown : ∀ A ∈ 𝒜, ∀ B ⊆ A, B ∈ 𝒜 := by
    intro A hA B hBA
    rw [hmem𝒜] at hA ⊢
    refine ⟨(Finset.card_le_card hBA).trans hA.1, fun hB => hA.2 ?_⟩
    exact mono_closed hg hP hD hB (eF_le hBA) (by rw [eF_degree]; exact hA.1)
  have hc : ∀ k ≤ K, cRank Q D g P k = csl 𝒜 k := by
    intro k hk
    have h1 := cRank_add (Q := Q) (D := D) (g := g) (P := P) k
    rw [LM_Zs_eq hk, Set.inter_comm] at h1
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Mon n k) (LM (Zs Q D g P K))
      (Mon_finite n k)
    have h3 : Mon n k \ LM (Zs Q D g P K) = eF '' ↑(𝒜.filter (fun A => A.card ≤ k)) := by
      ext m; constructor
      · rintro ⟨hm, hmZ⟩
        have hm' : m.degree ≤ k := hm
        have hml : ∀ i, m i ≤ 1 := by
          intro i; by_contra hi; push Not at hi
          exact hmZ (nonML_LM hQ hg hP hD (le_trans hm' hk) i hi)
        have hcard : m.support.card = m.degree := by rw [← eF_degree, eF_support m hml]
        refine ⟨m.support, ?_, eF_support m hml⟩
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        refine ⟨(hmem𝒜 _).mpr ⟨by omega, ?_⟩, by omega⟩
        rw [eF_support m hml]; exact hmZ
      · rintro ⟨A, hA, rfl⟩
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA
        obtain ⟨hA1, hA2⟩ := hA
        refine ⟨?_, ((hmem𝒜 A).mp hA1).2⟩
        show (eF A).degree ≤ k
        rw [eF_degree]; exact hA2
    have h4 : (Mon n k \ LM (Zs Q D g P K)).ncard = csl 𝒜 k := by
      rw [h3, Set.ncard_image_of_injective _ eF_inj, Set.ncard_coe_finset]; rfl
    omega
  constructor
  · intro k k' hkk hk'
    rw [hc k (hkk.trans hk'), hc k' hk']
    exact comb_main 𝒜 hdown k k' hkk
  · intro _
    have := comb_main 𝒜 hdown (K - d) K (Nat.sub_le _ _)
    rw [hc (K - d) (Nat.sub_le _ _), hc K le_rfl]
    rw [div_le_div_iff₀ (Nn_pos _ _) (Nn_pos _ _)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nn_pos _ _)]
    nlinarith [this]

end ResPCDegreeSize.AuxL41

open MvPolynomial
open ResPCDegreeSize.Main

theorem solution {n p s d a D K : ℕ} [Fact p.Prime]
    (Q : Set (Poly n p)) (hQ : boolAxioms n p ⊆ Q)
    (g : Fin s → Poly n p) (hg : ∀ i, (g i).totalDegree ≤ d)
    (P : Poly n p) (hP : P.totalDegree ≤ a) (hD : a + K + d ≤ D) (_hK : K ≤ n) :
    (∀ k k' : ℕ, k ≤ k' → k' ≤ K →
      (cRank Q D g P k' : ℝ) / (Nn n k' : ℝ) ≤ (cRank Q D g P k : ℝ) / (Nn n k : ℝ)) ∧
    (d ≤ K →
      (Nn n (K - d) : ℝ) / (Nn n K : ℝ) * (cRank Q D g P K : ℝ) ≤
        (cRank Q D g P (K - d) : ℝ)) :=
  ResPCDegreeSize.AuxL41.main_L41 Q hQ g hg P hP hD

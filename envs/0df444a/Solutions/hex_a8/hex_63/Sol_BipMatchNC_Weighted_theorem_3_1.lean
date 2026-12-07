-- Prove2me | solution 1 for BipMatchNC.Weighted.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:59:11.25008+00:00
-- url     : https://prove2.me/submissions/bd3593e4-1c68-4029-9299-fdba5b48381b

import Mathlib
import Definitions.hex_5e.hex_a4.Def_BipMatchNC_Weighted_Folded
import Definitions.hex_79.hex_78.Def_BipMatchNC_Weighted_Graph
import Definitions.hex_fd.hex_18.Def_BipMatchNC_Weighted_MatchingMatrix

set_option autoImplicit false

namespace BMW24
open Polynomial Matrix BipMatchNC.Weighted

variable {F : Type*} [Field F]

theorem cm (p q : F[X]) (m n : ℕ) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only
    by_cases ha : m < a
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
    · have ham : a ≠ m := fun h => hne (by subst h; simp only [Prod.mk.injEq, true_and]; omega)
      have hb : n < b := by omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
  · intro h; exact (h (by simp)).elim

theorem coeff_prod_sum {s : ℕ} (f : Fin s → F[X]) (e : Fin s → ℕ)
    (h : ∀ i, (f i).natDegree ≤ e i) :
    (∏ i, f i).coeff (∑ i, e i) = ∏ i, (f i).coeff (e i) := by
  classical
  have key : ∀ t : Finset (Fin s),
      (∏ i ∈ t, f i).coeff (∑ i ∈ t, e i) = ∏ i ∈ t, (f i).coeff (e i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
        cm _ _ _ _ (h a) ?_, ih]
      exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h i)
  exact key Finset.univ

theorem pow_inj_of_order (γ : F) (d : ℕ) (hγ : OrderAtLeast γ (d + 1)) {a b : ℕ}
    (ha : a ≤ d) (hb : b ≤ d) (h : γ ^ a = γ ^ b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have h1 : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [h1] at h
    have h2 : γ ^ (b - a) = 1 := by
      have hne : γ ^ a ≠ 0 := pow_ne_zero _ hγ.1
      have := mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)
      exact this
    exact hγ.2 (b - a) (by omega) (by omega) h2
  · exact hab
  · exfalso
    have h1 : γ ^ a = γ ^ b * γ ^ (a - b) := by rw [← pow_add]; congr 1; omega
    rw [h1] at h
    have h2 : γ ^ (a - b) = 1 := by
      have hne : γ ^ b ≠ 0 := pow_ne_zero _ hγ.1
      exact mul_left_cancel₀ hne (h.trans (mul_one _).symm)
    exact hγ.2 (a - b) (by omega) (by omega) h2

theorem natDegree_W_le (γ : F) {s : ℕ} (p : Fin s → F[X]) (j i : Fin s) :
    (foldedWronskian γ p j i).natDegree ≤ (p i).natDegree := by
  unfold foldedWronskian
  calc ((p i).comp (C (γ ^ (j : ℕ)) * X)).natDegree
      ≤ (p i).natDegree * (C (γ ^ (j : ℕ)) * X).natDegree := natDegree_comp_le
    _ ≤ (p i).natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    _ = (p i).natDegree := mul_one _

theorem distinct_case (γ : F) (d : ℕ) (hγ : OrderAtLeast γ (d + 1)) {s : ℕ} (p : Fin s → F[X])
    (hp0 : ∀ i, p i ≠ 0) (hdeg : ∀ i, (p i).natDegree ≤ d)
    (hinj : Function.Injective (fun i => (p i).natDegree)) :
    (foldedWronskian γ p).det ≠ 0 := by
  classical
  set e : Fin s → ℕ := fun i => (p i).natDegree with he
  have hc : (foldedWronskian γ p).det.coeff (∑ i, e i) =
      (∏ i, (p i).leadingCoeff) * (vandermonde (fun i => γ ^ e i)).det := by
    rw [det_apply, finsetSum_coeff, ← det_transpose (vandermonde _), det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Units.smul_def, coeff_smul,
      coeff_prod_sum _ e (fun i => natDegree_W_le γ p (σ i) i)]
    simp only [foldedWronskian, comp_C_mul_X_coeff, transpose_apply, vandermonde_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [he]
    simp only [leadingCoeff]
    rw [← pow_mul, ← pow_mul, mul_comm (σ i : ℕ)]
  intro hdet
  rw [hdet, coeff_zero] at hc
  have h1 : (∏ i, (p i).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => leadingCoeff_ne_zero.2 (hp0 i))
  have h2 : (vandermonde (fun i => γ ^ e i)).det ≠ 0 := by
    rw [det_vandermonde_ne_zero_iff]
    intro a b hab
    exact hinj (pow_inj_of_order γ d hγ (hdeg a) (hdeg b) hab)
  exact mul_ne_zero h1 h2 hc.symm

theorem hard (γ : F) (d : ℕ) (hγ : OrderAtLeast γ (d + 1)) {s : ℕ} :
    ∀ n, ∀ p : Fin s → F[X], (∑ i, (p i).natDegree) = n → LinearIndependent F p →
      (∀ i, (p i).natDegree ≤ d) → (foldedWronskian γ p).det ≠ 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hli hdeg
    by_cases hinj : Function.Injective (fun i => (p i).natDegree)
    · exact distinct_case γ d hγ p (fun i => hli.ne_zero i) hdeg hinj
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, k, hne, hik⟩ := hinj
      have hpi : p i ≠ 0 := hli.ne_zero i
      have hpk : p k ≠ 0 := hli.ne_zero k
      set c : F := (p k).leadingCoeff / (p i).leadingCoeff with hc
      set q : Fin s → F[X] := Function.update p k (p k - C c * p i) with hq
      have hki : k ≠ i := fun h => hik h.symm
      -- determinant unchanged
      have hW : foldedWronskian γ q =
          updateCol (foldedWronskian γ p) k
            (fun j => foldedWronskian γ p j k + (-C c) • foldedWronskian γ p j i) := by
        ext j l
        by_cases hl : l = k
        · subst hl
          simp only [updateCol_self, foldedWronskian, hq, Function.update_self, sub_comp,
            mul_comp, C_comp, smul_eq_mul]
          ring_nf
        · rw [updateCol_ne hl]
          simp only [foldedWronskian, hq, Function.update_of_ne hl]
      have hdet : (foldedWronskian γ q).det = (foldedWronskian γ p).det := by
        rw [hW, det_updateCol_add_smul_self _ hki]
      -- independence of q
      have hliq : LinearIndependent F q := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have e1 : ∑ l, g l • q l = ∑ l, g l • p l + (-(g k * c)) • p i := by
          have : ∀ l, g l • q l = g l • p l + (if l = k then (-(g k * c)) • p i else 0) := by
            intro l
            by_cases hl : l = k
            · rw [hl, if_pos rfl, hq, Function.update_self, smul_sub, smul_eq_C_mul,
                smul_eq_C_mul, smul_eq_C_mul, C_neg, C_mul]
              ring_nf
            · simp only [hq, Function.update_of_ne hl, if_neg hl, add_zero]
          rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]
        have e2 : ∑ x, (Pi.single i (-(g k * c)) : Fin s → F) x • p x = (-(g k * c)) • p i := by
          rw [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
            (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
        have hsum : ∑ l, (g + Pi.single i (-(g k * c)) : Fin s → F) l • p l = 0 := by
          simp only [Pi.add_apply, add_smul]
          rw [Finset.sum_add_distrib, e2, ← e1]
          exact hg
        have h0 := (Fintype.linearIndependent_iff.1 hli) _ hsum
        intro l
        have hgk : g k = 0 := by
          have := h0 k
          simpa [Pi.single_eq_of_ne hki] using this
        have := h0 l
        by_cases hl : l = i
        · rw [hl] at this ⊢
          simpa [hgk] using this
        · simpa [Pi.single_eq_of_ne hl] using this
      -- degree drop
      have hqk0 : q k ≠ 0 := hliq.ne_zero k
      have hqk : q k = p k - C c * p i := by rw [hq, Function.update_self]
      have hci : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hpk) (leadingCoeff_ne_zero.2 hpi)
      have hdegeq : (C c * p i).degree = (p k).degree := by
        rw [degree_C_mul hci, degree_eq_natDegree hpi, degree_eq_natDegree hpk]
        exact_mod_cast hne
      have hlc : (p k).leadingCoeff = (C c * p i).leadingCoeff := by
        rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 hci), hc,
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 hpi)]
      have hlt : (q k).natDegree < (p k).natDegree := by
        rw [hqk] at hqk0 ⊢
        exact natDegree_lt_natDegree hqk0 (degree_sub_lt_left hdegeq.symm hpk hlc)
      have hle : ∀ l, (q l).natDegree ≤ (p l).natDegree := by
        intro l
        by_cases hl : l = k
        · subst hl; exact hlt.le
        · rw [hq, Function.update_of_ne hl]
      have hsumlt : (∑ l, (q l).natDegree) < n := by
        rw [← hn]
        exact Finset.sum_lt_sum (fun l _ => hle l) ⟨k, Finset.mem_univ _, hlt⟩
      rw [← hdet]
      exact ih _ hsumlt q rfl hliq (fun l => (hle l).trans (hdeg l))

theorem lemma_2_4' (γ : F) (d s : ℕ) (p : Fin s → F[X])
    (hdeg : ∀ i, (p i).natDegree ≤ d) (hγ : OrderAtLeast γ (d + 1)) :
    LinearIndependent F p ↔ (foldedWronskian γ p).det ≠ 0 := by
  classical
  constructor
  · intro hli
    exact hard γ d hγ _ p rfl hli hdeg
  · intro hdet
    by_contra hli
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, i, hi⟩ := hli
    apply hdet
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨fun l => C (g l), fun h => hi (by simpa using congrFun h i), ?_⟩
    ext j
    simp only [mulVec, dotProduct, foldedWronskian, Pi.zero_apply]
    have : ∑ l, (p l).comp (C (γ ^ (j : ℕ)) * X) * C (g l) =
        (∑ l, g l • p l).comp (C (γ ^ (j : ℕ)) * X) := by
      rw [← Polynomial.coe_compRingHom_apply, map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Polynomial.coe_compRingHom_apply, smul_eq_C_mul, mul_comp, C_comp, mul_comm]
    rw [this, hg, zero_comp]

end BMW24


namespace BMW26
open Polynomial Matrix BipMatchNC.Weighted BMW24

variable {F : Type*} [Field F]

theorem natDegree_det_le (γ : F) (D : ℕ) {s : ℕ} (p : Fin s → F[X])
    (hp : ∀ i, (p i).natDegree ≤ D) : (foldedWronskian γ p).det.natDegree ≤ s * D := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (foldedWronskian γ p (σ i) i).natDegree ≤ ∑ _i : Fin s, D :=
        Finset.sum_le_sum (fun i _ => (natDegree_W_le γ p (σ i) i).trans (hp i))
    _ = s * D := by simp

theorem W_comb (γ : F) {s : ℕ} (p : Fin s → F[X]) (T : Matrix (Fin s) (Fin s) F) :
    foldedWronskian γ (fun i => ∑ k, T k i • p k) = foldedWronskian γ p * T.map C := by
  refine Matrix.ext fun j i => ?_
  simp only [foldedWronskian, mul_apply, map_apply]
  rw [← Polynomial.coe_compRingHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coe_compRingHom_apply, smul_eq_C_mul, mul_comp, C_comp, mul_comm]

theorem det_comb (γ : F) {s : ℕ} (p : Fin s → F[X]) (T : Matrix (Fin s) (Fin s) F) :
    (foldedWronskian γ (fun i => ∑ k, T k i • p k)).det =
      (foldedWronskian γ p).det * C T.det := by
  rw [W_comb, det_mul]
  congr 1
  rw [RingHom.map_det]
  rfl

theorem dvd_det_of_cols {s : ℕ} (M : Matrix (Fin s) (Fin s) F[X]) (a : F) (S : Finset (Fin s))
    (h : ∀ i ∈ S, ∀ j, (M j i).IsRoot a) : (X - C a) ^ S.card ∣ M.det := by
  classical
  let d : Fin s → F[X] := fun i => if i ∈ S then X - C a else 1
  let M' : Matrix (Fin s) (Fin s) F[X] := fun j i => if i ∈ S then M j i /ₘ (X - C a) else M j i
  have hM : M = M' * diagonal d := by
    refine Matrix.ext fun j i => ?_
    rw [mul_diagonal]
    by_cases hi : i ∈ S
    · simp only [M', d, if_pos hi]
      rw [mul_comm]
      exact ((mul_divByMonic_eq_iff_isRoot).2 (h i hi j)).symm
    · simp only [M', d, if_neg hi, mul_one]
  rw [hM, det_mul, det_diagonal]
  apply Dvd.dvd.mul_left
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp

theorem sum_rootMult_le (f : F[X]) (A : Finset F) :
    ∑ a ∈ A, rootMultiplicity a f ≤ f.natDegree := by
  classical
  calc ∑ a ∈ A, rootMultiplicity a f = ∑ a ∈ A, f.roots.count a := by simp [count_roots]
    _ = ∑ a ∈ A.filter (· ∈ f.roots.toFinset), f.roots.count a := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx
        exact Multiset.mem_toFinset.2 (Multiset.count_ne_zero.1 hx)
    _ ≤ ∑ a ∈ f.roots.toFinset, f.roots.count a :=
        Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.1 hx).2)
    _ = Multiset.card f.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ f.natDegree := card_roots' f

open Classical in
theorem adapted (P R : Submodule F F[X]) [FiniteDimensional F P] (s : ℕ)
    (hs : Module.finrank F P = s) :
    ∃ q : Fin s → F[X], LinearIndependent F q ∧ (∀ i, q i ∈ P) ∧
      Module.finrank F ↥(P ⊓ R) ≤ (Finset.univ.filter (fun i => q i ∈ R)).card := by
  classical
  let U : Submodule F P := Submodule.comap P.subtype R
  obtain ⟨Cc, hC⟩ := U.exists_isCompl
  haveI : Module.Free F U := Module.Free.of_divisionRing F U
  haveI : Module.Free F Cc := Module.Free.of_divisionRing F Cc
  let B0 : Module.Basis (Fin (Module.finrank F U) ⊕ Fin (Module.finrank F Cc)) F P :=
    ((Module.finBasis F U).prod (Module.finBasis F Cc)).map (Submodule.prodEquivOfIsCompl U Cc hC)
  have hcard : Module.finrank F U + Module.finrank F Cc = s := by
    rw [← hs, Module.finrank_eq_card_basis B0]
    simp
  let e := finSumFinEquiv.trans (finCongr hcard)
  let B := B0.reindex e
  refine ⟨fun i => (B i : F[X]), ?_, fun i => (B i).2, ?_⟩
  · exact B.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  · have hU : Module.finrank F ↥(P ⊓ R) = Module.finrank F U := by
      rw [← Submodule.map_comap_subtype]
      exact (Submodule.equivMapOfInjective P.subtype Subtype.val_injective U).finrank_eq.symm
    rw [hU]
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (Module.finrank F U))))
      (t := Finset.univ.filter (fun i => (B i : F[X]) ∈ R)) (fun j => e (Sum.inl j)) ?_ ?_
    · simpa using this
    · intro j _
      have : B (e (Sum.inl j)) = B0 (Sum.inl j) := by
        simp only [B, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [this]
      simp only [B0, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
        Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        ZeroMemClass.coe_zero, add_zero]
      exact ((Module.finBasis F U) j).2
    · intro a _ b _ hab
      exact Sum.inl_injective (e.injective hab)

theorem mem_frs (γ : F) (r : ℕ) (α : F) (p : F[X]) :
    p ∈ foldedRootSpace γ r α ↔ ∀ ℓ : Fin r, p.eval (α * γ ^ (ℓ : ℕ)) = 0 := by
  simp [foldedRootSpace, Submodule.mem_iInf, LinearMap.mem_ker]

theorem main (T : Finset F) (γ : F) (r D s : ℕ)
    (hT : {x : F | ∃ α ∈ T, ∃ ℓ : ℕ, ℓ < r ∧ x = α * γ ^ ℓ}.ncard = T.card * r)
    (hγ : OrderAtLeast γ (D + 1))
    (P : Submodule F F[X]) (hP : P ≤ Polynomial.degreeLE F (D : WithBot ℕ))
    (hs : Module.finrank F P = s) (hrs : s ≤ r) :
    (({α : F | α ∈ T ∧ IsFoldedRootOfSpace γ r P α}.ncard : ℕ) : ℚ) ≤
        ((s : ℚ) * D) / ((r : ℚ) - s + 1) ∧
      (((∑ α ∈ T, foldedRootMult γ r P α : ℕ)) : ℚ) ≤ ((s : ℚ) * D) / ((r : ℚ) - s + 1) := by
  classical
  -- finite dimensionality
  have hPlt : P ≤ Polynomial.degreeLT F (D + 1) := by
    intro p hp
    have := hP hp
    rw [mem_degreeLE] at this
    rw [mem_degreeLT]
    exact lt_of_le_of_lt this (WithBot.coe_lt_coe.2 (Nat.lt_succ_self D))
  haveI : FiniteDimensional F (Polynomial.degreeLT F (D + 1)) :=
    LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv F (D + 1)).symm
  haveI : FiniteDimensional F P := Submodule.finiteDimensional_of_le hPlt
  have hdegP : ∀ p ∈ P, p.natDegree ≤ D := by
    intro p hp
    have := hP hp
    rw [mem_degreeLE] at this
    exact natDegree_le_iff_degree_le.2 this
  set m : F → ℕ := fun α => foldedRootMult γ r P α with hm
  have hm_le : ∀ α, m α ≤ s := by
    intro α
    rw [← hs]
    exact Submodule.finrank_mono inf_le_left
  have hm1 : ∀ α, IsFoldedRootOfSpace γ r P α → 1 ≤ m α := by
    rintro α ⟨p, hpP, hp0, hroot⟩
    have hmem : p ∈ P ⊓ foldedRootSpace γ r α := by
      refine ⟨hpP, (mem_frs γ r α p).2 (fun ℓ => hroot ℓ ℓ.2)⟩
    have h1 : Module.finrank F (F ∙ p) = 1 := finrank_span_singleton hp0
    have h2 : (F ∙ p) ≤ P ⊓ foldedRootSpace γ r α := (Submodule.span_singleton_le_iff_mem _ _).2 hmem
    haveI : FiniteDimensional F ↥(P ⊓ foldedRootSpace γ r α) :=
      Submodule.finiteDimensional_of_le (inf_le_left.trans hPlt)
    have := Submodule.finrank_mono h2
    simp only [hm, foldedRootMult]
    omega
  -- part 1 reduces to part 2
  have hpart1 : ({α : F | α ∈ T ∧ IsFoldedRootOfSpace γ r P α}.ncard) ≤ ∑ α ∈ T, m α := by
    have hset : {α : F | α ∈ T ∧ IsFoldedRootOfSpace γ r P α} =
        ↑(T.filter (fun α => IsFoldedRootOfSpace γ r P α)) := by
      ext α; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_ones]
    calc ∑ α ∈ T.filter (fun α => IsFoldedRootOfSpace γ r P α), 1
        ≤ ∑ α ∈ T.filter (fun α => IsFoldedRootOfSpace γ r P α), m α :=
          Finset.sum_le_sum (fun α hα => hm1 α (Finset.mem_filter.1 hα).2)
      _ ≤ ∑ α ∈ T, m α := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- the main counting bound
  have hmain : (∑ α ∈ T, m α) * (r - s + 1) ≤ s * D := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · have : ∀ α, m α = 0 := fun α => by have := hm_le α; omega
      simp [this]
    have hinj : Set.InjOn (fun x : F × ℕ => x.1 * γ ^ x.2) ↑(T ×ˢ Finset.range r) := by
      have hset : {x : F | ∃ α ∈ T, ∃ ℓ : ℕ, ℓ < r ∧ x = α * γ ^ ℓ} =
          ↑((T ×ˢ Finset.range r).image (fun x : F × ℕ => x.1 * γ ^ x.2)) := by
        ext x
        simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_product, Finset.coe_range,
          Set.mem_image, Set.mem_prod, Finset.mem_coe, Set.mem_Iio, Prod.exists]
        constructor
        · rintro ⟨α, hα, ℓ, hℓ, rfl⟩; exact ⟨α, ℓ, ⟨hα, hℓ⟩, rfl⟩
        · rintro ⟨α, ℓ, ⟨hα, hℓ⟩, rfl⟩; exact ⟨α, hα, ℓ, hℓ, rfl⟩
      rw [hset, Set.ncard_coe_finset] at hT
      rw [← Finset.card_image_iff, hT, Finset.card_product, Finset.card_range]
    let b := Module.finBasisOfFinrankEq F P hs
    let p : Fin s → F[X] := fun i => (b i : F[X])
    have hpli : LinearIndependent F p := b.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
    have hpdeg : ∀ i, (p i).natDegree ≤ D := fun i => hdegP _ (b i).2
    have hΔ : (foldedWronskian γ p).det ≠ 0 := (lemma_2_4' γ D s p hpdeg hγ).1 hpli
    have hΔdeg := natDegree_det_le γ D p hpdeg
    have key : ∀ α ∈ T, ∀ ℓ, ℓ < r - s + 1 →
        m α ≤ rootMultiplicity (α * γ ^ ℓ) (foldedWronskian γ p).det := by
      intro α _ ℓ hℓ
      obtain ⟨q, hqli, hqP, hcard⟩ := adapted P (foldedRootSpace γ r α) s hs
      let Tm : Matrix (Fin s) (Fin s) F := fun k i => b.repr ⟨q i, hqP i⟩ k
      have hq_eq : (fun i => ∑ k, Tm k i • p k) = q := by
        funext i
        have h2 := congrArg Subtype.val (b.sum_repr ⟨q i, hqP i⟩)
        calc ∑ k, Tm k i • p k = ((∑ k, b.repr ⟨q i, hqP i⟩ k • b k : P) : F[X]) := by
              rw [Submodule.coe_sum]
              rfl
          _ = q i := h2
      have hqdeg : ∀ i, (q i).natDegree ≤ D := fun i => hdegP _ (hqP i)
      have hΔq : (foldedWronskian γ q).det ≠ 0 := (lemma_2_4' γ D s q hqdeg hγ).1 hqli
      have hcomb := det_comb γ p Tm
      rw [hq_eq] at hcomb
      have hTm : Tm.det ≠ 0 := by
        intro h0
        rw [h0, C_0, mul_zero] at hcomb
        exact hΔq hcomb
      have hdvd := dvd_det_of_cols (foldedWronskian γ q) (α * γ ^ ℓ)
        (Finset.univ.filter (fun i => q i ∈ foldedRootSpace γ r α)) (by
          intro i hi j
          have hiR := (mem_frs γ r α (q i)).1 (Finset.mem_filter.1 hi).2
          simp only [foldedWronskian, IsRoot, eval_comp, eval_mul, eval_C, eval_X]
          have hlt : ℓ + (j : ℕ) < r := by have := j.2; omega
          have := hiR ⟨ℓ + j, hlt⟩
          simp only at this
          rw [← this]
          congr 1
          rw [pow_add]
          ring)
      rw [hcomb] at hdvd
      have hdvd' : (X - C (α * γ ^ ℓ)) ^ (Finset.univ.filter
          (fun i => q i ∈ foldedRootSpace γ r α)).card ∣ (foldedWronskian γ p).det :=
        (IsUnit.dvd_mul_right (isUnit_C.2 (isUnit_iff_ne_zero.2 hTm))).1 hdvd
      have := (le_rootMultiplicity_iff hΔ).2 hdvd'
      exact le_trans hcard this
    calc (∑ α ∈ T, m α) * (r - s + 1) = ∑ x ∈ T ×ˢ Finset.range (r - s + 1), m x.1 := by
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro α _
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
      _ ≤ ∑ x ∈ T ×ˢ Finset.range (r - s + 1),
            rootMultiplicity (x.1 * γ ^ x.2) (foldedWronskian γ p).det := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_product, Finset.mem_range] at hx
          exact key x.1 hx.1 x.2 hx.2
      _ = ∑ a ∈ (T ×ˢ Finset.range (r - s + 1)).image (fun x : F × ℕ => x.1 * γ ^ x.2),
            rootMultiplicity a (foldedWronskian γ p).det := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          apply hinj _ _ hxy
          · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Finset.mem_coe,
              Set.mem_Iio] at hx ⊢
            exact ⟨hx.1, by omega⟩
          · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Finset.mem_coe,
              Set.mem_Iio] at hy ⊢
            exact ⟨hy.1, by omega⟩
      _ ≤ (foldedWronskian γ p).det.natDegree := sum_rootMult_le _ _
      _ ≤ s * D := hΔdeg
  have hpos : (0 : ℚ) < (r : ℚ) - s + 1 := by
    have : (s : ℚ) ≤ r := by exact_mod_cast hrs
    linarith
  have hcast : ((r - s + 1 : ℕ) : ℚ) = (r : ℚ) - s + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hrs, Nat.cast_one]
  have hmainQ : ((∑ α ∈ T, m α : ℕ) : ℚ) * ((r : ℚ) - s + 1) ≤ (s : ℚ) * D := by
    rw [← hcast]
    exact_mod_cast hmain
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    calc (({α : F | α ∈ T ∧ IsFoldedRootOfSpace γ r P α}.ncard : ℕ) : ℚ) * ((r : ℚ) - s + 1)
        ≤ ((∑ α ∈ T, m α : ℕ) : ℚ) * ((r : ℚ) - s + 1) := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          exact_mod_cast hpart1
      _ ≤ (s : ℚ) * D := hmainQ
  · rw [le_div_iff₀ hpos]
    exact hmainQ

end BMW26


namespace BMW32
open Polynomial Matrix BipMatchNC.Weighted

variable {F : Type*} [Field F]

theorem order_mono {γ : F} {m m' : ℕ} (h : OrderAtLeast γ m) (hm : m' ≤ m) : OrderAtLeast γ m' :=
  ⟨h.1, fun k hk hk' => h.2 k hk (lt_of_lt_of_le hk' hm)⟩

theorem col_lt (n : ℕ) (i : Fin n) (t : Fin (n - 1)) : n + (i : ℕ) * (n - 1) + t < n * n := by
  have hi : (i : ℕ) + 1 ≤ n := i.2
  have h1 : ((i : ℕ) + 1) * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
  have h2 : n + n * (n - 1) = n * n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : n * n = n * (n - 1) + n * 1 := by rw [← mul_add]; congr 1; omega
      omega
  have ht := t.2
  have h3 : ((i : ℕ) + 1) * (n - 1) = (i : ℕ) * (n - 1) + (n - 1) := by ring
  omega

def col (n : ℕ) (i : Fin n) (t : Fin (n - 1)) : Fin (n * n) := ⟨n + (i : ℕ) * (n - 1) + t, col_lt n i t⟩

theorem extAdj_col (n : ℕ) (G : BipGraph n) (i i' : Fin n) (t : Fin (n - 1)) :
    extAdj G i' (col n i t) = true ↔ i' = i := by
  unfold extAdj col
  simp only [Fin.val_mk]
  have hge : ¬ (n + (i : ℕ) * (n - 1) + t < n) := by omega
  rw [dif_neg hge, decide_eq_true_iff]
  have ht := t.2
  constructor
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    rcases lt_trichotomy (i' : ℕ) i with hlt | heq | hgt
    · exfalso
      have : ((i' : ℕ) + 1) * (n - 1) ≤ (i : ℕ) * (n - 1) := Nat.mul_le_mul_right _ hlt
      have h3 : ((i' : ℕ) + 1) * (n - 1) = (i' : ℕ) * (n - 1) + (n - 1) := by ring
      omega
    · exact heq
    · exfalso
      have : ((i : ℕ) + 1) * (n - 1) ≤ (i' : ℕ) * (n - 1) := Nat.mul_le_mul_right _ hgt
      have h3 : ((i : ℕ) + 1) * (n - 1) = (i : ℕ) * (n - 1) + (n - 1) := by ring
      omega
  · intro h
    rw [h]
    have h3 : ((i : ℕ) + 1) * (n - 1) = (i : ℕ) * (n - 1) + (n - 1) := by ring
    constructor <;> omega

theorem col_inj (n : ℕ) : Function.Injective (fun x : Fin n × Fin (n - 1) => col n x.1 x.2) := by
  rintro ⟨i, t⟩ ⟨i', t'⟩ h
  have hv : n + (i : ℕ) * (n - 1) + t = n + (i' : ℕ) * (n - 1) + t' := congrArg Fin.val h
  have ht := t.2
  have ht' := t'.2
  have hii : (i : ℕ) = i' := by
    rcases lt_trichotomy (i : ℕ) i' with hlt | heq | hgt
    · exfalso
      have : ((i : ℕ) + 1) * (n - 1) ≤ (i' : ℕ) * (n - 1) := Nat.mul_le_mul_right _ hlt
      have h3 : ((i : ℕ) + 1) * (n - 1) = (i : ℕ) * (n - 1) + (n - 1) := by ring
      omega
    · exact heq
    · exfalso
      have : ((i' : ℕ) + 1) * (n - 1) ≤ (i : ℕ) * (n - 1) := Nat.mul_le_mul_right _ hgt
      have h3 : ((i' : ℕ) + 1) * (n - 1) = (i' : ℕ) * (n - 1) + (n - 1) := by ring
      omega
  have htt : (t : ℕ) = t' := by rw [hii] at hv; omega
  exact Prod.ext (Fin.ext hii) (Fin.ext htt)

theorem coeff_blockPoly {n D : ℕ} (p : Fin n × Fin D → F) (i : Fin n) (k : Fin D) :
    (blockPoly p i).coeff k = p (i, k) := by
  unfold blockPoly
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · rw [coeff_monomial, if_pos rfl]
  · intro b _ hb
    rw [coeff_monomial, if_neg (fun h => hb (Fin.ext h))]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem eval_blockPoly {n D : ℕ} (p : Fin n × Fin D → F) (i : Fin n) (x : F) :
    (blockPoly p i).eval x = ∑ k : Fin D, p (i, k) * x ^ (k : ℕ) := by
  unfold blockPoly
  rw [eval_finsetSum]
  simp [eval_monomial]

theorem degree_blockPoly_lt {n D : ℕ} (p : Fin n × Fin D → F) (i : Fin n) :
    (blockPoly p i).degree < D := by
  have : blockPoly p i = ∑ k : Fin D, C (p (i, k)) * X ^ (k : ℕ) := by
    unfold blockPoly
    simp [C_mul_X_pow_eq_monomial]
  rw [this]
  exact degree_sum_fin_lt _

theorem claim (n r δ : ℕ) (G : BipGraph n) (γ : F)
    (α : Fin (n * n) → F) (hγ : OrderAtLeast γ (n * r))
    (hα : Function.Injective fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))
    (hδ : n ≤ δ) (hr : n ^ 2 * δ < r)
    (p : Fin n × Fin (n * (r - δ)) → F)
    (hp : Matrix.vecMul p (matchingMatrix γ α r (n * (r - δ)) G) = 0) :
    LinearIndependent F fun i : {i : Fin n // ∃ k, p (i, k) ≠ 0} => blockPoly p i.1 := by
  classical
  set I := {i : Fin n // ∃ k, p (i, k) ≠ 0}
  set v : I → F[X] := fun i => blockPoly p i.1 with hv
  by_contra hli
  rw [linearIndependent_iff_card_eq_finrank_span] at hli
  have hle := finrank_range_le_card (R := F) v
  set P : Submodule F F[X] := Submodule.span F (Set.range v) with hP
  set s := Module.finrank F P with hs
  set t := Fintype.card I with ht
  have hst : s < t := lt_of_le_of_ne hle (fun h => hli h.symm)
  have htn : t ≤ n := by
    rw [ht]
    exact (Fintype.card_subtype_le _).trans (by simp)
  -- nonzero vectors
  have hv0 : ∀ i : I, v i ≠ 0 := by
    intro i h0
    obtain ⟨k, hk⟩ := i.2
    apply hk
    rw [← coeff_blockPoly p i.1 k]
    have : blockPoly p i.1 = 0 := h0
    rw [this, coeff_zero]
  have hvP : ∀ i : I, v i ∈ P := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hI : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : t = 0 := Fintype.card_eq_zero
    omega
  obtain ⟨i0⟩ := hI
  have hn1 : 1 ≤ n := by have := i0.1.2; omega
  -- degree bound
  have hPdeg : P ≤ Polynomial.degreeLE F ((n * (r - δ) : ℕ) : WithBot ℕ) := by
    rw [hP, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_degreeLE]
    exact (degree_blockPoly_lt p i.1).le
  haveI : FiniteDimensional F P := FiniteDimensional.span_of_finite F (Set.finite_range v)
  have hs1 : 1 ≤ s := by
    have h1 : Module.finrank F (F ∙ v i0) = 1 := finrank_span_singleton (hv0 i0)
    have h2 : (F ∙ v i0) ≤ P := (Submodule.span_singleton_le_iff_mem _ _).2 (hvP i0)
    have := Submodule.finrank_mono h2
    omega
  have hδr : δ < r := by
    have : n ≤ n ^ 2 := by nlinarith
    have : δ ≤ n ^ 2 * δ := by nlinarith
    omega
  have hsr : s ≤ r := by omega
  -- order bound
  have hγ' : OrderAtLeast γ (n * (r - δ) + 1) := by
    apply order_mono hγ
    have e1 : n * (r - δ) + n * δ = n * r := by rw [← mul_add, Nat.sub_add_cancel hδr.le]
    have e2 : 1 ≤ n * δ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  -- private columns
  let J : Finset (Fin (n * n)) :=
    (Finset.univ.filter (fun x : Fin n × Fin (n - 1) => ∃ k, p (x.1, k) ≠ 0)).image
      (fun x => col n x.1 x.2)
  have hJcard : J.card = t * (n - 1) := by
    rw [Finset.card_image_of_injective _ (col_inj n)]
    have : (Finset.univ.filter (fun x : Fin n × Fin (n - 1) => ∃ k, p (x.1, k) ≠ 0)) =
        (Finset.univ.filter (fun i : Fin n => ∃ k, p (i, k) ≠ 0)) ×ˢ Finset.univ := by
      ext x; simp
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, ht,
      Fintype.card_subtype]
  have hα0 : Function.Injective α := by
    intro a b hab
    have := @hα (a, ⟨0, by omega⟩) (b, ⟨0, by omega⟩) (by simpa using hab)
    exact congrArg Prod.fst this
  let T' : Finset F := J.image α
  have hT'card : T'.card = t * (n - 1) := by
    rw [Finset.card_image_of_injective _ hα0, hJcard]
  have hTset : {x : F | ∃ a ∈ T', ∃ ℓ : ℕ, ℓ < r ∧ x = a * γ ^ ℓ}.ncard = T'.card * r := by
    have hset : {x : F | ∃ a ∈ T', ∃ ℓ : ℕ, ℓ < r ∧ x = a * γ ^ ℓ} =
        ↑((J ×ˢ (Finset.univ : Finset (Fin r))).image
          (fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))) := by
      ext x
      simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, T', Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨j, hj, rfl⟩, ℓ, hℓ, rfl⟩
        exact ⟨j, ⟨ℓ, hℓ⟩, hj, rfl⟩
      · rintro ⟨j, ℓ, hj, rfl⟩
        exact ⟨α j, ⟨j, hj, rfl⟩, ℓ, ℓ.2, rfl⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hα,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, hT'card, hJcard]
  -- every point of T' is a folded root of P
  have hroots : ∀ a ∈ T', IsFoldedRootOfSpace γ r P a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨⟨i, tt⟩, hit, rfl⟩ := Finset.mem_image.1 hj
    have hi : ∃ k, p (i, k) ≠ 0 := (Finset.mem_filter.1 hit).2
    refine ⟨blockPoly p i, hvP ⟨i, hi⟩, hv0 ⟨i, hi⟩, ?_⟩
    intro ℓ hℓ
    have h0 := congrFun hp (col n i tt, ⟨ℓ, hℓ⟩)
    simp only [vecMul, dotProduct, Pi.zero_apply] at h0
    rw [eval_blockPoly, ← h0, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro k _
      simp only [matchingMatrix, (extAdj_col n G i i tt).2 rfl, if_true, foldedVandermonde]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro k _
      have : extAdj G b (col n i tt) = false := by
        cases h : extAdj G b (col n i tt)
        · rfl
        · exact absurd ((extAdj_col n G i b tt).1 h) hb
      simp only [matchingMatrix, this, Bool.false_eq_true, if_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hmain := (BMW26.main T' γ r (n * (r - δ)) s hTset hγ' P hPdeg rfl hsr).1
  have hall : {a : F | a ∈ T' ∧ IsFoldedRootOfSpace γ r P a} = ↑T' := by
    ext a
    simp only [Set.mem_setOf_eq, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, hroots a h⟩⟩
  rw [hall, Set.ncard_coe_finset, hT'card] at hmain
  -- arithmetic contradiction
  have hpos : (0 : ℚ) < (r : ℚ) - s + 1 := by
    have : (s : ℚ) ≤ r := by exact_mod_cast hsr
    linarith
  rw [le_div_iff₀ hpos] at hmain
  have hDq : ((n * (r - δ) : ℕ) : ℚ) = (n : ℚ) * ((r : ℚ) - δ) := by
    rw [Nat.cast_mul, Nat.cast_sub hδr.le]
  rw [hDq] at hmain
  have hn1q : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [Nat.cast_mul, hn1q] at hmain
  have hsq : (s : ℚ) + 1 ≤ t := by exact_mod_cast hst
  have htq : (t : ℚ) ≤ n := by exact_mod_cast htn
  have hnδ : (n : ℚ) ≤ δ := by exact_mod_cast hδ
  have hs1q : (1 : ℚ) ≤ s := by exact_mod_cast hs1
  have hn1' : (1 : ℚ) ≤ n := by exact_mod_cast hn1
  have hsn : (s : ℚ) * n ≤ t * (n - 1) := by nlinarith
  have hgap : (r : ℚ) - δ < (r : ℚ) - s + 1 := by linarith
  have hsnpos : (0 : ℚ) < s * n := by positivity
  have h1 : (s : ℚ) * n * ((r : ℚ) - s + 1) ≤ t * (n - 1) * ((r : ℚ) - s + 1) :=
    mul_le_mul_of_nonneg_right hsn hpos.le
  have h2 : (s : ℚ) * n * ((r : ℚ) - δ) < (s : ℚ) * n * ((r : ℚ) - s + 1) :=
    mul_lt_mul_of_pos_left hgap hsnpos
  nlinarith

end BMW32

namespace BMW31
open Polynomial Matrix BipMatchNC.Weighted BMW32

variable {F : Type*} [Field F]

theorem rank_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (M : Matrix ι κ F) :
    M.rank = Fintype.card ι ↔ ∀ p : ι → F, Matrix.vecMul p M = 0 → p = 0 := by
  rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
  have h := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  rw [Module.finrank_fintype_fun_eq_card] at h
  constructor
  · intro hr p hp
    have h0 : Module.finrank F (LinearMap.ker M.vecMulLinear) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at h0
    have : p ∈ LinearMap.ker M.vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.coe_vecMulLinear]; exact hp
    rw [h0, Submodule.mem_bot] at this
    exact this
  · intro hinj
    have h0 : LinearMap.ker M.vecMulLinear = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro p hp
      rw [Matrix.coe_vecMulLinear] at hp
      exact hinj p hp
    rw [h0, finrank_bot] at h
    omega

def emb (n : ℕ) (j : Fin n) : Fin (n * n) := ⟨j, lt_of_lt_of_le j.2 (Nat.le_mul_self n)⟩

theorem extAdj_emb {n : ℕ} (G : BipGraph n) (i j : Fin n) : extAdj G i (emb n j) = G.adj i j := by
  unfold extAdj emb
  simp [j.2]

theorem bound (n r D s : ℕ) (γ : F) (α : Fin (n * n) → F) (hr0 : 0 < r)
    (hα : Function.Injective fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))
    (hγ' : OrderAtLeast γ (D + 1)) (P : Submodule F F[X])
    (hP : P ≤ Polynomial.degreeLE F (D : WithBot ℕ)) (hs : Module.finrank F P = s) (hsr : s ≤ r)
    (J : Finset (Fin (n * n))) (hJ : ∀ j ∈ J, IsFoldedRootOfSpace γ r P (α j)) :
    (J.card : ℚ) ≤ (s : ℚ) * D / ((r : ℚ) - s + 1) := by
  classical
  have hα0 : Function.Injective α := by
    intro a b hab
    have := @hα (a, ⟨0, hr0⟩) (b, ⟨0, hr0⟩) (by simpa using hab)
    exact congrArg Prod.fst this
  let T' : Finset F := J.image α
  have hT'card : T'.card = J.card := Finset.card_image_of_injective _ hα0
  have hTset : {x : F | ∃ a ∈ T', ∃ ℓ : ℕ, ℓ < r ∧ x = a * γ ^ ℓ}.ncard = T'.card * r := by
    have hset : {x : F | ∃ a ∈ T', ∃ ℓ : ℕ, ℓ < r ∧ x = a * γ ^ ℓ} =
        ↑((J ×ˢ (Finset.univ : Finset (Fin r))).image
          (fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))) := by
      ext x
      simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_product, Finset.mem_univ, and_true, Prod.exists, T', Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨j, hj, rfl⟩, ℓ, hℓ, rfl⟩
        exact ⟨j, ⟨ℓ, hℓ⟩, hj, rfl⟩
      · rintro ⟨j, ℓ, hj, rfl⟩
        exact ⟨α j, ⟨j, hj, rfl⟩, ℓ, ℓ.2, rfl⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hα,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, hT'card]
  have hmain := (BMW26.main T' γ r D s hTset hγ' P hP hs hsr).1
  have hall : {a : F | a ∈ T' ∧ IsFoldedRootOfSpace γ r P a} = ↑T' := by
    ext a
    simp only [Set.mem_setOf_eq, Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
    exact hJ j hj
  rw [hall, Set.ncard_coe_finset, hT'card] at hmain
  exact hmain

theorem forward (n r δ : ℕ) (G : BipGraph n) (γ : F)
    (α : Fin (n * n) → F) (hγ : OrderAtLeast γ (n * r))
    (hα : Function.Injective fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))
    (hδ : n ≤ δ) (hr : n ^ 2 * δ < r) (π : Equiv.Perm (Fin n))
    (hπ : ∀ u, G.adj u (π u) = true)
    (p : Fin n × Fin (n * (r - δ)) → F)
    (hp : Matrix.vecMul p (matchingMatrix γ α r (n * (r - δ)) G) = 0) : p = 0 := by
  classical
  by_contra hp0
  obtain ⟨⟨i0, k0⟩, hk0⟩ : ∃ a, p a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp0 (funext h)
  set I := {i : Fin n // ∃ k, p (i, k) ≠ 0}
  set v : I → F[X] := fun i => blockPoly p i.1 with hv
  have hli : LinearIndependent F v := claim n r δ G γ α hγ hα hδ hr p hp
  set P : Submodule F F[X] := Submodule.span F (Set.range v) with hP
  set t := Fintype.card I with ht
  have hs : Module.finrank F P = t := finrank_span_eq_card hli
  have htn : t ≤ n := by
    rw [ht]
    exact (Fintype.card_subtype_le _).trans (by simp)
  have ht1 : 1 ≤ t := Fintype.card_pos_iff.2 ⟨⟨i0, k0, hk0⟩⟩
  have hn1 : 1 ≤ n := by have := i0.2; omega
  have hv0 : ∀ i : I, v i ≠ 0 := by
    intro i h0
    obtain ⟨k, hk⟩ := i.2
    apply hk
    rw [← coeff_blockPoly p i.1 k]
    have : blockPoly p i.1 = 0 := h0
    rw [this, coeff_zero]
  have hvP : ∀ i : I, v i ∈ P := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hPdeg : P ≤ Polynomial.degreeLE F ((n * (r - δ) : ℕ) : WithBot ℕ) := by
    rw [hP, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_degreeLE]
    exact (degree_blockPoly_lt p i.1).le
  have hδr : δ < r := by
    have : n ≤ n ^ 2 := by nlinarith
    have : δ ≤ n ^ 2 * δ := by nlinarith
    omega
  have htr : t ≤ r := by omega
  have hr0 : 0 < r := by omega
  have hγ' : OrderAtLeast γ (n * (r - δ) + 1) := by
    apply order_mono hγ
    have e1 : n * (r - δ) + n * δ = n * r := by rw [← mul_add, Nat.sub_add_cancel hδr.le]
    have e2 : 1 ≤ n * δ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  let Jp : Finset (Fin (n * n)) :=
    (Finset.univ.filter (fun x : Fin n × Fin (n - 1) => ∃ k, p (x.1, k) ≠ 0)).image
      (fun x => col n x.1 x.2)
  let Je : Finset (Fin (n * n)) :=
    (Finset.univ.filter (fun i : Fin n => ∃ k, p (i, k) ≠ 0)).image (fun i => emb n (π i))
  have hJpcard : Jp.card = t * (n - 1) := by
    rw [Finset.card_image_of_injective _ (col_inj n)]
    have : (Finset.univ.filter (fun x : Fin n × Fin (n - 1) => ∃ k, p (x.1, k) ≠ 0)) =
        (Finset.univ.filter (fun i : Fin n => ∃ k, p (i, k) ≠ 0)) ×ˢ Finset.univ := by
      ext x; simp
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, ht,
      Fintype.card_subtype]
  have hJecard : Je.card = t := by
    rw [Finset.card_image_of_injective, ht, Fintype.card_subtype]
    intro a b hab
    apply π.injective
    apply Fin.ext
    have := congrArg Fin.val hab
    exact this
  have hdisj : Disjoint Jp Je := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨⟨i, tt⟩, _, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨i', _, he⟩ := Finset.mem_image.1 hj'
    have h1 := congrArg Fin.val he
    change ((π i' : Fin n) : ℕ) = n + (i : ℕ) * (n - 1) + tt at h1
    have := (π i').2
    omega
  have hrootP : ∀ j ∈ Jp, IsFoldedRootOfSpace γ r P (α j) := by
    intro j hj
    obtain ⟨⟨i, tt⟩, hit, rfl⟩ := Finset.mem_image.1 hj
    have hi : ∃ k, p (i, k) ≠ 0 := (Finset.mem_filter.1 hit).2
    refine ⟨blockPoly p i, hvP ⟨i, hi⟩, hv0 ⟨i, hi⟩, ?_⟩
    intro ℓ hℓ
    have h0 := congrFun hp (col n i tt, ⟨ℓ, hℓ⟩)
    simp only [vecMul, dotProduct, Pi.zero_apply] at h0
    rw [eval_blockPoly, ← h0, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro k _
      simp only [matchingMatrix, (extAdj_col n G i i tt).2 rfl, if_true, foldedVandermonde]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro k _
      have : extAdj G b (col n i tt) = false := by
        cases h : extAdj G b (col n i tt)
        · rfl
        · exact absurd ((extAdj_col n G i b tt).1 h) hb
      simp only [matchingMatrix, this, Bool.false_eq_true, if_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hrootE : ∀ j ∈ Je, IsFoldedRootOfSpace γ r P (α j) := by
    intro j hj
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.1 hj
    have hi1' : ∃ k, p (i1, k) ≠ 0 := (Finset.mem_filter.1 hi1).2
    let g : I → F := fun i => if G.adj i.1 (π i1) = true then 1 else 0
    refine ⟨∑ i, g i • v i, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hvP i)),
      ?_, ?_⟩
    · intro h0
      have := (Fintype.linearIndependent_iff.1 hli) g h0 ⟨i1, hi1'⟩
      simp [g, hπ i1] at this
    · intro ℓ hℓ
      have h0 := congrFun hp (emb n (π i1), ⟨ℓ, hℓ⟩)
      simp only [vecMul, dotProduct, Pi.zero_apply] at h0
      rw [Fintype.sum_prod_type] at h0
      rw [eval_finsetSum]
      refine Eq.trans ?_ h0
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => ∃ k, p (i, k) ≠ 0)]
      have hz : ∑ i : {i : Fin n // ¬ ∃ k, p (i, k) ≠ 0}, ∑ k, p (i.1, k) *
          matchingMatrix γ α r (n * (r - δ)) G (i.1, k) (emb n (π i1), ⟨ℓ, hℓ⟩) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro k _
        have : p (i.1, k) = 0 := by
          by_contra hne
          exact i.2 ⟨k, hne⟩
        rw [this, zero_mul]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_smul, smul_eq_mul]
      show g i * eval _ (blockPoly p i.1) = _
      rw [eval_blockPoly]
      by_cases ha : G.adj i.1 (π i1) = true
      · simp [g, ha, matchingMatrix, extAdj_emb, foldedVandermonde]
      · simp [g, ha, matchingMatrix, extAdj_emb]
  have hb := bound n r (n * (r - δ)) t γ α hr0 hα hγ' P hPdeg hs htr (Jp ∪ Je)
    (fun j hj => (Finset.mem_union.1 hj).elim (hrootP j) (hrootE j))
  rw [Finset.card_union_of_disjoint hdisj, hJpcard, hJecard] at hb
  have e : t * (n - 1) + t = t * n := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [e] at hb
  have hpos : (0 : ℚ) < (r : ℚ) - t + 1 := by
    have : (t : ℚ) ≤ r := by exact_mod_cast htr
    linarith
  rw [le_div_iff₀ hpos] at hb
  have hDq : ((n * (r - δ) : ℕ) : ℚ) = (n : ℚ) * ((r : ℚ) - δ) := by
    rw [Nat.cast_mul, Nat.cast_sub hδr.le]
  rw [hDq, Nat.cast_mul] at hb
  have htq : (t : ℚ) ≤ n := by exact_mod_cast htn
  have hnδ : (n : ℚ) ≤ δ := by exact_mod_cast hδ
  have ht1q : (1 : ℚ) ≤ t := by exact_mod_cast ht1
  have hn1' : (1 : ℚ) ≤ n := by exact_mod_cast hn1
  have hgap : (r : ℚ) - δ < (r : ℚ) - t + 1 := by linarith
  have htnpos : (0 : ℚ) < t * n := by positivity
  have h2 : (t : ℚ) * n * ((r : ℚ) - δ) < (t : ℚ) * n * ((r : ℚ) - t + 1) :=
    mul_lt_mul_of_pos_left hgap htnpos
  nlinarith

theorem backward (n r δ : ℕ) (G : BipGraph n) (γ : F) (α : Fin (n * n) → F)
    (hδ : n ≤ δ) (hr : n ^ 2 * δ < r)
    (hinj : ∀ p : Fin n × Fin (n * (r - δ)) → F,
      Matrix.vecMul p (matchingMatrix γ α r (n * (r - δ)) G) = 0 → p = 0) :
    G.HasPM := by
  classical
  by_contra hno
  have hhall : ¬ ∀ S : Finset (Fin n), S.card ≤
      (S.biUnion (fun i => Finset.univ.filter (fun j => G.adj i j = true))).card := by
    intro h
    obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 h
    apply hno
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
    intro u
    have := hfm u
    simpa using this
  push_neg at hhall
  obtain ⟨S, hS⟩ := hhall
  set N := S.biUnion (fun i => Finset.univ.filter (fun j => G.adj i j = true)) with hN
  have hc1 : 1 ≤ S.card := by omega
  have hcn : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have hn1 : 1 ≤ n := by omega
  have hδr : δ < r := by
    have : n ≤ n ^ 2 := by nlinarith
    have : δ ≤ n ^ 2 * δ := by nlinarith
    omega
  let C : Finset (Fin (n * n)) := Finset.univ.filter (fun j => ∃ i ∈ S, extAdj G i j = true)
  have hCsub : C ⊆ N.image (emb n) ∪
      (S ×ˢ (Finset.univ : Finset (Fin (n - 1)))).image (fun x => col n x.1 x.2) := by
    intro j hj
    obtain ⟨i, hiS, hij⟩ := (Finset.mem_filter.1 hj).2
    rw [Finset.mem_union]
    by_cases hjn : (j : ℕ) < n
    · left
      rw [Finset.mem_image]
      refine ⟨⟨j, hjn⟩, ?_, Fin.ext rfl⟩
      rw [hN, Finset.mem_biUnion]
      refine ⟨i, hiS, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have : j = emb n ⟨j, hjn⟩ := Fin.ext rfl
      rw [this, extAdj_emb] at hij
      exact hij
    · right
      rw [Finset.mem_image]
      unfold extAdj at hij
      rw [dif_neg hjn, decide_eq_true_iff] at hij
      have h3 : ((i : ℕ) + 1) * (n - 1) = (i : ℕ) * (n - 1) + (n - 1) := by ring
      refine ⟨(i, ⟨(j : ℕ) - n - (i : ℕ) * (n - 1), by omega⟩),
        Finset.mem_product.2 ⟨hiS, Finset.mem_univ _⟩, ?_⟩
      apply Fin.ext
      show n + (i : ℕ) * (n - 1) + ((j : ℕ) - n - (i : ℕ) * (n - 1)) = j
      omega
  have hCcard : C.card + 1 ≤ S.card * n := by
    have h1 := Finset.card_le_card hCsub
    have h2 := Finset.card_union_le (N.image (emb n))
      ((S ×ˢ (Finset.univ : Finset (Fin (n - 1)))).image (fun x => col n x.1 x.2))
    have h3 := Finset.card_image_le (s := N) (f := emb n)
    have h4 := Finset.card_image_le (s := S ×ˢ (Finset.univ : Finset (Fin (n - 1))))
      (f := fun x => col n x.1 x.2)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h4
    have h5 : S.card * (n - 1) + S.card = S.card * n := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  let M := matchingMatrix γ α r (n * (r - δ)) G
  let Φ : (Fin n × Fin (n * (r - δ)) → F) →ₗ[F]
      ((↥C × Fin r → F) × ({a : Fin n × Fin (n * (r - δ)) // a.1 ∉ S} → F)) :=
    (LinearMap.pi (fun c : ↥C × Fin r =>
      (LinearMap.proj ((c.1 : Fin (n * n)), c.2)) ∘ₗ M.vecMulLinear)).prod
      (LinearMap.pi (fun a : {a : Fin n × Fin (n * (r - δ)) // a.1 ∉ S} => LinearMap.proj a.1))
  have hdim : Module.finrank F
      ((↥C × Fin r → F) × ({a : Fin n × Fin (n * (r - δ)) // a.1 ∉ S} → F)) <
      Module.finrank F (Fin n × Fin (n * (r - δ)) → F) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    have hc : Fintype.card {a : Fin n × Fin (n * (r - δ)) // a.1 ∉ S} =
        (n - S.card) * (n * (r - δ)) := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter (fun a : Fin n × Fin (n * (r - δ)) => a.1 ∉ S)) =
          Sᶜ ×ˢ Finset.univ := by
        ext a; simp
      rw [this, Finset.card_product, Finset.card_compl, Fintype.card_fin, Finset.card_univ,
        Fintype.card_fin]
    rw [hc]
    have hx : C.card * r + r ≤ S.card * n * r := by
      have := Nat.mul_le_mul_right r hCcard
      rw [add_mul, one_mul] at this
      exact this
    have e1 : n * (n * (r - δ)) = (n - S.card) * (n * (r - δ)) + S.card * (n * (r - δ)) := by
      rw [← add_mul, Nat.sub_add_cancel hcn]
    have e2 : S.card * (n * (r - δ)) + S.card * n * δ = S.card * n * r := by
      have : S.card * (n * (r - δ)) + S.card * n * δ = S.card * n * ((r - δ) + δ) := by ring
      rw [this, Nat.sub_add_cancel hδr.le]
    have e3 : S.card * n * δ < r := by
      have : S.card * n * δ ≤ n ^ 2 * δ := by
        rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcn)
      omega
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim
  obtain ⟨p, hpk, hp0⟩ := (Submodule.ne_bot_iff _).1 hker
  apply hp0
  apply hinj
  rw [LinearMap.mem_ker] at hpk
  have hpk1 := congrArg Prod.fst hpk
  have hpk2 := congrArg Prod.snd hpk
  funext b
  obtain ⟨j, ℓ⟩ := b
  by_cases hjC : j ∈ C
  · have := congrFun hpk1 (⟨j, hjC⟩, ℓ)
    simpa [Φ, M] using this
  · simp only [vecMul, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    rintro ⟨i, k⟩ _
    by_cases hiS : i ∈ S
    · have : extAdj G i j = false := by
        cases h : extAdj G i j
        · rfl
        · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hiS, h⟩) hjC
      simp [matchingMatrix, this]
    · have := congrFun hpk2 ⟨(i, k), hiS⟩
      simp [Φ] at this
      simp [this]

theorem main {F : Type*} [Field F] (n r δ : ℕ) (G : BipGraph n) (γ : F)
    (α : Fin (n * n) → F) (hγ : OrderAtLeast γ (n * r))
    (hα : Function.Injective fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))
    (hδ : n ≤ δ) (hr : n ^ 2 * δ < r) :
    G.HasPM ↔ (matchingMatrix γ α r (n * (r - δ)) G).rank = n * (n * (r - δ)) := by
  classical
  have hcard : n * (n * (r - δ)) = Fintype.card (Fin n × Fin (n * (r - δ))) := by simp
  rw [hcard, rank_iff]
  constructor
  · rintro ⟨π, hπ⟩ p hp
    exact forward n r δ G γ α hγ hα hδ hr π hπ p hp
  · exact backward n r δ G γ α hδ hr

end BMW31

open BipMatchNC.Weighted in
theorem solution {F : Type*} [Field F] (n r δ : ℕ) (G : BipGraph n) (γ : F)
    (α : Fin (n * n) → F) (hγ : OrderAtLeast γ (n * r))
    (hα : Function.Injective fun x : Fin (n * n) × Fin r => α x.1 * γ ^ (x.2 : ℕ))
    (hδ : n ≤ δ) (hr : n ^ 2 * δ < r) :
    G.HasPM ↔ (matchingMatrix γ α r (n * (r - δ)) G).rank = n * (n * (r - δ)) :=
  BMW31.main n r δ G γ α hγ hα hδ hr

#print axioms solution

-- Prove2me | solution 1 for AdvFTQC.Codes.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:44:08.926803+00:00
-- url     : https://prove2.me/submissions/35b6144b-caeb-48ab-93ee-e197fec70a59

import Mathlib
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode
import Theorems.hex_95.hex_91.Thm_AdvFTQC_Codes_lemma_4_6
import Theorems.hex_b9.hex_b3.Thm_AdvFTQC_Codes_lemma_4_3

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false

open AdvFTQC.Codes

namespace T42

section Reindex

variable {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (σ : κ ≃ ι)
  (N : ι → Type*) [∀ i, Fintype (N i)]

/-- Reindexing the factors of a product code: `v ↦ v ∘ Ψ` with `Ψ = piCongrLeft`. -/
noncomputable def Lmap : ((∀ i, N i) → F) ≃ₗ[F] ((∀ k, N (σ k)) → F) :=
  LinearEquiv.funCongrLeft F F (Equiv.piCongrLeft N σ)

lemma Lmap_apply (v : (∀ i, N i) → F) (y : ∀ k, N (σ k)) :
    Lmap (F := F) σ N v y = v (Equiv.piCongrLeft N σ y) := rfl

lemma Lmap_tensorVec (c : ∀ i, N i → F) :
    Lmap (F := F) σ N (tensorVec c) = tensorVec (fun k => c (σ k)) := by
  funext y
  rw [Lmap_apply]
  unfold tensorVec
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [Equiv.piCongrLeft_apply_apply]

lemma tensorCode_map (C : ∀ i, Submodule F (N i → F)) :
    (tensorCode C).map (Lmap (F := F) σ N : ((∀ i, N i) → F) →ₗ[F] ((∀ k, N (σ k)) → F)) =
      tensorCode (fun k => C (σ k)) := by
  unfold tensorCode
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨w, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun k => c (σ k), fun k => hc (σ k), ?_⟩
    exact Lmap_tensorVec σ N c
  · rintro ⟨c', hc', rfl⟩
    refine ⟨tensorVec (Equiv.piCongrLeft (fun i => N i → F) σ c'), ⟨_, ?_, rfl⟩, ?_⟩
    · intro i
      obtain ⟨k, rfl⟩ := σ.surjective i
      rw [Equiv.piCongrLeft_apply_apply]
      exact hc' k
    · show Lmap σ N _ = _
      rw [Lmap_tensorVec]
      congr 1
      funext k
      rw [Equiv.piCongrLeft_apply_apply]

lemma Lmap_dot (v w : (∀ i, N i) → F) :
    Lmap (F := F) σ N v ⬝ᵥ Lmap σ N w = v ⬝ᵥ w := by
  unfold dotProduct
  simp only [Lmap_apply]
  exact Equiv.sum_comp (Equiv.piCongrLeft N σ) (fun x => v x * w x)

lemma dual_map (W : Submodule F ((∀ i, N i) → F)) :
    dual (W.map (Lmap (F := F) σ N : ((∀ i, N i) → F) →ₗ[F] ((∀ k, N (σ k)) → F))) =
      (dual W).map (Lmap (F := F) σ N : ((∀ i, N i) → F) →ₗ[F] ((∀ k, N (σ k)) → F)) := by
  ext x
  rw [Submodule.mem_map_equiv]
  constructor
  · intro hx w hw
    have := hx (Lmap σ N w) (Submodule.mem_map_of_mem hw)
    rw [← Lmap_dot σ N, LinearEquiv.apply_symm_apply]
    exact this
  · intro hx c hc
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc
    have := hx w hw
    rw [← Lmap_dot σ N, LinearEquiv.apply_symm_apply] at this
    exact this

lemma hamming_Lmap [DecidableEq F] [∀ i, DecidableEq (N i)]
    (v : (∀ i, N i) → F) : hammingNorm (Lmap (F := F) σ N v) = hammingNorm v := by
  unfold hammingNorm
  apply Finset.card_bij' (fun y _ => Equiv.piCongrLeft N σ y)
    (fun x _ => (Equiv.piCongrLeft N σ).symm x)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [Lmap_apply, Equiv.apply_symm_apply]
    exact hx
  · intro y _
    exact Equiv.symm_apply_apply _ y
  · intro x _
    exact Equiv.apply_symm_apply _ x

lemma xDistance_reindex [DecidableEq F] [∀ i, DecidableEq (N i)]
    (C : ∀ i, CSSCode F (N i)) :
    (CSSCode.subsystemProduct (fun k => C (σ k))).xDistance =
      (CSSCode.subsystemProduct C).xDistance := by
  have hX : (CSSCode.subsystemProduct (fun k => C (σ k))).CX =
      (CSSCode.subsystemProduct C).CX.map (Lmap (F := F) σ N : _ →ₗ[F] _) := by
    show tensorCode (fun k => (C (σ k)).CX) = (tensorCode (fun i => (C i).CX)).map _
    exact (tensorCode_map σ N (fun i => (C i).CX)).symm
  have hZ : (CSSCode.subsystemProduct (fun k => C (σ k))).CZ =
      (CSSCode.subsystemProduct C).CZ.map (Lmap (F := F) σ N : _ →ₗ[F] _) := by
    show tensorCode (fun k => (C (σ k)).CZ) = (tensorCode (fun i => (C i).CZ)).map _
    exact (tensorCode_map σ N (fun i => (C i).CZ)).symm
  unfold CSSCode.xDistance
  rw [hX, hZ, dual_map, ← Submodule.map_sup]
  apply le_antisymm
  · refine le_iInf₂ (fun c hc => le_iInf (fun hnot => ?_))
    refine (iInf₂_le (Lmap (F := F) σ N c) (Submodule.mem_map_of_mem hc)).trans ?_
    refine (iInf_le _ ?_).trans ?_
    · intro hmem
      apply hnot
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at hmem
      exact hmem
    · exact le_of_eq (by rw [hamming_Lmap])
  · refine le_iInf₂ (fun c hc => le_iInf (fun hnot => ?_))
    rw [Submodule.mem_map_equiv] at hc
    refine (iInf₂_le ((Lmap (F := F) σ N).symm c) hc).trans ?_
    refine (iInf_le _ ?_).trans ?_
    · intro hmem
      apply hnot
      rw [Submodule.mem_map_equiv]
      exact hmem
    · rw [← hamming_Lmap σ N ((Lmap (F := F) σ N).symm c), LinearEquiv.apply_symm_apply]

lemma zDistance_reindex [DecidableEq F] [∀ i, DecidableEq (N i)]
    (C : ∀ i, CSSCode F (N i)) :
    (CSSCode.subsystemProduct (fun k => C (σ k))).zDistance =
      (CSSCode.subsystemProduct C).zDistance := by
  have := xDistance_reindex σ N (fun i => (⟨(C i).CZ, (C i).CX⟩ : CSSCode F (N i)))
  exact this

end Reindex

section Tower

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The finite set `{x | x ^ M = x}`. -/
def fixSet (M : ℕ) : Finset F := Finset.univ.filter (fun x => x ^ M = x)

lemma mem_fixSet (M : ℕ) (x : F) : x ∈ fixSet M ↔ x ^ M = x := by
  simp [fixSet]

lemma card_fixSet_le (M : ℕ) (hM : 1 < M) : (fixSet (F := F) M).card ≤ M := by
  have hne := FiniteField.X_pow_card_sub_X_ne_zero (K' := F) hM
  calc (fixSet (F := F) M).card ≤ ((X ^ M - X : F[X]).roots.toFinset).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_fixSet] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        simp [hx]
    _ ≤ (X ^ M - X : F[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ M - X : F[X]).natDegree := Polynomial.card_roots' _
    _ = M := FiniteField.X_pow_card_sub_X_natDegree_eq (K' := F) hM

lemma card_fixSet_ge (p : ℕ) [hp : Fact p.Prime] [CharP F p] (m : ℕ) (hm : m ≠ 0)
    (hdvd : m ∣ @Module.finrank (ZMod p) F _ _ (ZMod.algebra F p).toModule) :
    p ^ m ≤ (fixSet (F := F) (p ^ m)).card := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hfr : Module.finrank (ZMod p) (GaloisField p m) = m := GaloisField.finrank p hm
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
    (K := GaloisField p m) (L := F) (by rw [hfr]; exact hdvd)
  haveI := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p m hm
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x => φ x) ?_ ?_
  · intro x _
    rw [Finset.mem_coe, mem_fixSet, ← map_pow, Finset.card_univ, FiniteField.pow_card]
  · intro x _ y _ h
    exact φ.injective h

/-- An element of `F` is fixed by the `|K|^d`-power map, where `d` is its degree over `K`. -/
lemma pow_card_pow_natDegree (K : Subfield F) (a : F) :
    a ^ (Nat.card K ^ (minpoly K a).natDegree) = a := by
  have hint : IsIntegral K a := by
    refine ⟨X ^ Fintype.card F - X, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      rw [degree_X]
      exact_mod_cast Fintype.one_lt_card
    · simp [FiniteField.pow_card]
  have hirr := minpoly.irreducible hint
  have hdvd := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X
    (n := (minpoly K a).natDegree)).mp dvd_rfl
  have h0 : aeval a (X ^ (Nat.card K) ^ (minpoly K a).natDegree - X : K[X]) = 0 :=
    Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval K a)
  simp only [map_sub, map_pow, aeval_X] at h0
  exact sub_eq_zero.mp h0

end Tower

section Chain

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The subfield `{x | x ^ (p ^ m) = x}`. -/
def fixField (p : ℕ) [hp : Fact p.Prime] [CharP F p] (m : ℕ) : Subfield F :=
  haveI : ExpChar F p := ExpChar.prime hp.out
  (iterateFrobenius F p m).eqLocusField (RingHom.id F)

lemma mem_fixField (p : ℕ) [hp : Fact p.Prime] [CharP F p] (m : ℕ) (x : F) :
    x ∈ fixField p m ↔ x ^ (p ^ m) = x := by
  haveI : ExpChar F p := ExpChar.prime hp.out
  show (iterateFrobenius F p m) x = (RingHom.id F) x ↔ _
  rw [iterateFrobenius_def, RingHom.id_apply]

lemma fixField_mono (p : ℕ) [Fact p.Prime] [CharP F p] {m m' : ℕ} (h : m ∣ m') :
    fixField (F := F) p m ≤ fixField p m' := by
  intro x hx
  rw [mem_fixField] at hx ⊢
  obtain ⟨t, rfl⟩ := h
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

lemma natCard_fixField (p : ℕ) [Fact p.Prime] [CharP F p] (m : ℕ) :
    Nat.card (fixField (F := F) p m) = (fixSet (F := F) (p ^ m)).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x => by
    rw [mem_fixField, mem_fixSet])

lemma geom_bound (Q : ℕ) (hQ : 2 ≤ Q) : ∀ m : ℕ, 1 ≤ m →
    ∑ d ∈ Finset.Ico 1 m, Q ^ d + Q ≤ Q ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp
    · rw [Finset.sum_Ico_succ_top (by omega)]
      have := ih hpos
      have h2 : 2 * Q ^ m ≤ Q ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [Nat.one_le_pow m Q (by omega)]
      omega

/-- The nested fields, the evaluation sets and the sets `Aᵢ` of Lemma 4.6. -/
lemma exists_tower (u : ℕ) (k n : Fin u → ℕ) (hk : ∀ i, 0 < k i) (hkn : ∀ i, k i < n i)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : ∀ i, n i ≤ q₀) (n' : Fin u → ℕ)
    (hn' : ∀ i, n i ≤ n' i) (hq : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ K : Fin (u + 1) → Subfield F, Monotone K ∧ K (Fin.last u) = ⊤ ∧
      ∃ A E : Fin u → Finset F, (∀ i, (A i).card = k i ∧ (E i).card = n i) ∧
        (∀ i, ∀ x ∈ E i, x ∈ K 0) ∧
        (∀ i : Fin u, ∀ a ∈ A i, a ∈ K i.succ ∧ n i ≤ (minpoly (K i.castSucc) a).natDegree) ∧
        (∀ i, Disjoint (A i) (E i)) := by
  obtain ⟨p, e, hp, he, rfl⟩ := hq₀
  have hpp : p.Prime := Nat.prime_iff.mpr hp
  haveI : Fact p.Prime := ⟨hpp⟩
  haveI : CharP F p := charP_of_card_eq_prime_pow (f := e * ∏ i, n' i) (by rw [hq, ← pow_mul])
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hfr : Module.finrank (ZMod p) F = e * ∏ i, n' i := by
    have h1 := FiniteField.pow_finrank_eq_card p F
    rw [hq, ← pow_mul] at h1
    exact Nat.pow_right_injective hpp.two_le h1
  -- the exponents `N j = ∏_{i < j} n'ᵢ`
  set NN : ℕ → ℕ := fun j => ∏ i ∈ Finset.univ.filter (fun i : Fin u => (i : ℕ) < j), n' i
    with hNN
  have hn'pos : ∀ i, 1 ≤ n' i := fun i => by have := hk i; have := hkn i; have := hn' i; omega
  have hNNpos : ∀ j, 1 ≤ NN j := fun j =>
    Finset.one_le_prod' (fun i _ => hn'pos i)
  have hNNdvd : ∀ j j', j ≤ j' → NN j ∣ NN j' := by
    intro j j' hjj'
    apply Finset.prod_dvd_prod_of_subset
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hNNtop : NN u = ∏ i, n' i := by
    simp only [hNN]
    congr 1
    ext i
    simp [i.isLt]
  have hNNsucc : ∀ i : Fin u, NN (i + 1) = NN i * n' i := by
    intro i
    have hset : Finset.univ.filter (fun i' : Fin u => (i' : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter (fun i' : Fin u => (i' : ℕ) < i)) := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (h | h)
        · rw [h]; omega
        · omega
    simp only [hNN]
    rw [hset, Finset.prod_insert (by simp), mul_comm]
  have hNNdvdtop : ∀ j, j ≤ u → NN j ∣ ∏ i, n' i := fun j hj => hNNtop ▸ hNNdvd j u hj
  set K : Fin (u + 1) → Subfield F := fun j => fixField p (e * NN j) with hK
  have hKmono : Monotone K := by
    intro j j' hjj'
    exact fixField_mono p (Nat.mul_dvd_mul_left e (hNNdvd j j' hjj'))
  have hKtop : K (Fin.last u) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    show x ∈ fixField p (e * NN (Fin.last u))
    rw [mem_fixField, Fin.val_last, hNNtop, pow_mul, ← hq, FiniteField.pow_card]
  -- cardinalities
  have hQcard : ∀ j, j ≤ u → (fixSet (F := F) (p ^ (e * NN j))).card = p ^ (e * NN j) := by
    intro j hj
    have hm : e * NN j ≠ 0 := Nat.mul_ne_zero (by omega) (by have := hNNpos j; omega)
    apply le_antisymm
    · apply card_fixSet_le
      exact Nat.one_lt_pow hm hpp.one_lt
    · apply card_fixSet_ge p (e * NN j) hm
      rw [hfr]
      exact Nat.mul_dvd_mul_left e (hNNdvdtop j hj)
  have hKcard : ∀ j : Fin (u + 1), Nat.card (K j) = p ^ (e * NN j) := by
    intro j
    show Nat.card (fixField (F := F) p (e * NN j)) = _
    rw [natCard_fixField, hQcard j (by omega)]
  have hQ0 : p ^ (e * NN 0) = p ^ e := by
    have : NN 0 = 1 := by simp [hNN]
    rw [this, mul_one]
  have hQge : ∀ j, p ^ e ≤ p ^ (e * NN j) := fun j =>
    Nat.pow_le_pow_right hpp.pos (Nat.le_mul_of_pos_right e (hNNpos j))
  -- the evaluation sets
  have hEex : ∀ i : Fin u, ∃ E ⊆ fixSet (F := F) (p ^ (e * NN 0)), E.card = n i := by
    intro i
    apply Finset.exists_subset_card_eq
    rw [hQcard 0 (Nat.zero_le _), hQ0]
    exact hq₀n i
  choose E hEsub hEcard using hEex
  -- the sets `Aᵢ`
  have hAex : ∀ i : Fin u, ∃ A ⊆ (fixSet (F := F) (p ^ (e * NN (i + 1)))).filter
      (fun a => n i ≤ (minpoly (K i.castSucc) a).natDegree), A.card = k i := by
    intro i
    apply Finset.exists_subset_card_eq
    set Qi := p ^ (e * NN i) with hQi
    have hQi2 : 2 ≤ Qi := le_trans hpp.two_le (le_trans (Nat.le_self_pow (by omega) p) (hQge i))
    have hKi : Nat.card (K i.castSucc) = Qi := by rw [hKcard]; rfl
    set S := fixSet (F := F) (p ^ (e * NN (i + 1))) with hS
    have hScard : S.card = Qi ^ n' i := by
      rw [hS, hQcard (i + 1) (by omega), hNNsucc i, ← mul_assoc, pow_mul, hQi]
    have hbad : (S.filter (fun a => ¬ n i ≤ (minpoly (K i.castSucc) a).natDegree)).card ≤
        ∑ d ∈ Finset.Ico 1 (n i), Qi ^ d := by
      calc (S.filter (fun a => ¬ n i ≤ (minpoly (K i.castSucc) a).natDegree)).card
          ≤ ((Finset.Ico 1 (n i)).biUnion (fun d => fixSet (F := F) (Qi ^ d))).card := by
            apply Finset.card_le_card
            intro a ha
            simp only [Finset.mem_filter, not_le] at ha
            rw [Finset.mem_biUnion]
            have hint : IsIntegral (K i.castSucc) a := by
              refine ⟨X ^ Fintype.card F - X, ?_, ?_⟩
              · apply Polynomial.monic_X_pow_sub
                rw [degree_X]
                exact_mod_cast Fintype.one_lt_card
              · simp [FiniteField.pow_card]
            refine ⟨(minpoly (K i.castSucc) a).natDegree, ?_, ?_⟩
            · rw [Finset.mem_Ico]
              exact ⟨minpoly.natDegree_pos hint, ha.2⟩
            · rw [mem_fixSet, ← hKi]
              exact pow_card_pow_natDegree _ a
        _ ≤ ∑ d ∈ Finset.Ico 1 (n i), (fixSet (F := F) (Qi ^ d)).card := Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Ico 1 (n i), Qi ^ d := by
            apply Finset.sum_le_sum
            intro d hd
            rw [Finset.mem_Ico] at hd
            exact card_fixSet_le _ (Nat.one_lt_pow (by omega) (by omega))
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S) (fun a => n i ≤ (minpoly (K i.castSucc) a).natDegree)
    have hgeom := geom_bound Qi hQi2 (n i) (by have := hk i; have := hkn i; omega)
    have hpow : Qi ^ n i ≤ Qi ^ n' i := Nat.pow_le_pow_right (by omega) (hn' i)
    have hk' : k i ≤ Qi := by
      have := hkn i
      have := hq₀n i
      have := hQge i
      omega
    omega
  choose A hAsub hAcard using hAex
  refine ⟨K, hKmono, hKtop, A, E, fun i => ⟨hAcard i, hEcard i⟩, ?_, ?_, ?_⟩
  · intro i x hx
    have := hEsub i hx
    rw [mem_fixSet] at this
    show x ∈ fixField p (e * NN 0)
    rw [mem_fixField]
    exact this
  · intro i a ha
    have h1 := hAsub i ha
    rw [Finset.mem_filter, mem_fixSet] at h1
    refine ⟨?_, h1.2⟩
    show a ∈ fixField p (e * NN (i.succ : Fin (u + 1)))
    rw [mem_fixField, Fin.val_succ]
    exact h1.1
  · intro i
    rw [Finset.disjoint_left]
    intro a haA haE
    have h1 := (hAsub i haA)
    rw [Finset.mem_filter] at h1
    have hE0 : a ∈ K 0 := by
      have := hEsub i haE
      rw [mem_fixSet] at this
      show a ∈ fixField p (e * NN 0)
      rw [mem_fixField]
      exact this
    have hEi : a ∈ K i.castSucc := hKmono (Fin.zero_le _) hE0
    have hdeg : (minpoly (K i.castSucc) a).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨⟨a, hEi⟩, rfl⟩
    have := h1.2
    have := hkn i
    have := hk i
    omega

end Chain

lemma one_le_xDistance {F : Type*} [Field F] [DecidableEq F] {N : Type*} [Fintype N]
    (C : CSSCode F N) : (1 : ℕ∞) ≤ C.xDistance := by
  unfold CSSCode.xDistance
  refine le_iInf₂ (fun c _ => le_iInf (fun hnot => ?_))
  have hc0 : c ≠ 0 := fun h => hnot (h ▸ (dual C.CZ).zero_mem)
  have : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  exact_mod_cast this

lemma one_le_zDistance {F : Type*} [Field F] [DecidableEq F] {N : Type*} [Fintype N]
    (C : CSSCode F N) : (1 : ℕ∞) ≤ C.zDistance :=
  one_le_xDistance (⟨C.CZ, C.CX⟩ : CSSCode F N)

end T42

open T42 in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : ℕ) (hu : 0 < u)
    (k n : Fin u → ℕ) (hk : ∀ i, 0 < k i) (hkn : ∀ i, k i < n i)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : ∀ i, n i ≤ q₀)
    (n' : Fin u → ℕ) (hn' : ∀ i, n i ≤ n' i)
    (hq : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ A E : Fin u → Finset F, (∀ i, (A i).card = k i ∧ (E i).card = n i) ∧
      ∀ ℓ : Fin u → ℕ, (∀ i, k i ≤ ℓ i ∧ ℓ i ≤ n i) →
      ∀ β : ∀ i, E i → F, (∀ i x, β i x ≠ 0) →
      ∀ I : Finset (Fin u),
        ((⟨ℓ, A, E, β⟩ : PolyEvalData F (Fin u)).restrict I).WellDefined ∧
        ((∏ i ∈ I, (ℓ i - k i + 1) : ℕ) : ℕ∞) ≤
          ((⟨ℓ, A, E, β⟩ : PolyEvalData F (Fin u)).restrict I).code.xDistance ∧
        ((∏ i ∈ I, (n i - ℓ i + 1) : ℕ) : ℕ∞) ≤
          ((⟨ℓ, A, E, β⟩ : PolyEvalData F (Fin u)).restrict I).code.zDistance := by
  obtain ⟨K, hKmono, hKtop, A, E, hcard, hE, hA, hdisj⟩ :=
    exists_tower u k n hk hkn q₀ hq₀ hq₀n n' hn' hq
  refine ⟨A, E, hcard, ?_⟩
  intro ℓ hℓ β hβ I
  set D : PolyEvalData F (Fin u) := ⟨ℓ, A, E, β⟩ with hD
  have hWD : (D.restrict I).WellDefined := by
    intro i
    refine ⟨?_, hdisj i, ?_, ?_, hβ i⟩
    · have := hk i
      have := (hℓ i).1
      show 0 < ℓ i
      omega
    · show (A i).card ≤ ℓ i
      rw [(hcard i).1]
      exact (hℓ i).1
    · show ℓ i ≤ (E i).card
      rw [(hcard i).2]
      exact (hℓ i).2
  refine ⟨hWD, ?_⟩
  rcases I.eq_empty_or_nonempty with hI | hI
  · subst hI
    simp only [Finset.prod_empty, Nat.cast_one]
    exact ⟨one_le_xDistance _, one_le_zDistance _⟩
  -- reindex `I` by `Fin m`
  set m := I.card with hm
  have hmpos : 0 < m := Finset.card_pos.mpr hI
  let σ : Fin m ≃o I := I.orderIsoOfFin hm.symm
  let D'' : PolyEvalData F (Fin m) :=
    ⟨fun j => ℓ (σ j), fun j => A (σ j), fun j => E (σ j), fun j => β (σ j)⟩
  have hWD'' : D''.WellDefined := fun j => hWD (σ j)
  have hxre : D''.code.xDistance = (D.restrict I).code.xDistance :=
    xDistance_reindex σ.toEquiv (fun i : I => ((D.restrict I).E i : Type _)) (D.restrict I).factor
  have hzre : D''.code.zDistance = (D.restrict I).code.zDistance :=
    zDistance_reindex σ.toEquiv (fun i : I => ((D.restrict I).E i : Type _)) (D.restrict I).factor
  -- the chain of fields for the reindexed data
  let K' : Fin (m + 1) → Subfield F := fun j =>
    if h : (j : ℕ) < m then K ((σ ⟨j, h⟩ : Fin u).castSucc) else ⊤
  have hK'mono : Monotone K' := by
    intro j j' hjj'
    by_cases h' : (j' : ℕ) < m
    · have h : (j : ℕ) < m := lt_of_le_of_lt hjj' h'
      simp only [K', dif_pos h, dif_pos h']
      apply hKmono
      have : σ ⟨j, h⟩ ≤ σ ⟨j', h'⟩ := σ.monotone (show (⟨j, h⟩ : Fin m) ≤ ⟨j', h'⟩ from hjj')
      exact Fin.castSucc_le_castSucc_iff.mpr this
    · simp only [K', dif_neg h']
      exact le_top
  have hK'top : K' (Fin.last m) = ⊤ := by
    simp only [K', Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  have hK'cs : ∀ j : Fin m, K' j.castSucc = K ((σ j : Fin u).castSucc) := by
    intro j
    simp only [K', Fin.coe_castSucc, dif_pos j.isLt]
  have hE'' : ∀ j, ∀ x ∈ D''.E j, x ∈ K' 0 := by
    intro j x hx
    have h0 : K 0 ≤ K' 0 := by
      simp only [K']
      split_ifs with h
      · exact hKmono (Fin.zero_le _)
      · exact le_top
    exact h0 (hE _ x hx)
  have hsucc : ∀ j : Fin m, ∀ a ∈ A (σ j), a ∈ K' j.succ := by
    intro j a ha
    have h1 := (hA (σ j) a ha).1
    by_cases h : (j : ℕ) + 1 < m
    · have hK' : K' j.succ = K ((σ ⟨(j : ℕ) + 1, h⟩ : Fin u).castSucc) := by
        simp only [K', Fin.val_succ, dif_pos h]
      rw [hK']
      have hlt : σ j < σ ⟨(j : ℕ) + 1, h⟩ :=
        σ.strictMono (show j < (⟨(j : ℕ) + 1, h⟩ : Fin m) from Fin.mk_lt_mk.mpr (by omega))
      have hle : ((σ j : Fin u)).succ ≤ ((σ ⟨(j : ℕ) + 1, h⟩ : Fin u)).castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.coe_castSucc]
        have : ((σ j : Fin u) : ℕ) < ((σ ⟨(j : ℕ) + 1, h⟩ : Fin u) : ℕ) := hlt
        omega
      exact hKmono hle h1
    · have hK' : K' j.succ = ⊤ := by
        simp only [K', Fin.val_succ, dif_neg h]
      rw [hK']
      exact Subfield.mem_top a
  have hprod : ∀ f : Fin u → ℕ, ∏ j : Fin m, f (σ j) = ∏ i ∈ I, f i := by
    intro f
    rw [← Finset.prod_coe_sort I f]
    exact Equiv.prod_comp σ.toEquiv (fun i : I => f i)
  refine ⟨?_, ?_⟩
  · -- the X-distance
    have h46 := AdvFTQC.Codes.lemma_4_6 m hmpos D'' hWD'' K' hK'mono hK'top hE'' (by
      intro j a ha
      refine ⟨hsucc j a ha, ?_⟩
      rw [hK'cs]
      have h2 := (hA (σ j) a ha).2
      show ℓ (σ j) - (A (σ j)).card + 1 ≤ _
      rw [(hcard _).1]
      have := (hℓ (σ j)).1
      have := (hℓ (σ j)).2
      have := hk (σ j)
      have := hkn (σ j)
      omega)
    rw [← hxre]
    have : (∏ j : Fin m, (D''.ℓ j - (D''.A j).card + 1)) = ∏ i ∈ I, (ℓ i - k i + 1) := by
      rw [← hprod (fun i => ℓ i - k i + 1)]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      show ℓ (σ j) - (A (σ j)).card + 1 = _
      rw [(hcard _).1]
    rw [← this]
    exact h46
  · -- the Z-distance, via the swapped code of Lemma 4.3
    obtain ⟨β', hβ', hswap⟩ := AdvFTQC.Codes.lemma_4_3 m hmpos D'' hWD''
    set D3 : PolyEvalData F (Fin m) :=
      { D'' with ℓ := fun j => (D''.E j).card + (D''.A j).card - D''.ℓ j, β := β' } with hD3
    have hWD3 : D3.WellDefined := by
      intro j
      have hcA : (D''.A j).card = k (σ j) := (hcard _).1
      have hcE : (D''.E j).card = n (σ j) := (hcard _).2
      have hl1 := (hℓ (σ j)).1
      have hl2 := (hℓ (σ j)).2
      have hkk := hk (σ j)
      refine ⟨?_, (hWD'' j).2.1, ?_, ?_, hβ' j⟩
      · show 0 < (D''.E j).card + (D''.A j).card - D''.ℓ j
        rw [hcA, hcE]
        show 0 < n (σ j) + k (σ j) - ℓ (σ j)
        omega
      · show (D''.A j).card ≤ (D''.E j).card + (D''.A j).card - D''.ℓ j
        rw [hcA, hcE]
        show k (σ j) ≤ n (σ j) + k (σ j) - ℓ (σ j)
        omega
      · show (D''.E j).card + (D''.A j).card - D''.ℓ j ≤ (D''.E j).card
        rw [hcA, hcE]
        show n (σ j) + k (σ j) - ℓ (σ j) ≤ n (σ j)
        omega
    have h46 := AdvFTQC.Codes.lemma_4_6 m hmpos D3 hWD3 K' hK'mono hK'top hE'' (by
      intro j a ha
      refine ⟨hsucc j a ha, ?_⟩
      rw [hK'cs]
      have h2 := (hA (σ j) a ha).2
      have hcA : (D''.A j).card = k (σ j) := (hcard _).1
      have hcE : (D''.E j).card = n (σ j) := (hcard _).2
      show (D''.E j).card + (D''.A j).card - D''.ℓ j - (D''.A j).card + 1 ≤ _
      rw [hcA, hcE]
      show n (σ j) + k (σ j) - ℓ (σ j) - k (σ j) + 1 ≤ _
      have e1 : n (σ j) + k (σ j) - ℓ (σ j) - k (σ j) = n (σ j) - ℓ (σ j) := by
        rw [Nat.sub_sub, Nat.add_comm (ℓ (σ j)) (k (σ j)), ← Nat.sub_sub, Nat.add_sub_cancel]
      rw [e1]
      have h3 := (hℓ (σ j)).1
      have h4 := hk (σ j)
      have h6 := (hℓ (σ j)).2
      have h5 : n (σ j) - ℓ (σ j) + 1 ≤ n (σ j) := by omega
      exact le_trans h5 h2)
    rw [← hzre]
    have hz : D''.code.zDistance = D3.code.xDistance := by
      rw [hswap]
      rfl
    rw [hz]
    have : (∏ j : Fin m, (D3.ℓ j - (D3.A j).card + 1)) = ∏ i ∈ I, (n i - ℓ i + 1) := by
      rw [← hprod (fun i => n i - ℓ i + 1)]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hcA : (D''.A j).card = k (σ j) := (hcard _).1
      have hcE : (D''.E j).card = n (σ j) := (hcard _).2
      show (D''.E j).card + (D''.A j).card - D''.ℓ j - (D''.A j).card + 1 = _
      rw [hcA, hcE]
      show n (σ j) + k (σ j) - ℓ (σ j) - k (σ j) + 1 = n (σ j) - ℓ (σ j) + 1
      rw [Nat.sub_sub, Nat.add_comm (ℓ (σ j)) (k (σ j)), ← Nat.sub_sub, Nat.add_sub_cancel]
    rw [← this]
    exact h46

-- Prove2me | solution 1 for HasseHSG.Generator.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:52:36.347046+00:00
-- url     : https://prove2.me/submissions/500fe150-ed39-4af1-824b-3597fe1b6bd1

import Mathlib
import Definitions.hex_43.hex_1c.Def_KakeyaPolynomialMethods
import Definitions.hex_11.hex_d1.Def_HasseHSG_Generator_QDifference
import Definitions.hex_c8.hex_5d.Def_HasseHSG_Generator_QPartial

open MvPolynomial

open HasseHSG.Generator

namespace P2M_56e5fcc7

section Hasse

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

lemma coeff_hasse (i : σ →₀ ℕ) (P : MvPolynomial σ R) (b : σ →₀ ℕ) :
    (KakeyaHasse.hasse i P).coeff b = KakeyaHasse.multiChoose (b + i) i * P.coeff (b + i) := by
  rfl

lemma hasse_add (i : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    KakeyaHasse.hasse i (P + Q) = KakeyaHasse.hasse i P + KakeyaHasse.hasse i Q := by
  ext b
  simp [coeff_hasse, mul_add]

lemma hasse_zero_idx (P : MvPolynomial σ R) : KakeyaHasse.hasse 0 P = P := by
  ext b
  simp [coeff_hasse, KakeyaHasse.multiChoose]

lemma hasse_hasse_disj (α β : σ →₀ ℕ) (hαβ : ∀ l, α l = 0 ∨ β l = 0) (P : MvPolynomial σ R) :
    KakeyaHasse.hasse α (KakeyaHasse.hasse β P) = KakeyaHasse.hasse (α + β) P := by
  ext b
  rw [coeff_hasse, coeff_hasse, coeff_hasse, ← mul_assoc, add_assoc]
  congr 1
  unfold KakeyaHasse.multiChoose
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [Finsupp.add_apply]
  rcases hαβ l with h | h
  · rw [h]; simp
  · rw [h]; simp

lemma hasse_map {S : Type*} [CommSemiring S] (φ : R →+* S) (β : σ →₀ ℕ) (P : MvPolynomial σ R) :
    KakeyaHasse.hasse β (map φ P) = map φ (KakeyaHasse.hasse β P) := by
  ext b
  rw [coeff_hasse, coeff_map, coeff_map, coeff_hasse, map_mul]
  congr 1
  unfold KakeyaHasse.multiChoose
  rw [map_prod]
  simp only [map_natCast]

lemma coeff_prod_translate (c : σ → R) (k : σ → ℕ) (b : σ →₀ ℕ) :
    coeff b (∏ j, (X j + C (c j)) ^ (k j)) = ∏ j, ((k j).choose (b j) : R) * c j ^ (k j - b j) := by
  classical
  have h1 : ∀ j, (X j + C (c j) : MvPolynomial σ R) ^ (k j) =
      ∑ e ∈ Finset.range (k j + 1), monomial (Finsupp.single j e) (((k j).choose e : R) * c j ^ (k j - e)) := by
    intro j
    rw [add_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [X_pow_eq_monomial, ← C_pow, ← map_natCast (C : R →+* MvPolynomial σ R), mul_assoc, ← C_mul,
      mul_comm, C_mul_monomial, mul_one, mul_comm]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  simp_rw [← monomial_sum_prod]
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  have hiff : ∀ x : σ → ℕ, (∑ i, Finsupp.single i (x i) = b) ↔ (x = ⇑b) := by
    intro x
    constructor
    · intro h
      funext i
      have := congrArg (fun g : σ →₀ ℕ => g i) h
      simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
    · intro h
      subst h
      ext i
      simp
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · rw [Fintype.mem_piFinset] at hb
    push Not at hb
    obtain ⟨j, hj⟩ := hb
    rw [Finset.mem_range, not_lt] at hj
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma coeff_eval₂_translate {S : Type*} [CommSemiring S] (φ : S →+* R) (c : σ → R)
    (f : MvPolynomial σ S) (b : σ →₀ ℕ) :
    coeff b (eval₂ (C.comp φ) (fun j => X j + C (c j)) f) =
      ∑ m ∈ f.support, φ (f.coeff m) * ∏ j, ((m j).choose (b j) : R) * c j ^ (m j - b j) := by
  rw [eval₂_eq', coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RingHom.comp_apply, coeff_C_mul, coeff_prod_translate]

/-- Translation `f(x) ↦ f(x + w)`. -/
noncomputable def tr (w : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (fun l => X l + C (w l))

lemma tr_tr (u v : σ → R) (f : MvPolynomial σ R) : tr u (tr v f) = tr (u + v) f := by
  have : (tr u).comp (tr v) = tr (u + v) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [tr, AlgHom.comp_apply, aeval_X, map_add, aeval_C, Pi.add_apply, map_add]
    simp only [algebraMap_eq]
    ring
  rw [← this]
  rfl

lemma tr_zero (f : MvPolynomial σ R) : tr 0 f = f := by
  have : tr (0 : σ → R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro l
    simp [tr]
  rw [this]
  rfl

lemma le_totalDegree_of_mem {h : MvPolynomial σ R} {m : σ →₀ ℕ} (hm : m ∈ h.support) (j : σ) :
    m j ≤ h.totalDegree := by
  classical
  have h1 : m j ≤ m.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact h1.trans (le_totalDegree hm)

lemma taylor1 [DecidableEq σ] (j : σ) (s : R) (N : ℕ) (h : MvPolynomial σ R)
    (hN : ∀ m ∈ h.support, m j ≤ N) :
    tr (Pi.single j s) h =
      ∑ k ∈ Finset.range (N + 1), C (s ^ k) * KakeyaHasse.hasse (Finsupp.single j k) h := by
  ext b
  have e1 : tr (Pi.single j s) h =
      eval₂ (C.comp (RingHom.id R)) (fun l => X l + C (Pi.single j s l)) h := rfl
  rw [e1, coeff_eval₂_translate, coeff_sum]
  simp only [coeff_C_mul, coeff_hasse, RingHom.id_apply]
  have hval : ∀ k : ℕ, s ^ k * (KakeyaHasse.multiChoose (b + Finsupp.single j k)
      (Finsupp.single j k) * h.coeff (b + Finsupp.single j k)) =
      h.coeff (b + Finsupp.single j k) * ∏ l, (((b + Finsupp.single j k) l).choose (b l) : R) *
        (Pi.single j s : σ → R) l ^ ((b + Finsupp.single j k) l - b l) := by
    intro k
    unfold KakeyaHasse.multiChoose
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j), Finset.prod_eq_single_of_mem j
      (Finset.mem_univ j)]
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Pi.single_eq_same,
        Nat.add_sub_cancel_left]
      rw [Nat.choose_symm_add]
      ring
    · intro l _ hl
      simp [Finsupp.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
    · intro l _ hl
      simp [Finsupp.single_eq_of_ne hl]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => b + Finsupp.single j k) ?_ ?_ ?_ ?_
  · intro k _ hne
    rw [mem_support_iff]
    intro h0
    apply hne
    rw [h0, mul_zero, mul_zero]
  · intro k1 _ _ k2 _ _ heq
    have := congrArg (fun m : σ →₀ ℕ => m j) heq
    simpa using this
  · intro m hm hne
    have hfac : ∀ l, ((m l).choose (b l) : R) * (Pi.single j s : σ → R) l ^ (m l - b l) ≠ 0 := by
      intro l hl
      apply hne
      rw [Finset.prod_eq_zero (Finset.mem_univ l) hl, mul_zero]
    have hoff : ∀ l, l ≠ j → m l = b l := by
      intro l hl
      have := hfac l
      rw [Pi.single_eq_of_ne hl] at this
      have h1 : m l - b l = 0 := by
        by_contra h2
        apply this
        rw [zero_pow h2, mul_zero]
      have h3 : b l ≤ m l := by
        by_contra h4
        apply this
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      omega
    have hj : b j ≤ m j := by
      by_contra h4
      apply hfac j
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have hmeq : b + Finsupp.single j (m j - b j) = m := by
      ext l
      by_cases hl : l = j
      · subst hl
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hl, add_zero]
        exact (hoff l hl).symm
    refine ⟨m j - b j, Finset.mem_range.mpr (by have := hN m hm; omega), ?_, hmeq⟩
    rw [hval, hmeq]
    exact hne
  · intro k _ _
    exact hval k

end Hasse

section Closure

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

lemma closed_tr_of_singles [DecidableEq σ] (W : Submodule R (MvPolynomial σ R)) (s : Finset σ)
    (hs : ∀ l ∈ s, ∀ r : R, ∀ f ∈ W, tr (Pi.single l r) f ∈ W) :
    ∀ w : σ → R, (∀ l, l ∉ s → w l = 0) → ∀ f ∈ W, tr w f ∈ W := by
  induction s using Finset.induction_on with
  | empty =>
    intro w hw f hf
    have : w = 0 := funext fun l => hw l (Finset.notMem_empty l)
    rw [this, tr_zero]
    exact hf
  | insert j s hj ih =>
    intro w hw f hf
    set w' : σ → R := Function.update w j 0 with hw'
    have hsplit : w = Pi.single j (w j) + w' := by
      funext l
      by_cases hl : l = j
      · subst hl; simp [hw']
      · simp [hw', Pi.single_eq_of_ne hl, Function.update_of_ne hl]
    have hw's : ∀ l, l ∉ s → w' l = 0 := by
      intro l hl
      by_cases hlj : l = j
      · subst hlj; simp [hw']
      · rw [hw', Function.update_of_ne hlj]
        exact hw l (by simp [hlj, hl])
    rw [hsplit, ← tr_tr]
    exact hs j (Finset.mem_insert_self j s) (w j) _
      (ih (fun l hl r f hf => hs l (Finset.mem_insert_of_mem hl) r f hf) w' hw's f hf)

lemma tr_single_mem_of_hasse [DecidableEq σ] (W : Submodule R (MvPolynomial σ R)) (j : σ)
    (hW : ∀ k, ∀ f ∈ W, KakeyaHasse.hasse (Finsupp.single j k) f ∈ W) (r : R) (f : MvPolynomial σ R)
    (hf : f ∈ W) : tr (Pi.single j r) f ∈ W := by
  rw [taylor1 j r f.totalDegree f (fun m hm => le_totalDegree_of_mem hm j)]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [C_mul']
  exact W.smul_mem _ (hW k f hf)

lemma hasse_of_singles (W : Submodule R (MvPolynomial σ R))
    (hW : ∀ j k, ∀ f ∈ W, KakeyaHasse.hasse (Finsupp.single j k) f ∈ W) :
    ∀ γ : σ →₀ ℕ, ∀ f ∈ W, KakeyaHasse.hasse γ f ∈ W := by
  intro γ
  induction γ using Finsupp.induction with
  | zero =>
    intro f hf
    rw [hasse_zero_idx]
    exact hf
  | single_add a b γ ha _ ih =>
    intro f hf
    rw [← hasse_hasse_disj]
    · exact hW a b _ (ih f hf)
    · intro l
      by_cases hl : l = a
      · subst hl
        right
        exact Finsupp.notMem_support_iff.mp ha
      · left
        exact Finsupp.single_eq_of_ne hl

end Closure

section Ext

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `K`-linear extension of a `k`-linear functional on `k[x]` to `K[x]`. -/
noncomputable def extK (φ : MvPolynomial σ k →ₗ[k] k) : MvPolynomial σ K →ₗ[K] K :=
  (MvPolynomial.basisMonomials σ K).constr K (fun m => algebraMap k K (φ (monomial m 1)))

lemma extK_monomial (φ : MvPolynomial σ k →ₗ[k] k) (m : σ →₀ ℕ) (r : K) :
    extK φ (monomial m r) = r * algebraMap k K (φ (monomial m 1)) := by
  have : (monomial m r : MvPolynomial σ K) = r • (MvPolynomial.basisMonomials σ K m) := by
    rw [MvPolynomial.coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, extK, Module.Basis.constr_basis, smul_eq_mul]

lemma extK_map (φ : MvPolynomial σ k →ₗ[k] k) (g : MvPolynomial σ k) :
    extK φ (map (algebraMap k K) g) = algebraMap k K (φ g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [map_monomial, extK_monomial, ← map_mul]
    congr 1
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

lemma mem_of_dual {M : Type*} [AddCommGroup M] [Module k M] (V : Submodule k M) (x : M)
    (h : ∀ φ : Module.Dual k M, (∀ v ∈ V, φ v = 0) → φ x = 0) : x ∈ V := by
  by_contra hx
  obtain ⟨φ, hφx, hφV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  apply hφx
  apply h φ
  intro v hv
  have hmem : φ v ∈ Submodule.map φ V := Submodule.mem_map_of_mem hv
  rw [hφV, Submodule.mem_bot] at hmem
  exact hmem

end Ext

section Specific

variable {F : Type*} [Field F]

lemma eval₂_ne_zero (K : Type*) [Field K] (q : K) (hq : q ≠ 0) (p : Polynomial K) (hp : p ≠ 0) :
    Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p ≠ 0 := by
  have h1 : Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p =
      algebraMap (Polynomial K) (RatFunc K) (p.comp (Polynomial.C q * Polynomial.X)) := by
    rw [Polynomial.comp, Polynomial.hom_eval₂]
    simp
  rw [h1]
  intro h
  have h2 : p.comp (Polynomial.C q * Polynomial.X) = 0 :=
    RatFunc.algebraMap_injective K (h.trans (map_zero _).symm)
  rw [Polynomial.comp_eq_zero_iff] at h2
  rcases h2 with h2 | ⟨_, h3⟩
  · exact hp h2
  · have := congrArg (fun r => Polynomial.coeff r 1) h3
    simp at this
    exact hq this

/-- The substitution `t ↦ q t` on `F(q)(t)` as a ring homomorphism. -/
noncomputable def Sring (F : Type*) [Field F] : Fqt F →+* Fqt F :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom (algebraMap (Fq F) (Fqt F)) (cK (qVar F) * tVar F)) (by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact eval₂_ne_zero (Fq F) (qVar F) RatFunc.X_ne_zero p (nonZeroDivisors.ne_zero hp))

lemma sigmaT_eq (g : Fqt F) : sigmaT g = Sring F g := by
  rw [Sring, RatFunc.liftRingHom_apply]
  rfl

lemma Sring_algebraMap_poly (P : Polynomial (Fq F)) :
    Sring F (algebraMap (Polynomial (Fq F)) (Fqt F) P) =
      algebraMap (Polynomial (Fq F)) (Fqt F) (P.comp (Polynomial.C (qVar F) * Polynomial.X)) := by
  rw [Sring, RatFunc.liftRingHom_algebraMap, Polynomial.coe_eval₂RingHom, Polynomial.comp,
    Polynomial.hom_eval₂]
  simp
  rfl

lemma Sring_C (r : Fq F) : Sring F (algebraMap (Fq F) (Fqt F) r) = algebraMap (Fq F) (Fqt F) r := by
  have h : algebraMap (Fq F) (Fqt F) r = algebraMap (Polynomial (Fq F)) (Fqt F) (Polynomial.C r) := rfl
  rw [h, Sring_algebraMap_poly]
  simp

lemma qpow_inj {a b : ℕ} (h : (qVar F) ^ a = (qVar F) ^ b) : a = b := by
  have h' : algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ a) =
      algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ b) := by
    simpa [map_pow, RatFunc.algebraMap_X] using h
  have := RatFunc.algebraMap_injective F h'
  simpa using congrArg Polynomial.natDegree this

lemma infinite_Fq : Infinite (Fq F) :=
  Infinite.of_injective (fun k : ℕ => (qVar F) ^ k) (fun _ _ h => qpow_inj h)

/-- The shift vector `x^{(k)}`. -/
noncomputable def wv {n : ℕ} (a : Fin n → F) (k : ℕ) : Fin n → Fqt F :=
  fun l => if (l : ℕ) < k then cShift a l else 0

lemma shiftUpTo_emb {n : ℕ} (a : Fin n → F) (k : ℕ) (g : MvPolynomial (Fin n) (Fq F)) :
    shiftUpTo a k (embFqxB g) = tr (wv a k) (embFqxB g) := by
  rw [shiftUpTo, tr, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : sigmaT ((embFqxB g).coeff m) = (embFqxB g).coeff m := by
    rw [embFqxB, coeff_map, sigmaT_eq, Sring_C]
  rw [hc, algebraMap_eq]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [wv]
  split_ifs <;> simp

lemma qPartial_emb {n : ℕ} (a : Fin n → F) (i : Fin n) (g : MvPolynomial (Fin n) (Fq F)) :
    qPartial a i (embFqxB g) = C (cShift a i)⁻¹ *
      (tr (wv a ((i : ℕ) + 1)) (embFqxB g) - tr (wv a i) (embFqxB g)) := by
  rw [qPartial, shiftUpTo_emb, shiftUpTo_emb]

lemma wv_succ {n : ℕ} (a : Fin n → F) (i : Fin n) :
    wv a ((i : ℕ) + 1) = Pi.single i (cShift a i) + wv a i := by
  funext l
  simp only [wv, Pi.add_apply]
  by_cases hl : l = i
  · subst hl
    simp
  · rw [Pi.single_eq_of_ne hl]
    have : (l : ℕ) ≠ i := fun h => hl (Fin.ext h)
    by_cases h1 : (l : ℕ) < i
    · simp [h1, show (l : ℕ) < i + 1 by omega]
    · simp [h1, show ¬ (l : ℕ) < i + 1 by omega]

lemma q_sub_one_ne_zero : (qVar F - 1) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have h3 : (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) =
      algebraMap (Polynomial F) (RatFunc F) 1 := by
    rw [RatFunc.algebraMap_X, map_one]; exact h
  have h4 := RatFunc.algebraMap_injective F h3
  have := congrArg Polynomial.natDegree h4
  simp at this

lemma one_sub_ne_zero (α : Fq F) : (1 - cK α * RatFunc.X : Fqt F) ≠ 0 := by
  have e : (1 - cK α * RatFunc.X : Fqt F) =
      algebraMap (Polynomial (Fq F)) (Fqt F) (1 - Polynomial.C α * Polynomial.X) := by
    simp only [map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp only [cK, RatFunc.algebraMap_eq_C]
  rw [e]
  apply RatFunc.algebraMap_ne_zero
  intro h0
  have := congrArg (Polynomial.eval 0) h0
  simp at this

lemma cShift_ne_zero {n : ℕ} (a : Fin n → F) (ha0 : ∀ i, a i ≠ 0) (i : Fin n) :
    cShift a i ≠ 0 := by
  have hα : cF (a i) ≠ 0 := by simpa [cF] using ha0 i
  have hcK : cK (cF (a i)) ≠ 0 := by
    simpa [cK] using hα
  have hcKβ : cK (qVar F) - 1 ≠ 0 := by
    have : cK (qVar F) - 1 = cK (qVar F - 1) := by simp [cK]
    rw [this]
    exact (map_ne_zero (algebraMap (Fq F) (Fqt F))).mpr (q_sub_one_ne_zero (F := F))
  rw [cShift]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hcKβ RatFunc.X_ne_zero) hcK) (one_sub_ne_zero _)

lemma cShift_transcendental {n : ℕ} (a : Fin n → F) (ha0 : ∀ i, a i ≠ 0) (i : Fin n) :
    Transcendental (Fq F) (cShift a i) := by
  intro halg
  apply RatFunc.transcendental_X (K := Fq F)
  have hα : cF (a i) ≠ 0 := by simpa [cF] using ha0 i
  have hcK : cK (cF (a i)) ≠ 0 := by
    simpa [cK] using hα
  have hcKβ : cK (qVar F) - 1 ≠ 0 := by
    have : cK (qVar F) - 1 = cK (qVar F - 1) := by simp [cK]
    rw [this]
    exact (map_ne_zero (algebraMap (Fq F) (Fqt F))).mpr (q_sub_one_ne_zero (F := F))
  have ht : (RatFunc.X : Fqt F) ≠ 0 := RatFunc.X_ne_zero
  have hQ := one_sub_ne_zero (cF (a i))
  have hc := cShift_ne_zero a ha0 i
  have key : (RatFunc.X : Fqt F) = algebraMap (Fq F) (Fqt F) ((qVar F - 1) * cF (a i))⁻¹ *
      ((cShift a i)⁻¹ + algebraMap (Fq F) (Fqt F) (qVar F - 1)⁻¹)⁻¹ := by
    have e1 : algebraMap (Fq F) (Fqt F) ((qVar F - 1) * cF (a i))⁻¹ =
        ((cK (qVar F) - 1) * cK (cF (a i)))⁻¹ := by
      simp [cK, map_inv₀, map_mul, map_sub]
    have e2 : algebraMap (Fq F) (Fqt F) (qVar F - 1)⁻¹ = (cK (qVar F) - 1)⁻¹ := by simp [cK]
    rw [e1, e2]
    have e3 : (cShift a i)⁻¹ + (cK (qVar F) - 1)⁻¹ =
        ((cK (qVar F) - 1) * RatFunc.X * cK (cF (a i)))⁻¹ := by
      rw [cShift]
      field_simp
      ring
    rw [e3, inv_inv]
    field_simp
  rw [key]
  exact (isAlgebraic_algebraMap _).mul ((halg.inv).add (isAlgebraic_algebraMap _)).inv

lemma step_dir {n : ℕ} (a : Fin n → F) (ha0 : ∀ i, a i ≠ 0)
    (V : Submodule (Fq F) (MvPolynomial (Fin n) (Fq F))) (h1 : IsQPartialClosed a V) (j : Fin n)
    (hlow : ∀ l : Fin n, (l : ℕ) < j → ∀ k, ∀ g ∈ V, KakeyaHasse.hasse (Finsupp.single l k) g ∈ V)
    (k : ℕ) (g : MvPolynomial (Fin n) (Fq F)) (hg : g ∈ V) :
    KakeyaHasse.hasse (Finsupp.single j k) g ∈ V := by
  classical
  set Wt := Submodule.span (Fqt F) (embFqxB '' (V : Set (MvPolynomial (Fin n) (Fq F)))) with hWt
  -- (a) closure of `Wt` under translations in the directions below `j`
  have hA : ∀ l : Fin n, (l : ℕ) < j → ∀ r : Fqt F, ∀ f ∈ Wt, tr (Pi.single l r) f ∈ Wt := by
    intro l hl r f hf
    have hgen : embFqxB '' (V : Set _) ⊆ (Wt.comap (tr (Pi.single l r)).toLinearMap : Set (BRing F n)) := by
      rintro _ ⟨g', hg', rfl⟩
      show tr (Pi.single l r) (embFqxB g') ∈ Wt
      rw [taylor1 l r (embFqxB g').totalDegree _ (fun m hm => le_totalDegree_of_mem hm l)]
      refine Submodule.sum_mem _ fun k' _ => ?_
      rw [C_mul', embFqxB, hasse_map]
      exact Wt.smul_mem _ (Submodule.subset_span ⟨_, hlow l hl k' g' hg', rfl⟩)
    exact (Submodule.span_le.mpr hgen) hf
  -- (b) closure under translations by vectors supported below `j`
  have hB : ∀ w : Fin n → Fqt F, (∀ l : Fin n, ¬ (l : ℕ) < j → w l = 0) →
      ∀ f ∈ Wt, tr w f ∈ Wt := by
    intro w hw
    apply closed_tr_of_singles Wt (Finset.univ.filter (fun l : Fin n => (l : ℕ) < j))
    · intro l hl r f hf
      exact hA l (Finset.mem_filter.mp hl).2 r f hf
    · intro l hl
      exact hw l (fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  -- (c) the `q`-partial operator preserves `Wt`
  set c := cShift a j with hc
  have hΨ : ∀ f ∈ Wt, C c⁻¹ * (tr (wv a ((j : ℕ) + 1)) f - tr (wv a j) f) ∈ Wt := by
    intro f hf
    let Ψ : BRing F n →ₗ[Fqt F] BRing F n :=
      c⁻¹ • ((tr (wv a ((j : ℕ) + 1))).toLinearMap - (tr (wv a j)).toLinearMap)
    have hΨe : ∀ x, Ψ x = C c⁻¹ * (tr (wv a ((j : ℕ) + 1)) x - tr (wv a j) x) := by
      intro x
      rw [C_mul']
      rfl
    have hgen : embFqxB '' (V : Set _) ⊆ (Wt.comap Ψ : Set (BRing F n)) := by
      rintro _ ⟨g', hg', rfl⟩
      show Ψ (embFqxB g') ∈ Wt
      have := h1 j g' hg'
      rw [qPartial_emb] at this
      rw [hΨe]
      exact this
    have := (Submodule.span_le.mpr hgen) hf
    rw [Submodule.mem_comap, hΨe] at this
    exact this
  -- (d) undo the lower shifts
  have hmain : C c⁻¹ * (tr (Pi.single j c) (embFqxB g) - embFqxB g) ∈ Wt := by
    have hf : tr (-(wv a j)) (embFqxB g) ∈ Wt := by
      apply hB
      · intro l hl
        simp [wv, hl]
      · exact Submodule.subset_span ⟨g, hg, rfl⟩
    have := hΨ _ hf
    rw [tr_tr, tr_tr, wv_succ, add_neg_cancel, tr_zero, add_neg_cancel_right] at this
    exact this
  -- (e) separate the powers of `c` with a linear functional
  apply mem_of_dual V
  intro φ hφ
  set N := k + g.totalDegree with hN
  have hNg : ∀ m ∈ (embFqxB g).support, m j ≤ N := by
    intro m hm
    have hm' : m ∈ g.support := support_map_subset _ _ hm
    have := le_totalDegree_of_mem hm' j
    omega
  have hvan : ∀ f ∈ Wt, extK (K := Fqt F) φ f = 0 := by
    intro f hf
    have hgen : embFqxB '' (V : Set _) ⊆ (LinearMap.ker (extK (K := Fqt F) φ) : Set (BRing F n)) := by
      rintro _ ⟨g', hg', rfl⟩
      show extK (K := Fqt F) φ (embFqxB g') = 0
      rw [embFqxB, extK_map, hφ g' hg', map_zero]
    exact (Submodule.span_le.mpr hgen) hf
  have h2 := hvan _ hmain
  rw [C_mul', map_smul, smul_eq_mul, mul_eq_zero, inv_eq_zero] at h2
  have hc0 : c ≠ 0 := cShift_ne_zero a ha0 j
  have h3 : extK (K := Fqt F) φ (tr (Pi.single j c) (embFqxB g)) = 0 := by
    rcases h2 with h2 | h2
    · exact absurd h2 hc0
    · rw [map_sub, sub_eq_zero] at h2
      rw [h2, embFqxB, extK_map, hφ g hg, map_zero]
  rw [taylor1 j c N _ hNg, map_sum] at h3
  set p : Polynomial (Fq F) := ∑ k' ∈ Finset.range (N + 1),
    Polynomial.monomial k' (φ (KakeyaHasse.hasse (Finsupp.single j k') g)) with hp
  have hpe : Polynomial.aeval c p = 0 := by
    rw [← h3, hp, map_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Polynomial.aeval_monomial, C_mul', map_smul, embFqxB, hasse_map, extK_map, smul_eq_mul,
      mul_comm]
  have hp0 : p = 0 := by
    by_contra hp0
    exact cShift_transcendental a ha0 j ⟨p, hp0, hpe⟩
  have := congrArg (fun q => Polynomial.coeff q k) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rw [Finset.sum_ite_eq'] at this
  rw [if_pos (Finset.mem_range.mpr (by omega))] at this
  exact this

lemma q_to_hasse {n : ℕ} (a : Fin n → F) (ha0 : ∀ i, a i ≠ 0)
    (V : Submodule (Fq F) (MvPolynomial (Fin n) (Fq F))) (h1 : IsQPartialClosed a V) :
    ∀ γ : Fin n →₀ ℕ, ∀ g ∈ V, KakeyaHasse.hasse γ g ∈ V := by
  apply hasse_of_singles
  have key : ∀ i : ℕ, ∀ j : Fin n, (j : ℕ) < i → ∀ k, ∀ g ∈ V,
      KakeyaHasse.hasse (Finsupp.single j k) g ∈ V := by
    intro i
    induction i with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ i ih =>
      intro j hj k g hg
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact ih j hlt k g hg
      · exact step_dir a ha0 V h1 j (fun l hl => ih l (heq ▸ hl)) k g hg
  intro j k g hg
  exact key n j j.isLt k g hg

lemma hasse_to_q {n : ℕ} (a : Fin n → F)
    (V : Submodule (Fq F) (MvPolynomial (Fin n) (Fq F)))
    (h2 : ∀ γ : Fin n →₀ ℕ, ∀ g ∈ V, KakeyaHasse.hasse γ g ∈ V) : IsQPartialClosed a V := by
  classical
  intro i g hg
  set Wt := Submodule.span (Fqt F) (embFqxB '' (V : Set (MvPolynomial (Fin n) (Fq F)))) with hWt
  have hA : ∀ l : Fin n, ∀ r : Fqt F, ∀ f ∈ Wt, tr (Pi.single l r) f ∈ Wt := by
    intro l r f hf
    have hgen : embFqxB '' (V : Set _) ⊆ (Wt.comap (tr (Pi.single l r)).toLinearMap : Set (BRing F n)) := by
      rintro _ ⟨g', hg', rfl⟩
      show tr (Pi.single l r) (embFqxB g') ∈ Wt
      rw [taylor1 l r (embFqxB g').totalDegree _ (fun m hm => le_totalDegree_of_mem hm l)]
      refine Submodule.sum_mem _ fun k' _ => ?_
      rw [C_mul', embFqxB, hasse_map]
      exact Wt.smul_mem _ (Submodule.subset_span ⟨_, h2 _ g' hg', rfl⟩)
    exact (Submodule.span_le.mpr hgen) hf
  have hB : ∀ w : Fin n → Fqt F, ∀ f ∈ Wt, tr w f ∈ Wt := by
    intro w
    apply closed_tr_of_singles Wt Finset.univ
    · intro l _ r f hf
      exact hA l r f hf
    · intro l hl
      exact absurd (Finset.mem_univ l) hl
  rw [qPartial_emb, C_mul']
  have hEg : embFqxB g ∈ Wt := Submodule.subset_span ⟨g, hg, rfl⟩
  exact Wt.smul_mem _ (Wt.sub_mem (hB _ _ hEg) (hB _ _ hEg))

lemma hasse_to_trans {n : ℕ} (V : Submodule (Fq F) (MvPolynomial (Fin n) (Fq F)))
    (h2 : ∀ γ : Fin n →₀ ℕ, ∀ g ∈ V, KakeyaHasse.hasse γ g ∈ V) :
    ∀ g ∈ V, ∀ v : Fin n → Fq F, aeval (fun i => X i + C (v i)) g ∈ V := by
  classical
  intro g hg v
  exact closed_tr_of_singles V Finset.univ
    (fun l _ r f hf => tr_single_mem_of_hasse V l (fun k f hf => h2 _ f hf) r f hf) v
    (fun l hl => absurd (Finset.mem_univ l) hl) g hg

lemma trans_to_hasse {n : ℕ} (V : Submodule (Fq F) (MvPolynomial (Fin n) (Fq F)))
    (h3 : ∀ g ∈ V, ∀ v : Fin n → Fq F, aeval (fun i => X i + C (v i)) g ∈ V) :
    ∀ γ : Fin n →₀ ℕ, ∀ g ∈ V, KakeyaHasse.hasse γ g ∈ V := by
  classical
  have : Infinite (Fq F) := infinite_Fq
  apply hasse_of_singles
  intro j k g hg
  apply mem_of_dual V
  intro φ hφ
  set N := k + g.totalDegree with hN
  set p : Polynomial (Fq F) := ∑ k' ∈ Finset.range (N + 1),
    Polynomial.monomial k' (φ (KakeyaHasse.hasse (Finsupp.single j k') g)) with hp
  have hpe : ∀ s : Fq F, p.eval s = 0 := by
    intro s
    have h := hφ _ (h3 g hg (Pi.single j s))
    have e : aeval (fun i => X i + C ((Pi.single j s : Fin n → Fq F) i)) g = tr (Pi.single j s) g :=
      rfl
    rw [e, taylor1 j s N g (fun m hm => by have := le_totalDegree_of_mem hm j; omega),
      map_sum] at h
    rw [← h, hp, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Polynomial.eval_monomial, C_mul', map_smul, smul_eq_mul, mul_comm]
  have hp0 : p = 0 := Polynomial.funext (fun s => by rw [hpe s, Polynomial.eval_zero])
  have := congrArg (fun q => Polynomial.coeff q k) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rw [Finset.sum_ite_eq'] at this
  rw [if_pos (Finset.mem_range.mpr (by omega))] at this
  exact this

end Specific

end P2M_56e5fcc7

theorem solution {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (V : Submodule (Fq F) (MvPolynomial (Fin n) (Fq F))) :
    List.TFAE
      [IsQPartialClosed a V,
       ∀ γ : Fin n →₀ ℕ, ∀ g ∈ V, KakeyaHasse.hasse γ g ∈ V,
       ∀ g ∈ V, ∀ v : Fin n → Fq F, aeval (fun i => X i + C (v i)) g ∈ V] := by
  tfae_have 1 → 2 := P2M_56e5fcc7.q_to_hasse a ha0 V
  tfae_have 2 → 1 := P2M_56e5fcc7.hasse_to_q a V
  tfae_have 2 → 3 := P2M_56e5fcc7.hasse_to_trans V
  tfae_have 3 → 2 := P2M_56e5fcc7.trans_to_hasse V
  tfae_finish

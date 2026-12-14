-- Prove2me | solution 1 for HasseHSG.Generator.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:17:56.585577+00:00
-- url     : https://prove2.me/submissions/36f4c837-96e0-4b69-9e43-641c734f9e04

import Mathlib
import Definitions.hex_11.hex_d1.Def_HasseHSG_Generator_QDifference

open HasseHSG.Generator

namespace P2M_ac9e70f2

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

lemma comp_ntd {r : Fq F} (hr : r ≠ 0) {P : Polynomial (Fq F)} (hP : P ≠ 0) :
    (P.comp (Polynomial.C r * Polynomial.X)).natTrailingDegree = P.natTrailingDegree ∧
    (P.comp (Polynomial.C r * Polynomial.X)).trailingCoeff =
      P.trailingCoeff * r ^ P.natTrailingDegree := by
  have hP' : P.comp (Polynomial.C r * Polynomial.X) ≠ 0 := by
    rw [Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hr)]
    exact hP
  have h1 : (P.comp (Polynomial.C r * Polynomial.X)).natTrailingDegree = P.natTrailingDegree := by
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [Polynomial.comp_C_mul_X_coeff]
      exact mul_ne_zero (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP) (pow_ne_zero _ hr)
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      have := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP'
      rw [Polynomial.trailingCoeff, Polynomial.comp_C_mul_X_coeff] at this
      exact left_ne_zero_of_mul this
  refine ⟨h1, ?_⟩
  rw [Polynomial.trailingCoeff, h1, Polynomial.comp_C_mul_X_coeff]
  rfl

lemma ntd_eq_of_fixed {P Q : Polynomial (Fq F)} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Sring F (algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q) =
      algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q) :
    P.natTrailingDegree = Q.natTrailingDegree := by
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  rw [map_div₀, Sring_algebraMap_poly, Sring_algebraMap_poly] at h
  have hQ' : Q.comp (Polynomial.C (qVar F) * Polynomial.X) ≠ 0 := by
    rw [Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hq)]
    exact hQ
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ') (RatFunc.algebraMap_ne_zero hQ),
    ← map_mul, ← map_mul] at h
  have h2 := congrArg Polynomial.trailingCoeff (RatFunc.algebraMap_injective _ h)
  rw [Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_mul, (comp_ntd hq hP).2,
    (comp_ntd hq hQ).2] at h2
  have hPt := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
  have hQt := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  apply qpow_inj (F := F)
  have h3 : (P.trailingCoeff * Q.trailingCoeff) * (qVar F) ^ P.natTrailingDegree =
      (P.trailingCoeff * Q.trailingCoeff) * (qVar F) ^ Q.natTrailingDegree := by
    linear_combination h2
  exact mul_left_cancel₀ (mul_ne_zero hPt hQt) h3

lemma fixed_of_Sring {g : Fqt F} (hg : Sring F g = g) :
    ∃ c : Fq F, algebraMap (Fq F) (Fqt F) c = g := by
  classical
  set P := g.num with hPdef
  set Q := g.denom with hQdef
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero g
  have hg' : g = algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q := (RatFunc.num_div_denom g).symm
  by_cases hP : P = 0
  · refine ⟨0, ?_⟩
    rw [hg', hP, map_zero, map_zero, zero_div]
  have h1 := ntd_eq_of_fixed hP hQ (by rw [← hg']; exact hg)
  set c : Fq F := P.trailingCoeff / Q.trailingCoeff with hc
  refine ⟨c, ?_⟩
  have hQt := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  by_contra hne
  have hP' : P - Polynomial.C c * Q ≠ 0 := by
    intro h0
    apply hne
    rw [hg', sub_eq_zero.mp h0, map_mul, mul_div_assoc, div_self (RatFunc.algebraMap_ne_zero hQ),
      mul_one]
    rfl
  have hrep : algebraMap _ (Fqt F) (P - Polynomial.C c * Q) / algebraMap _ (Fqt F) Q =
      g - algebraMap (Fq F) (Fqt F) c := by
    rw [map_sub, map_mul, sub_div, mul_div_assoc, div_self (RatFunc.algebraMap_ne_zero hQ), mul_one,
      ← hg']
    rfl
  have h2 := ntd_eq_of_fixed hP' hQ (by rw [hrep, map_sub, hg, Sring_C])
  have h3 : Q.natTrailingDegree + 1 ≤ (P - Polynomial.C c * Q).natTrailingDegree := by
    apply Polynomial.le_natTrailingDegree hP'
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (h1 ▸ hm), mul_zero, sub_zero]
    · rw [hm]
      have e1 : P.coeff Q.natTrailingDegree = P.trailingCoeff := by
        rw [Polynomial.trailingCoeff, h1]
      have e2 : Q.coeff Q.natTrailingDegree = Q.trailingCoeff := rfl
      rw [e1, e2, hc, div_mul_cancel₀ _ hQt, sub_self]
  omega

/-! ### Poles -/

lemma Sring_eq_div (g : Fqt F) :
    Sring F g = algebraMap _ (Fqt F) ((g.num).comp (Polynomial.C (qVar F) * Polynomial.X)) /
      algebraMap _ (Fqt F) ((g.denom).comp (Polynomial.C (qVar F) * Polynomial.X)) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, Sring_algebraMap_poly, Sring_algebraMap_poly]

variable {E : Type*} [Field E] [Algebra (Fq F) E]

lemma aeval_comp_qX (P : Polynomial (Fq F)) (β : E) :
    Polynomial.aeval β (P.comp (Polynomial.C (qVar F) * Polynomial.X)) =
      Polynomial.aeval (algebraMap (Fq F) E (qVar F) * β) P := by
  rw [Polynomial.aeval_comp]
  simp

lemma noPole_sigma (g : Fqt F) (β : E)
    (h : Polynomial.aeval (algebraMap (Fq F) E (qVar F) * β) g.denom ≠ 0) :
    Polynomial.aeval β (Sring F g).denom ≠ 0 := by
  have hd : (Sring F g).denom ∣ (g.denom).comp (Polynomial.C (qVar F) * Polynomial.X) := by
    rw [Sring_eq_div]
    exact RatFunc.denom_div_dvd _ _
  intro h0
  apply h
  rw [← aeval_comp_qX]
  obtain ⟨r, hr⟩ := hd
  rw [hr, map_mul, h0, zero_mul]

lemma pole_sigma (g : Fqt F) (β : E)
    (h : Polynomial.aeval (algebraMap (Fq F) E (qVar F) * β) g.denom = 0) :
    Polynomial.aeval β (Sring F g).denom = 0 := by
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  have hQ : (g.denom).comp (Polynomial.C (qVar F) * Polynomial.X) ≠ 0 := by
    rw [Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hq)]
    exact RatFunc.denom_ne_zero g
  have h1 := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr (Sring_eq_div g)
  have h2 := congrArg (Polynomial.aeval β) h1
  rw [map_mul, map_mul, aeval_comp_qX, aeval_comp_qX, h, mul_zero] at h2
  have hnum : Polynomial.aeval (algebraMap (Fq F) E (qVar F) * β) g.num ≠ 0 := by
    rcases Polynomial.aeval_ne_zero_of_isCoprime (RatFunc.isCoprime_num_denom g)
      (algebraMap (Fq F) E (qVar F) * β) with H | H
    · exact H
    · exact absurd h H
  exact (mul_eq_zero.mp h2.symm).resolve_left hnum

lemma noPole_sub (x y : Fqt F) (β : E) (hx : Polynomial.aeval β x.denom ≠ 0)
    (hy : Polynomial.aeval β y.denom ≠ 0) : Polynomial.aeval β (x - y).denom ≠ 0 := by
  have hrep : x - y = algebraMap _ (Fqt F) (x.num * y.denom - x.denom * y.num) /
      algebraMap _ (Fqt F) (x.denom * y.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
    rw [div_sub_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y))]
    simp only [map_sub, map_mul]
  have hd : (x - y).denom ∣ x.denom * y.denom := by
    rw [hrep]
    exact RatFunc.denom_div_dvd _ _
  obtain ⟨r, hr⟩ := hd
  intro h0
  have := congrArg (Polynomial.aeval β) hr
  rw [map_mul, map_mul, h0, zero_mul] at this
  exact mul_ne_zero hx hy this

lemma noPole_add (x y : Fqt F) (β : E) (hx : Polynomial.aeval β x.denom ≠ 0)
    (hy : Polynomial.aeval β y.denom ≠ 0) : Polynomial.aeval β (x + y).denom ≠ 0 := by
  have h0 : Polynomial.aeval β (0 - y).denom ≠ 0 :=
    noPole_sub 0 y β (by rw [RatFunc.denom_zero, map_one]; exact one_ne_zero) hy
  have := noPole_sub x (0 - y) β hx h0
  rwa [zero_sub, sub_neg_eq_add] at this

lemma qE_zpow_eq_one (k : ℤ) (h : (algebraMap (Fq F) E (qVar F)) ^ k = 1) : k = 0 := by
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  have hinj := (algebraMap (Fq F) E).injective
  have h1 : (qVar F) ^ k = 1 := hinj (by rw [map_zpow₀, h, map_one])
  rcases Int.eq_nat_or_neg k with ⟨n, hn | hn⟩
  · subst hn
    rw [zpow_natCast] at h1
    have := qpow_inj (F := F) (a := n) (b := 0) (by rw [h1, pow_zero])
    simp [this]
  · subst hn
    rw [zpow_neg, zpow_natCast, inv_eq_one] at h1
    have := qpow_inj (F := F) (a := n) (b := 0) (by rw [h1, pow_zero])
    simp [this]

end Specific

end P2M_ac9e70f2

open P2M_ac9e70f2

theorem solution {F : Type*} [Field F] (g : Fqt F) :
    (sigmaT g = g → ∃ c : Fq F, cK c = g) ∧
    ∀ (E : Type*) [Field E] [Algebra (Fq F) E] (α : E), α ≠ 0 →
      ¬ ∃! β : E, (∃ m : ℤ, β = (algebraMap (Fq F) E (qVar F)) ^ m * α) ∧
        Polynomial.aeval β (sigmaT g - g).denom = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [sigmaT_eq] at h
    exact fixed_of_Sring h
  · intro E _ _ α hα
    rintro ⟨β, ⟨⟨m, hm⟩, hβ⟩, huniq⟩
    simp only [sigmaT_eq] at hβ huniq
    set qE := algebraMap (Fq F) E (qVar F) with hqE
    have hqE0 : qE ≠ 0 := by
      rw [hqE, Ne, map_eq_zero_iff _ (algebraMap (Fq F) E).injective]
      exact RatFunc.X_ne_zero
    have hinj : ∀ a b : ℤ, qE ^ a * α = qE ^ b * α → a = b := by
      intro a b hab
      have h1 : qE ^ a = qE ^ b := mul_right_cancel₀ hα hab
      have h2 : qE ^ (a - b) = 1 := by
        rw [zpow_sub₀ hqE0, h1, div_self (zpow_ne_zero _ hqE0)]
      have := qE_zpow_eq_one (F := F) (E := E) (a - b) h2
      omega
    have hshift : ∀ k : ℤ, qE * (qE ^ k * α) = qE ^ (k + 1) * α := by
      intro k
      rw [zpow_add_one₀ hqE0]
      ring
    set M : Set ℤ := {k : ℤ | Polynomial.aeval (qE ^ k * α) g.denom = 0} with hM
    have hfin : M.Finite := by
      apply Set.Finite.subset (Set.Finite.preimage (f := fun k : ℤ => qE ^ k * α)
        (fun a _ b _ hab => hinj a b hab) (Polynomial.rootSet_finite g.denom E))
      intro k hk
      simp only [Set.mem_preimage]
      exact (RatFunc.monic_denom g).mem_rootSet.mpr hk
    by_cases hne : M.Nonempty
    · have hT : hfin.toFinset.Nonempty := by
        rwa [Set.Finite.toFinset_nonempty]
      set m₁ := hfin.toFinset.min' hT with hm₁
      set m₂ := hfin.toFinset.max' hT with hm₂
      have hm₁M : m₁ ∈ M := (Set.Finite.mem_toFinset hfin).mp (Finset.min'_mem _ hT)
      have hm₂M : m₂ ∈ M := (Set.Finite.mem_toFinset hfin).mp (Finset.max'_mem _ hT)
      have hlow : ∀ k ∈ M, m₁ ≤ k := fun k hk =>
        Finset.min'_le _ k ((Set.Finite.mem_toFinset hfin).mpr hk)
      have hhigh : ∀ k ∈ M, k ≤ m₂ := fun k hk =>
        Finset.le_max' _ k ((Set.Finite.mem_toFinset hfin).mpr hk)
      have hle : m₁ ≤ m₂ := hlow m₂ hm₂M
      -- the pole at `q^(m₁-1) α`
      have h1 : Polynomial.aeval (qE ^ (m₁ - 1) * α) (Sring F g - g).denom = 0 := by
        by_contra hcon
        have hg1 : Polynomial.aeval (qE ^ (m₁ - 1) * α) g.denom ≠ 0 := by
          intro h0
          have := hlow (m₁ - 1) h0
          omega
        have hs : Polynomial.aeval (qE ^ (m₁ - 1) * α) (Sring F g).denom = 0 := by
          apply pole_sigma
          rw [hshift, sub_add_cancel]
          exact hm₁M
        have := noPole_add (Sring F g - g) g _ hcon hg1
        rw [sub_add_cancel] at this
        exact this hs
      -- the pole at `q^m₂ α`
      have h2 : Polynomial.aeval (qE ^ m₂ * α) (Sring F g - g).denom = 0 := by
        by_contra hcon
        have hs : Polynomial.aeval (qE ^ m₂ * α) (Sring F g).denom ≠ 0 := by
          apply noPole_sigma
          rw [hshift]
          intro h0
          have := hhigh (m₂ + 1) h0
          omega
        have := noPole_sub (Sring F g) (Sring F g - g) _ hs hcon
        rw [sub_sub_cancel] at this
        exact this hm₂M
      have e1 := huniq (qE ^ (m₁ - 1) * α) ⟨⟨m₁ - 1, rfl⟩, h1⟩
      have e2 := huniq (qE ^ m₂ * α) ⟨⟨m₂, rfl⟩, h2⟩
      have := hinj _ _ (e1.trans e2.symm)
      omega
    · have hnot : ∀ k : ℤ, Polynomial.aeval (qE ^ k * α) g.denom ≠ 0 := by
        intro k hk
        exact hne ⟨k, hk⟩
      subst hm
      apply noPole_sub (Sring F g) g _ _ (hnot m) hβ
      apply noPole_sigma
      rw [hshift]
      exact hnot (m + 1)

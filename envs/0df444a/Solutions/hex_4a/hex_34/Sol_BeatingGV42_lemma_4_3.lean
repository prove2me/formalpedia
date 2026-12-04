-- Prove2me | solution 1 for BeatingGV42.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:29.697958+00:00
-- url     : https://prove2.me/submissions/f662d897-b098-4f57-83b4-8630a2cb0671

import Mathlib
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_92.hex_cf.Def_BeatingGV42_goppaCode
import Definitions.hex_42.hex_99.Def_BeatingGV42_degClasses
import Definitions.hex_ea.hex_8b.Def_BeatingGV42_divOf
import Theorems.hex_29.hex_99.Thm_AlgebraicCurve_finiteDimensional_lSpace
import Definitions.hex_f1.hex_64.Def_BeatingGV42_zeta
import Theorems.hex_2d.hex_b5.Thm_AlgebraicCurve_Place_finite_setOf_deg_eq
import Definitions.hex_aa.hex_87.Def_BeatingGV42_classNumber
import Definitions.hex_f9.hex_a4.Def_BeatingGV42_truncWE
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Theorems.hex_85.hex_20.Thm_BeatingGV42_claim_4_4
import Theorems.hex_19.hex_1f.Thm_BeatingGV42_eq_4_10
import Theorems.hex_72.hex_9f.Thm_BeatingGV42_goppa_params
import Theorems.hex_61.hex_ff.Thm_AlgebraicCurve_Pic0_finite_of_finite

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.A

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma mem_of_val_le_one (v : Place k F) {f : F} (hf : v.adicValuation f ≤ 1) :
    f ∈ v.toValuationSubring := by
  by_contra h
  have h0 : f ≠ 0 := fun h0 => h (h0 ▸ v.toValuationSubring.zero_mem)
  have hi : f⁻¹ ∈ v.toValuationSubring := (v.toValuationSubring.mem_or_inv_mem f).resolve_left h
  have hnu : ¬ IsUnit (⟨f⁻¹, hi⟩ : v.toValuationSubring) := by
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : f⁻¹ * (b : F) = 1 := by
      have := congrArg Subtype.val hb
      simpa using this
    have : (b : F) = f := by
      field_simp at hb'
      exact hb'
    exact h (this ▸ b.2)
  have h1 := v.adicValuation_le_one_of_mem hi
  have h2 : v.adicValuation f⁻¹ ≠ 1 := fun e =>
    hnu ((v.adicValuation_coe_eq_one_iff ⟨f⁻¹, hi⟩).mp e)
  have h3 : v.adicValuation f⁻¹ < 1 := lt_of_le_of_ne h1 h2
  rw [map_inv₀] at h3
  have hv0 : v.adicValuation f ≠ 0 := v.adicValuation_ne_zero h0
  have : (1 : WithZero (Multiplicative ℤ)) < v.adicValuation f :=
    (inv_lt_one₀ (zero_lt_iff.mpr hv0)).mp h3
  exact absurd hf (not_le.mpr this)

lemma rational_of_deg_one (v : Place k F) (hv : v.deg = 1) : v.IsRational := by
  intro x
  have h1 : (1 : v.ResidueField) ≠ 0 := one_ne_zero
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : v.ResidueField) h1).mp hv x
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc⟩

lemma evalAt_add (v : Place k F) (hv : v.deg = 1) {f g : F}
    (hf : v.adicValuation f ≤ 1) (hg : v.adicValuation g ≤ 1) :
    v.evalAt (f + g) = v.evalAt f + v.evalAt g := by
  have hmf := mem_of_val_le_one v hf
  have hmg := mem_of_val_le_one v hg
  have hr := rational_of_deg_one v hv
  apply (algebraMap k v.ResidueField).injective
  rw [map_add, v.algebraMap_evalAt hr hmf, v.algebraMap_evalAt hr hmg,
    v.algebraMap_evalAt hr (add_mem hmf hmg), ← map_add]
  rfl

lemma evalAt_smul (v : Place k F) (hv : v.deg = 1) (c : k) {f : F}
    (hf : v.adicValuation f ≤ 1) : v.evalAt (c • f) = c * v.evalAt f := by
  have hmf := mem_of_val_le_one v hf
  have hr := rational_of_deg_one v hv
  have hm : c • f ∈ v.toValuationSubring := by
    rw [Algebra.smul_def]; exact mul_mem (v.algebraMap_mem' c) hmf
  have hc : (⟨c • f, hm⟩ : v.toValuationSubring) =
      algebraMap k v.toValuationSubring c * ⟨f, hmf⟩ := by
    apply Subtype.ext
    simp [Algebra.smul_def, v.coe_algebraMap]
  apply (algebraMap k v.ResidueField).injective
  rw [map_mul, v.algebraMap_evalAt hr hm, v.algebraMap_evalAt hr hmf, hc, map_mul]
  rfl

lemma val_le_one_of_mem_LSpace {D : Divisor k F} {v : Place k F} (hv : D v = 0) {f : F}
    (hf : f ∈ LSpace D) : v.adicValuation f ≤ 1 := by
  have := (mem_lSpace_iff.mp hf) v
  simpa [hv] using this

/-- Evaluation on `L(G)` as a linear map. -/
noncomputable def evL {N : ℕ} (P : Fin N → Place k F) (hdeg : ∀ i, (P i).deg = 1)
    (G : Divisor k F) (hG : ∀ i, G (P i) = 0) : LSpace G →ₗ[k] (Fin N → k) where
  toFun f := evalVec P (f : F)
  map_add' f g := by
    funext i
    exact evalAt_add (P i) (hdeg i) (val_le_one_of_mem_LSpace (hG i) f.2)
      (val_le_one_of_mem_LSpace (hG i) g.2)
  map_smul' c f := by
    funext i
    exact evalAt_smul (P i) (hdeg i) c (val_le_one_of_mem_LSpace (hG i) f.2)

lemma goppa_eq_range {N : ℕ} (P : Fin N → Place k F) (hdeg : ∀ i, (P i).deg = 1)
    (G : Divisor k F) (hG : ∀ i, G (P i) = 0) :
    goppaCode P G = LinearMap.range (evL P hdeg G hG) := by
  have : evalVec P '' (LSpace G : Set F) = (LinearMap.range (evL P hdeg G hG) : Set _) := by
    ext c
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
    · rintro ⟨⟨f, hf⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
  unfold goppaCode
  rw [this, Submodule.span_eq]

/-- Principal divisors have degree zero, hence degree factors through `Pic`. -/
lemma degree_principal [HasPrincipalDivisors k F] {D : Divisor k F}
    (hD : D ∈ Divisor.principal (K := k) (F := F)) : Divisor.degree D = 0 := by
  obtain ⟨f, hf, h⟩ := hD
  obtain ⟨E, hE, hd⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf
  have : D = E := Finsupp.ext fun v => by rw [h v, hE v]
  rw [this, hd]

lemma degree_eq_of_mk_eq [HasPrincipalDivisors k F] {D E : Divisor k F}
    (h : (QuotientAddGroup.mk D : Pic k F) = QuotientAddGroup.mk E) :
    Divisor.degree D = Divisor.degree E := by
  have := degree_principal (QuotientAddGroup.eq.mp h)
  rw [map_add, map_neg] at this
  omega

lemma degree_of_mem_degClasses [HasPrincipalDivisors k F] {m : ℤ} {G : Divisor k F} {γ : Pic k F}
    (hγ : γ ∈ degClasses k F m) (h : (QuotientAddGroup.mk G : Pic k F) = γ) :
    Divisor.degree G = m := by
  obtain ⟨E, hE, hEγ⟩ := hγ
  rw [← hE]
  exact degree_eq_of_mk_eq (h.trans hEγ.symm)

end BeatingGV42.Dev.A
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.A

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma degree_nonneg' {E : Divisor k F} (hE : 0 ≤ E) : 0 ≤ Divisor.degree E := by
  have : Divisor.degree E = ∑ v ∈ E.support, E v * (v.deg : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    simp
  rw [this]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hE v) (by positivity)

lemma le_degree {E : Divisor k F} (hE : 0 ≤ E) (v : Place k F) :
    E v * (v.deg : ℤ) ≤ Divisor.degree E := by
  classical
  have h : (0 : Divisor k F) ≤ E - Finsupp.single v (E v) := by
    intro w
    by_cases hw : w = v
    · subst hw; simp
    · simp [Finsupp.single_eq_of_ne hw]
      exact hE w
  have := degree_nonneg' h
  rw [map_sub, Divisor.degree_single] at this
  omega

lemma one_le_deg [IsCurveOver k F] (v : Place k F) : 1 ≤ v.deg := by
  have := IsCurveOver.finite_residueField (K := k) v
  exact Module.finrank_pos

lemma finite_eff [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F] (r : ℤ) :
    {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = r}.Finite := by
  classical
  have hT : {v : Place k F | v.deg ≤ r.toNat}.Finite := by
    have : {v : Place k F | v.deg ≤ r.toNat} =
        ⋃ d ∈ Set.Iic r.toNat, {v : Place k F | v.deg = d} := by
      ext v; simp
    rw [this]
    exact (Set.finite_Iic _).biUnion fun d _ => Place.finite_setOf_deg_eq k F d
  set T := hT.toFinset with hTdef
  have key : {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = r} ⊆
      (T.finsupp fun _ => Finset.Icc (0:ℤ) r : Finset (Divisor k F)) := by
    rintro E ⟨hE, hd⟩
    have hv : ∀ v, E v ≠ 0 → (v.deg : ℤ) ≤ r ∧ E v ≤ r := by
      intro v hv
      have h1 : 1 ≤ E v := by
        have : (0:ℤ) ≤ E v := hE v
        omega
      have h2 : (1:ℤ) ≤ v.deg := by exact_mod_cast one_le_deg v
      have h3 := le_degree hE v
      rw [hd] at h3
      constructor
      · nlinarith
      · nlinarith
    rw [Finset.mem_coe, Finset.mem_finsupp_iff]
    constructor
    · intro v hvs
      rw [Finsupp.mem_support_iff] at hvs
      rw [hTdef, Set.Finite.mem_toFinset]
      have := (hv v hvs).1
      simp only [Set.mem_setOf_eq]
      omega
    · intro v _
      rw [Finset.mem_Icc]
      refine ⟨hE v, ?_⟩
      by_cases h : E v = 0
      · rw [h, ← hd]; exact degree_nonneg' hE
      · exact (hv v h).2
  exact (Finset.finite_toSet _).subset key

end BeatingGV42.Dev.A
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42

theorem chk_lemma_4_3 (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F] (hC : ConstantsAreBase k F)
    {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P) (hdeg : ∀ i, (P i).deg = 1)
    (m : ℕ) (hm : 2 * (genusFF k F : ℤ) - 2 < m) (hmN : m < N)
    (G : Pic k F → Divisor k F)
    (hG : ∀ γ ∈ degClasses k F m, (QuotientAddGroup.mk (G γ) : Pic k F) = γ ∧ ∀ i, G γ (P i) = 0)
    (w : ℕ) (hw : 1 ≤ w) (hwN : w ≤ N) :
    (∑ᶠ γ ∈ degClasses k F m, (weightDist (goppaCode P (G γ)) w : ℝ)) / (classNumber k F : ℝ) =
      ((Nat.card k : ℝ) - 1) / (classNumber k F : ℝ) * (N.choose w : ℝ) *
        (coeffZ ((m : ℤ) - N + w) (zeta k F * (1 - PowerSeries.X) ^ w) : ℝ) := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have hN : 0 < N := by omega
  set C := degClasses k F m with hCdef
  have hCfin : C.Finite := by
    have : Finite (Pic0 k F) := Pic0.finite_of_finite k F hC
    rcases C.eq_empty_or_nonempty with h | ⟨γ0, G0, hG0, _⟩
    · rw [h]; exact Set.finite_empty
    refine (Set.finite_range fun z : Pic0 k F =>
      (QuotientAddGroup.mk G0 : Pic k F) +
        QuotientAddGroup.mk ((Quotient.out z : Divisor.degZero (K := k) (F := F)) : Divisor k F)).subset ?_
    rintro γ ⟨E, hE, rfl⟩
    have hz : E - G0 ∈ Divisor.degZero (K := k) (F := F) := by
      rw [Divisor.mem_degZero, map_sub, hE, hG0, sub_self]
    refine ⟨Pic0.mk ⟨E - G0, hz⟩, ?_⟩
    have h := QuotientAddGroup.mk_out_eq_mul
      ((Divisor.principal (K := k) (F := F)).addSubgroupOf (Divisor.degZero (K := k) (F := F)))
    have hq : (QuotientAddGroup.mk (Quotient.out (Pic0.mk ⟨E - G0, hz⟩ : Pic0 k F)) : Pic0 k F)
        = QuotientAddGroup.mk ⟨E - G0, hz⟩ := QuotientAddGroup.out_eq' _
    have hp := QuotientAddGroup.eq.mp hq
    rw [AddSubgroup.mem_addSubgroupOf] at hp
    have h2 : (QuotientAddGroup.mk
        ((Quotient.out (Pic0.mk ⟨E - G0, hz⟩ : Pic0 k F) : Divisor.degZero (K := k) (F := F)) :
          Divisor k F) : Pic k F) = QuotientAddGroup.mk (E - G0) :=
      QuotientAddGroup.eq.mpr hp
    show _ + _ = _
    rw [h2, ← QuotientAddGroup.mk_add, add_sub_cancel]
  have hfin0 : FiniteDimensional k (LSpace (0 : Divisor k F)) := by
    rw [show LSpace (0 : Divisor k F) = LinearMap.range (Algebra.linearMap k F) from hC]
    infer_instance
  have hLfd : ∀ D : Divisor k F, FiniteDimensional k (LSpace D) :=
    fun D => finiteDimensional_lSpace D
  have hLfin : ∀ D : Divisor k F, (LSpace D : Set F).Finite := by
    intro D
    have := hLfd D
    have : Finite (LSpace D) := Module.finite_of_finite k
    exact Set.toFinite (LSpace D : Set F)
  set Lf : Pic k F → Finset F := fun γ => (hLfin (G γ)).toFinset with hLf
  set supp : F → Finset (Fin N) := fun f => Finset.univ.filter fun i => (P i).evalAt f ≠ 0 with hsupp
  have hsupp_iff : ∀ f S, supp f = S ↔ ∀ i, ((P i).evalAt f ≠ 0 ↔ i ∈ S) := by
    intro f S
    simp only [hsupp, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hA : ∀ γ ∈ C, weightDist (goppaCode P (G γ)) w =
      ∑ S ∈ Finset.univ.powersetCard w, ((Lf γ).filter fun f => supp f = S).card := by
    intro γ hγ
    obtain ⟨hmk, hGP⟩ := hG γ hγ
    have hdG : Divisor.degree (G γ) = m := BeatingGV42.Dev.A.degree_of_mem_degClasses hγ hmk
    have hgp := (BeatingGV42.goppa_params k F hC P hP hdeg (G γ) hGP
      (by rw [hdG]; exact hm) (by rw [hdG]; exact_mod_cast hmN)).1
    have := hLfd (G γ)
    set ev := BeatingGV42.Dev.A.evL P hdeg (G γ) hGP with hev
    have hrange := BeatingGV42.Dev.A.goppa_eq_range P hdeg (G γ) hGP
    rw [← hev] at hrange
    have hinj : Function.Injective ev := by
      have h1 : Module.finrank k (LSpace (G γ)) = Module.finrank k (LinearMap.range ev) := by
        rw [← hrange, hgp]
      have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ev.rangeRestrict) h1).mpr ev.surjective_rangeRestrict
      intro a b hab
      exact h2 (Subtype.ext hab)
    have h1 : weightDist (goppaCode P (G γ)) w =
        ((Lf γ).filter fun f => (supp f).card = w).card := by
      unfold weightDist
      rw [← Nat.card_eq_finsetCard]
      have hmem : ∀ x : {f // f ∈ (Lf γ).filter fun f => (supp f).card = w}, x.1 ∈ LSpace (G γ) := by
        intro x
        have := (Finset.mem_filter.mp x.2).1
        simpa [hLf] using this
      let e : {f // f ∈ (Lf γ).filter fun f => (supp f).card = w} →
          {c : goppaCode P (G γ) // hammingNorm (c : Fin N → k) = w} := fun x =>
        ⟨⟨ev ⟨x.1, hmem x⟩, by rw [hrange]; exact LinearMap.mem_range_self _ _⟩,
          (Finset.mem_filter.mp x.2).2⟩
      refine (Nat.card_eq_of_bijective e ⟨?_, ?_⟩).symm
      · intro a b hab
        have h := congrArg (fun c => (c.1 : Fin N → k)) hab
        have h' := hinj h
        exact Subtype.ext (Subtype.mk.inj h')
      · rintro ⟨⟨c, hc⟩, hw'⟩
        rw [hrange] at hc
        obtain ⟨⟨f, hf⟩, rfl⟩ := hc
        refine ⟨⟨f, Finset.mem_filter.mpr ⟨by simpa [hLf] using hf, ?_⟩⟩, rfl⟩
        exact hw'
    rw [h1, Finset.card_eq_sum_card_fiberwise (f := supp) (t := Finset.univ.powersetCard w)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun f _ => ?_
      have := (Finset.mem_powersetCard.mp hS).2
      exact ⟨fun h => h.2, fun h => ⟨h ▸ this, h⟩⟩
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
  set c := coeffZ ((m : ℤ) - N + w) (zeta k F * (1 - PowerSeries.X) ^ w) with hc
  have hS : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard w,
      ((∑ γ ∈ hCfin.toFinset, ((Lf γ).filter fun f => supp f = S).card : ℕ) : ℝ) =
        ((Nat.card k : ℝ) - 1) * (c : ℝ) := by
    intro S hS
    have hSc := (Finset.mem_powersetCard.mp hS).2
    have h44 := BeatingGV42.claim_4_4 k F hC P hP hdeg m hm hmN G hG S (by omega)
    have h410 := BeatingGV42.eq_4_10 k F hC P hP hdeg m hm hmN S (by omega)
    rw [hSc] at h410
    rw [← hc] at h410
    set H : Set (Divisor k F) := {E | 0 ≤ E ∧ Divisor.degree E = (m : ℤ) - N + S.card ∧
      ∀ i ∈ S, E (P i) = 0} with hH
    have hHfin : H.Finite :=
      (BeatingGV42.Dev.A.finite_eff ((m : ℤ) - N + S.card)).subset fun E h => ⟨h.1, h.2.1⟩
    have hHc : (hHfin.toFinset.card : ℤ) = c := by
      rw [← h410, ← Set.ncard_eq_toFinset_card H hHfin, hH, hSc]
      rfl
    set U : Finset (F × Pic k F) :=
      (hCfin.toFinset.sigma fun γ => (Lf γ).filter fun f => supp f = S).image
        (fun p => (p.2, p.1)) with hU
    have hUc : U.card = ∑ γ ∈ hCfin.toFinset, ((Lf γ).filter fun f => supp f = S).card := by
      rw [hU, Finset.card_image_of_injective, Finset.card_sigma]
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have hUm : ∀ x : F × Pic k F, x ∈ U ↔ (x.2 ∈ degClasses k F m ∧ x.1 ∈ LSpace (G x.2) ∧
        ∀ i, ((P i).evalAt x.1 ≠ 0 ↔ i ∈ S)) := by
      rintro ⟨f, γ⟩
      rw [hU, Finset.mem_image]
      constructor
      · rintro ⟨⟨γ', f'⟩, h, e⟩
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [Finset.mem_sigma, Finset.mem_filter] at h
        refine ⟨by simpa [hCdef] using h.1, by simpa [hLf] using h.2.1, (hsupp_iff _ _).mp h.2.2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨γ, f⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨by simpa [hCdef] using h1, by simpa [hLf] using h2, (hsupp_iff _ _).mpr h3⟩
    set Φ : F × Pic k F → Divisor k F := fun x =>
      divOf x.1 + G x.2 - ∑ i ∈ Sᶜ, Finsupp.single (P i) 1 with hΦ
    have hmaps : Set.MapsTo Φ U hHfin.toFinset := by
      intro x hx
      rw [Set.Finite.coe_toFinset]
      exact h44.1 x ((hUm x).mp hx)
    have hfib : ∀ E ∈ hHfin.toFinset, (U.filter fun x => Φ x = E).card = Nat.card k - 1 := by
      intro E hE
      rw [← h44.2 E (hHfin.mem_toFinset.mp hE), ← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [Finset.mem_filter, hUm]
      rfl
    have htot : U.card = hHfin.toFinset.card * (Nat.card k - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
        smul_eq_mul]
    rw [← hUc, htot, Nat.cast_mul, Nat.cast_sub (Nat.card_pos (α := k)), ← hHc]
    push_cast
    ring
  have key : (∑ᶠ γ ∈ C, (weightDist (goppaCode P (G γ)) w : ℝ)) =
      ((Nat.card k : ℝ) - 1) * (N.choose w : ℝ) * (c : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hCfin]
    rw [Finset.sum_congr rfl fun γ hγ => by rw [hA γ (hCfin.mem_toFinset.mp hγ), Nat.cast_sum]]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun S hSm => by rw [← Nat.cast_sum, hS S hSm]]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [key]
  ring

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_lemma_4_3 := @BeatingGV42.chk_lemma_4_3

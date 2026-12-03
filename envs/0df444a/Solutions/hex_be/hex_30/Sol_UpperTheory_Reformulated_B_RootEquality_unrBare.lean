-- Prove2me | solution 1 for UpperTheory.Reformulated.B.RootEquality.unrBare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T21:32:48.763718+00:00
-- url     : https://prove2.me/submissions/85850e49-33ac-4e34-8174-e42484152786

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_9d.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryCriterion
import Definitions.hex_4a.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality
import Theorems.hex_1f.hex_5b.Thm_UpperTheory_Reformulated_B_CoboundaryCriterion_isCoboundary_of_coprime
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
namespace UpperTheory.Reformulated.B.RootEquality
section Grp
variable {R D M : Type} [CommRing R] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [AddCommGroup M] [Module R M] (ρ : Representation R D M)
omit [TopologicalSpace D] [IsTopologicalGroup D] in
private theorem fix_stable (I : Subgroup D) [hI : I.Normal] (g : D) {m : M} (hm : m ∈ Fix ρ I) :
    ρ g m ∈ Fix ρ I := by
  intro t ht
  have h := hm _ (hI.conj_mem' t ht g)
  have e : t * g = g * (g⁻¹ * t * g) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, h]
omit [IsTopologicalGroup D] in
private theorem val_mem_fix (I : Subgroup D) [hI : I.Normal] {z : D → M} (hz : z ∈ ZK ρ I)
    (g : D) : z g ∈ Fix ρ I := by
  intro t ht
  have h1 := hz.1.2 t g
  have h2 := hz.1.2 g (g⁻¹ * t * g)
  have e : g * (g⁻¹ * t * g) = t * g := by group
  rw [e, hz.2 _ (hI.conj_mem' t ht g), map_zero, add_zero] at h2
  rw [hz.2 t ht, zero_add] at h1
  rw [← h1, h2]
omit [IsTopologicalGroup D] in
private theorem eq_zero_of_dense (I : Subgroup D) (φ : D)
    (ha : ∀ U : Subgroup D, IsOpen (U : Set D) → I ≤ U → φ ∈ U → U = ⊤)
    {z : D → M} (hz : z ∈ ZK ρ I) (h0 : z φ = 0) : z = 0 := by
  let U : Subgroup D :=
    { carrier := {g | z g = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        have := hz.1.2 a b
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [this, ha, hb, map_zero, add_zero]
      one_mem' := hz.2 1 (one_mem _)
      inv_mem' := fun {a} ha ↦ by
        have := hz.1.2 a⁻¹ a
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [inv_mul_cancel, hz.2 1 (one_mem _), ha, map_zero, add_zero] at this
        exact this.symm }
  have hU : U = ⊤ := ha U (hz.1.1.isOpen_fiber 0) (fun g hg ↦ hz.2 g hg) h0
  ext g
  have : g ∈ U := hU ▸ Subgroup.mem_top g
  exact this
private theorem exists_cocycle [Finite M] (hρ : LC ρ) (I : Subgroup D) [hI : I.Normal] (φ : D)
    (ha : ∀ U : Subgroup D, IsOpen (U : Set D) → I ≤ U → φ ∈ U → U = ⊤)
    (hc : ∀ n : ℕ, 0 < n → ∃ V : Subgroup D, V.Normal ∧ IsOpen (V : Set D) ∧ I ≤ V ∧
      ∀ j : ℕ, φ ^ j ∈ V → n ∣ j)
    {m : M} (hm : m ∈ Fix ρ I) : ∃ z ∈ ZK ρ I, z φ = m := by
  let T : Equiv.Perm M :=
    { toFun := fun y ↦ m + ρ φ y
      invFun := fun y ↦ ρ φ⁻¹ (y - m)
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp }
  obtain ⟨V, hVn, hVo, hIV, hV⟩ := hc (orderOf T) (orderOf_pos T)
  have hgen : ∀ x : D ⧸ V, x ∈ Subgroup.zpowers (φ : D ⧸ V) := by
    have h := ha ((Subgroup.zpowers (φ : D ⧸ V)).comap (QuotientGroup.mk' V))
      (Subgroup.isOpen_mono (H₁ := V) (fun g hg ↦ by
        rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg]
        exact one_mem _) hVo)
      (fun g hg ↦ by
        rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 (hIV hg)]
        exact one_mem _)
      (Subgroup.mem_zpowers _)
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have : g ∈ (Subgroup.zpowers (φ : D ⧸ V)).comap (QuotientGroup.mk' V) :=
      h ▸ Subgroup.mem_top g
    exact this
  have hdvd : orderOf T ∣ orderOf (φ : D ⧸ V) := by
    apply hV
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
  let ψ : D →* Equiv.Perm M := (monoidHomOfForallMemZpowers hgen hdvd).comp (QuotientGroup.mk' V)
  have hψφ : ψ φ = T := monoidHomOfForallMemZpowers_apply_gen hgen hdvd
  have hψV : ∀ g ∈ V, ψ g = 1 := fun g hg ↦ by
    simp only [ψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff g).2 hg, map_one]
  let U : Subgroup D :=
    { carrier := {g | ψ g 0 ∈ Fix ρ I ∧ ∀ y ∈ Fix ρ I, ψ g y = ψ g 0 + ρ g y}
      mul_mem' := fun {a b} ha hb ↦ by
        have h0 : ψ (a * b) 0 = ψ a 0 + ρ a (ψ b 0) := by
          rw [map_mul, Equiv.Perm.mul_apply, ha.2 _ hb.1]
        refine ⟨h0 ▸ add_mem ha.1 (fix_stable ρ I a hb.1), fun y hy ↦ ?_⟩
        rw [h0, map_mul, Equiv.Perm.mul_apply, hb.2 y hy,
          ha.2 _ (add_mem hb.1 (fix_stable ρ I b hy)), map_add, map_mul, Module.End.mul_apply,
          add_assoc]
      one_mem' := by simp
      inv_mem' := fun {a} ha ↦ by
        have key : ∀ y ∈ Fix ρ I, ψ a⁻¹ y = ρ a⁻¹ (y - ψ a 0) := fun y hy ↦ by
          rw [map_inv, Equiv.Perm.inv_eq_iff_eq,
            ha.2 _ (fix_stable ρ I a⁻¹ (sub_mem hy ha.1))]
          simp
        refine ⟨key 0 (zero_mem _) ▸ fix_stable ρ I a⁻¹ (sub_mem (zero_mem _) ha.1),
          fun y hy ↦ ?_⟩
        rw [key y hy, key 0 (zero_mem _), map_sub, map_sub, map_zero (ρ a⁻¹)]
        abel }
  have hUo : IsOpen (U : Set D) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    have h1 : (V : Set D) ∩ ⋂ y : M, {g | ρ g y = y} ∈ nhds (1 : D) := by
      refine IsOpen.mem_nhds (hVo.inter (isOpen_iInter_of_finite fun y ↦ (hρ y).isOpen_fiber y)) ?_
      exact ⟨one_mem V, by simp⟩
    refine Filter.mem_of_superset h1 fun g hg ↦ ?_
    have h2 : ∀ y, ρ g y = y := by simpa using hg.2
    have h3 := hψV g hg.1
    exact ⟨by simp [h3], fun y _ ↦ by simp [h3, h2]⟩
  have hU : U = ⊤ := ha U hUo
    (fun g hg ↦ ⟨by simp [hψV g (hIV hg)], fun y hy ↦ by simp [hψV g (hIV hg), hy g hg]⟩)
    ⟨by simpa [hψφ, T] using hm, fun y _ ↦ by simp [hψφ, T]⟩
  have hall : ∀ g, g ∈ U := fun g ↦ hU ▸ Subgroup.mem_top g
  refine ⟨fun g ↦ ψ g 0, ⟨⟨?_, fun g h ↦ ?_⟩, fun g hg ↦ by simp [hψV g (hIV hg)]⟩,
    by simp [hψφ, T]⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h1 : (fun x ↦ g⁻¹ * x) ⁻¹' (V : Set D) ∈ nhds g :=
      (hVo.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    filter_upwards [h1] with x hx
    have h2 : x = g * (g⁻¹ * x) := by group
    rw [h2, map_mul, hψV _ hx, mul_one]
  · show ψ (g * h) 0 = _
    rw [map_mul, Equiv.Perm.mul_apply, (hall g).2 _ (hall h).1]
end Grp
private theorem count {l : ℕ} {D C : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group C] [Finite C] (χ : D →* C) (hl : (Nat.card C).Coprime l)
    (I : Subgroup D) [hI : I.Normal] (φ : D)
    (ha : ∀ U : Subgroup D, IsOpen (U : Set D) → I ≤ U → φ ∈ U → U = ⊤)
    (hc : ∀ n : ℕ, 0 < n → ∃ V : Subgroup D, V.Normal ∧ IsOpen (V : Set D) ∧ I ≤ V ∧
      ∀ j : ℕ, φ ^ j ∈ V → n ∣ j) :
    UnrCount l D (I ⊓ χ.ker) := by
  intro R M _ _ _ _ ρ hρ hM hJ
  let ev : ZK ρ I → Fix ρ I := fun z ↦ ⟨z.1 φ, val_mem_fix ρ I z.2 φ⟩
  have hev : Function.Bijective ev := by
    refine ⟨fun z w h ↦ ?_, fun m ↦ ?_⟩
    · have h1 : z.1 φ = w.1 φ := congrArg Subtype.val h
      have := eq_zero_of_dense ρ I φ ha (sub_mem z.2 w.2) (by simp [h1])
      exact Subtype.ext (sub_eq_zero.1 this)
    · obtain ⟨z, hz, h⟩ := exists_cocycle ρ hρ I φ ha hc m.2
      exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  have hfin : Finite (ZK ρ I) := Finite.of_injective _ hev.1
  have hcard : Nat.card (ZK ρ I) = Nat.card (Fix ρ I) := Nat.card_eq_of_bijective _ hev
  have hcob : ∀ b, cob ρ b ∈ Zl ρ := fun b ↦
    ⟨(hρ b).comp (fun y ↦ y - b), fun g h ↦ by simp [cob]⟩
  let Φ : (ZK ρ I × M) →ₗ[R] (D → M) := (ZK ρ I).subtype.coprod (cob ρ)
  have hrange : LinearMap.range Φ = ZK ρ (I ⊓ χ.ker) := by
    apply le_antisymm
    · rintro _ ⟨⟨w, b⟩, rfl⟩
      refine ⟨add_mem w.2.1 (hcob b), fun g hg ↦ ?_⟩
      simp [Φ, cob, w.2.2 g hg.1, hJ g hg]
    · intro z hz
      obtain ⟨b, hb⟩ := UpperTheory.Reformulated.B.CoboundaryCriterion.isCoboundary_of_coprime ρ I.subtype (χ.comp I.subtype) hl hM z
        hz.1.2 (fun u hu ↦ hz.2 u ⟨u.2, hu⟩)
      refine ⟨(⟨z - cob ρ b, sub_mem hz.1 (hcob b), fun g hg ↦ ?_⟩, b), by simp [Φ]⟩
      have := hb ⟨g, hg⟩
      simp only [Subgroup.coe_subtype] at this
      simp [cob, this]
  have hker : Nat.card (LinearMap.ker Φ) = Nat.card (Fix ρ I) := by
    have hmem : ∀ p : LinearMap.ker Φ, p.1.1.1 = - cob ρ p.1.2 := fun p ↦
      eq_neg_of_add_eq_zero_left p.2
    refine Nat.card_eq_of_bijective (fun p ↦ ⟨p.1.2, fun g hg ↦ ?_⟩) ⟨fun p q h ↦ ?_, fun b ↦ ?_⟩
    · have h1 := p.1.1.2.2 g hg
      rw [hmem p] at h1
      have h2 : -(ρ g p.1.2 - p.1.2) = 0 := h1
      exact sub_eq_zero.1 (neg_eq_zero.1 h2)
    · have h1 : p.1.2 = q.1.2 := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (Subtype.ext (by rw [hmem p, hmem q, h1])) h1)
    · refine ⟨⟨(⟨- cob ρ b, neg_mem (hcob b), fun g hg ↦ ?_⟩, b), by simp [Φ]⟩, rfl⟩
      simp [cob, b.2 g hg]
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker Φ)
  rw [Nat.card_congr Φ.quotKerEquivRange.toEquiv, hrange, hker, Nat.card_prod, hcard] at h1
  have h2 : Nat.card (ZK ρ (I ⊓ χ.ker)) = Nat.card M :=
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1).symm
  have h3 : Finite (ZK ρ (I ⊓ χ.ker)) := Nat.finite_of_card_ne_zero (h2 ▸ Nat.card_pos.ne')
  exact ⟨h3, h2⟩
end UpperTheory.Reformulated.B.RootEquality
namespace UpperTheory.Reformulated.B.RootEquality
open NumberField IsDedekindDomain
private theorem finfield {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] (σ : K ≃ₐ[k] K) (S : Finset K) :
    ∃ j : ℕ, ∀ x ∈ S, σ x = x ^ (Nat.card k ^ j) := by
  cases nonempty_fintype k
  let L := IntermediateField.adjoin k (S : Set K)
  have : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Finite L := Module.finite_of_finite k
  obtain ⟨⟨j, hj⟩, h⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).2
    (σ.restrictNormal L)
  refine ⟨j, fun x hx ↦ ?_⟩
  have hx' : x ∈ L := IntermediateField.subset_adjoin k _ hx
  have h1 := σ.restrictNormal_commutes L ⟨x, hx'⟩
  rw [← h] at h1
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at h1
  rw [Nat.card_eq_fintype_card]
  simpa using h1.symm
section NT
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (A : ValuationSubring Ω)
open scoped Pointwise in
private theorem mem_dec {σ : G F Ω} : σ ∈ Dec A ↔ ∀ x, σ x ∈ A ↔ x ∈ A := by
  show σ • A = A ↔ _
  constructor
  · intro h x
    conv_lhs => rw [← h]
    exact ValuationSubring.smul_mem_pointwise_smul_iff (g := σ)
  · intro h
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
    have : σ (σ⁻¹ • x) = x := σ.apply_symm_apply x
    rw [this]
private theorem val_lt_iff (x : Ω) : A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
private theorem dec_lt {σ : G F Ω} (h : σ ∈ Dec A) (x : Ω) :
    A.valuation (σ x) < 1 ↔ A.valuation x < 1 := by
  rw [val_lt_iff, val_lt_iff, ← map_inv₀, (mem_dec A).1 h, map_eq_zero]
private theorem int_le (b : 𝓞 Ω) : A.valuation (b : Ω) ≤ 1 :=
  (A.valuation_le_one_iff _).2 (int_mem A b)
private theorem mem_cen {b : 𝓞 Ω} : b ∈ cen A ↔ A.valuation (b : Ω) < 1 :=
  A.valuation_lt_one_iff _
private theorem not_mem_cen {b : 𝓞 Ω} : b ∉ cen A ↔ A.valuation (b : Ω) = 1 := by
  rw [mem_cen, not_lt]
  exact ⟨fun h ↦ le_antisymm (int_le A b) h, fun h ↦ h.ge⟩
private theorem frac [NumberField F] [Algebra.IsAlgebraic F Ω] {q : ℕ} (hq0 : q ≠ 0)
    (hq : A.valuation (q : Ω) < 1) {x : Ω} (hx : x ∈ A) :
    ∃ b s : 𝓞 Ω, s ∉ cen A ∧ x * s = b := by
  let L := IntermediateField.adjoin F {x}
  have : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField L := NumberField.of_module_finite F L
  let f := algebraMap (𝓞 L) (𝓞 Ω)
  let P : HeightOneSpectrum (𝓞 L) :=
    { asIdeal := (cen A).comap f
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := fun h ↦ by
        have h1 : (q : 𝓞 L) ∈ (cen A).comap f := by
          rw [Ideal.mem_comap, mem_cen, map_natCast]
          simpa using hq
        rw [h, Ideal.mem_bot] at h1
        exact hq0 (by exact_mod_cast h1) }
  obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq
    (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : L)
  · exact ⟨f n, f d, d.2, congrArg Subtype.val h⟩
  · have h1 : x * (f n : Ω) = (f d : Ω) := congrArg Subtype.val h
    refine ⟨f d, f n, fun hn ↦ ?_, h1⟩
    apply d.2
    show f d ∈ cen A
    rw [mem_cen] at hn ⊢
    rw [← h1, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((A.valuation_le_one_iff _).2 hx) zero_le hn
private theorem coe_smul (σ : G F Ω) (b : 𝓞 Ω) : ((σ • b : 𝓞 Ω) : Ω) = σ b := rfl
open scoped Pointwise in
private theorem mem_stab {σ : G F Ω} :
    σ ∈ MulAction.stabilizer (G F Ω) (cen A) ↔ ∀ b, σ • b ∈ cen A ↔ b ∈ cen A := by
  show σ • cen A = cen A ↔ _
  constructor
  · intro h x
    conv_lhs => rw [← h]
    exact Ideal.smul_mem_pointwise_smul_iff
  · intro h
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h, smul_inv_smul]
open scoped Pointwise in
private theorem dec_le_stab : Dec A ≤ MulAction.stabilizer (G F Ω) (cen A) := fun σ h ↦
  (mem_stab A).2 fun b ↦ by rw [mem_cen, mem_cen, coe_smul, dec_lt A h]
open scoped Pointwise in
private theorem stab_le_dec [NumberField F] [Algebra.IsAlgebraic F Ω] {q : ℕ} (hq0 : q ≠ 0)
    (hq : A.valuation (q : Ω) < 1) : MulAction.stabilizer (G F Ω) (cen A) ≤ Dec A := by
  have key : ∀ σ ∈ MulAction.stabilizer (G F Ω) (cen A), ∀ x ∈ A, σ x ∈ A := by
    intro σ h x hx
    obtain ⟨b, s, hs, e⟩ := frac (F := F) A hq0 hq hx
    have h1 : A.valuation (σ s) = 1 := by
      rw [← coe_smul, ← not_mem_cen, (mem_stab A).1 h]; exact hs
    have h2 := int_le A (σ • b)
    rw [coe_smul, ← e, map_mul, map_mul, h1, mul_one] at h2
    exact (A.valuation_le_one_iff _).1 h2
  intro σ h
  refine (mem_dec A).2 fun x ↦ ⟨fun hx ↦ ?_, key σ h x⟩
  have := key σ⁻¹ (inv_mem h) _ hx
  rwa [show σ⁻¹ (σ x) = x from σ.symm_apply_apply x] at this
private theorem mem_ine [NumberField F] [Algebra.IsAlgebraic F Ω] {q : ℕ} (hq0 : q ≠ 0)
    (hq : A.valuation (q : Ω) < 1) {σ : G F Ω} (h : σ ∈ Dec A)
    (hb : ∀ b : 𝓞 Ω, A.valuation (σ b - b) < 1) : σ ∈ Ine A := by
  refine ⟨h, fun x hx ↦ ?_⟩
  obtain ⟨b, s, hs, e⟩ := frac (F := F) A hq0 hq ((A.valuation_le_one_iff _).1 hx)
  have h1 : A.valuation (σ s) = 1 := by
    rw [← coe_smul, ← not_mem_cen, (mem_stab A).1 (dec_le_stab A h)]; exact hs
  have h2 : (σ x - x) * σ s = (σ b - b) - x * (σ s - s) := by
    rw [← e, map_mul]; ring
  have h3 : A.valuation ((σ x - x) * σ s) < 1 := by
    rw [h2]
    refine Valuation.map_sub_lt _ (hb b) ?_
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hx zero_le (hb s)
  rwa [map_mul, h1, mul_one] at h3
private theorem isOpen_fix [Algebra.IsAlgebraic F Ω] (x : Ω) :
    IsOpen {σ : G F Ω | σ x = x} := by
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin F {x}).fixingSubgroup)
    (H₂ := MulAction.stabilizer (G F Ω) x)
    (fun σ hσ ↦ hσ ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩)
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin F {x}))
private theorem lc_apply [Algebra.IsAlgebraic F Ω] (x : Ω) :
    IsLocallyConstant fun σ : G F Ω ↦ σ x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h1 : (fun σ ↦ g⁻¹ * σ) ⁻¹' {σ : G F Ω | σ x = x} ∈ nhds g :=
    ((isOpen_fix x).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [h1] with σ hσ
  have h2 : σ = g * (g⁻¹ * σ) := by group
  have h3 : (g⁻¹ * σ) x = x := hσ
  rw [h2, AlgEquiv.mul_apply, h3]
private theorem dec_closed [Algebra.IsAlgebraic F Ω] :
    IsClosed (Dec (F := F) A : Set (G F Ω)) := by
  have : (Dec (F := F) A : Set (G F Ω)) = ⋂ x : Ω, (fun σ : G F Ω ↦ σ x) ⁻¹' {y | y ∈ A ↔ x ∈ A} := by
    ext σ
    simp [mem_dec]
  rw [this]
  exact isClosed_iInter fun x ↦ ⟨lc_apply x _ᶜ⟩
private theorem root_eq {N : ℕ} (hN : A.valuation (N : Ω) = 1) {x y : Ω} (hx : x ^ N = 1)
    (hy : y ^ N = 1) (h : A.valuation (x - y) < 1) : x = y := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hy1 : A.valuation y = 1 := by
    have := congrArg A.valuation hy
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le hN0).1 this
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  obtain ⟨u, rfl⟩ : ∃ u, x = u * y := ⟨x / y, by field_simp⟩
  rw [mul_pow, hy, mul_one] at hx
  rw [show u * y - y = (u - 1) * y by ring, map_mul, hy1, mul_one] at h
  have hu1 : A.valuation u = 1 := by
    have := congrArg A.valuation hx
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le hN0).1 this
  have hp : ∀ i : ℕ, A.valuation (u ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show u ^ (i + 1) - 1 = (u ^ i - 1) * u + (u - 1) by ring]
      refine Valuation.map_add_lt _ ?_ h
      rwa [map_mul, hu1, mul_one]
  have h2 := geom_sum_mul u N
  rw [hx, sub_self, mul_eq_zero, sub_eq_zero] at h2
  rcases h2 with h2 | h2
  · have h3 := Valuation.map_sum_lt A.valuation (s := Finset.range N) one_ne_zero
      fun i _ ↦ hp i
    simp [Finset.sum_sub_distrib, h2, hN] at h3
  · rw [h2, one_mul]
end NT
end UpperTheory.Reformulated.B.RootEquality
namespace UpperTheory.Reformulated.B.RootEquality
open NumberField IsDedekindDomain
section Fr
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
omit [NumberField F] [IsAlgClosure F Ω] in
private theorem lies (h : IsPlaceOver A v) : (cen A).LiesOver v.asIdeal :=
  ⟨by
    ext x
    rw [Ideal.mem_comap, mem_cen]
    exact (h x).symm⟩
private theorem fin_res (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
private theorem one_lt_q (v : HeightOneSpectrum (𝓞 F)) : 1 < Nat.card (𝓞 F ⧸ v.asIdeal) := by
  have := fin_res v
  have := v.isPrime
  exact Finite.one_lt_card
omit [IsAlgClosure F Ω] in
private theorem val_q (h : IsPlaceOver A v) :
    A.valuation (Nat.card (𝓞 F ⧸ v.asIdeal) : Ω) < 1 := by
  have := fin_res v
  have h1 : (Nat.card (𝓞 F ⧸ v.asIdeal) : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    cases nonempty_fintype (𝓞 F ⧸ v.asIdeal)
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero _
  simpa using (h _).2 h1
private theorem invariant : Algebra.IsInvariant (𝓞 F) (𝓞 Ω) (G F Ω) := by
  refine ⟨fun b hb ↦ ?_⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (b : Ω)).2
    fun σ ↦ congrArg Subtype.val (hb σ)
  have h1 : IsIntegral ℤ x := by
    have : IsIntegral ℤ (b : Ω) := b.isIntegral_coe
    rw [← hx] at this
    exact (isIntegral_algebraMap_iff (algebraMap F Ω).injective).1 this
  exact ⟨⟨x, h1⟩, Subtype.ext hx⟩
attribute [local instance] Ideal.Quotient.field in
private theorem exists_frob (h : IsPlaceOver A v) : ∃ φ ∈ Dec (F := F) A, ∀ b : 𝓞 Ω,
    A.valuation (φ b - b ^ Nat.card (𝓞 F ⧸ v.asIdeal)) < 1 := by
  have := lies h
  have := fin_res v
  have := v.isMaximal
  have : (cen A).IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (cen A) v.asIdeal
  have := invariant (F := F) (Ω := Ω)
  have : SMulCommClass (G F Ω) (𝓞 F) (𝓞 Ω) := ⟨fun σ a b ↦ Subtype.ext (by
    show σ (algebraMap F Ω a * b) = algebraMap F Ω a * σ b
    rw [map_mul, AlgEquiv.commutes])⟩
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : ContinuousSMul (G F Ω) (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun b ↦ by
    convert isOpen_fix (F := F) (b : Ω) using 1
    ext σ
    exact ⟨fun hσ ↦ congrArg Subtype.val hσ, fun hσ ↦ Subtype.ext hσ⟩
  cases nonempty_fintype (𝓞 F ⧸ v.asIdeal)
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G F Ω)
    v.asIdeal (cen A)
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 Ω ⧸ cen A))
  refine ⟨σ, stab_le_dec A (one_lt_q v).ne_bot (val_q h) σ.2, fun b ↦ ?_⟩
  have h1 := DFunLike.congr_fun hσ (Ideal.Quotient.mk (cen A) b)
  rw [Ideal.Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    ← Nat.card_eq_fintype_card] at h1
  simp only [← map_pow, Ideal.Quotient.eq, mem_cen] at h1
  exact h1
attribute [local instance] Ideal.Quotient.field in
private theorem exists_pow (h : IsPlaceOver A v) {g : G F Ω} (hg : g ∈ Dec A) (S : Finset (𝓞 Ω)) :
    ∃ j : ℕ, ∀ b ∈ S, A.valuation (g b - b ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j)) < 1 := by
  classical
  have := lies h
  have := fin_res v
  have := v.isMaximal
  have : (cen A).IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (cen A) v.asIdeal
  have : SMulCommClass (G F Ω) (𝓞 F) (𝓞 Ω) := ⟨fun σ a b ↦ Subtype.ext (by
    show σ (algebraMap F Ω a * b) = algebraMap F Ω a * σ b
    rw [map_mul, AlgEquiv.commutes])⟩
  obtain ⟨j, hj⟩ := finfield (Ideal.Quotient.stabilizerHom (cen A) v.asIdeal (G F Ω)
    ⟨g, dec_le_stab A hg⟩) (S.image (Ideal.Quotient.mk (cen A)))
  refine ⟨j, fun b hb ↦ ?_⟩
  have h1 := hj _ (Finset.mem_image_of_mem _ hb)
  rw [Ideal.Quotient.stabilizerHom_apply] at h1
  simp only [← map_pow, Ideal.Quotient.eq, mem_cen] at h1
  exact h1
omit [NumberField F] [IsAlgClosure F Ω] in
private theorem frob_pow {q : ℕ} {φ : G F Ω}
    (hφ : ∀ b : 𝓞 Ω, A.valuation (φ b - b ^ q) < 1) (j : ℕ) (b : 𝓞 Ω) :
    A.valuation ((φ ^ j) b - b ^ (q ^ j)) < 1 := by
  have hφ' : ∀ b : 𝓞 Ω, Ideal.Quotient.mk (cen A) (φ • b) = Ideal.Quotient.mk (cen A) b ^ q :=
    fun b ↦ by rw [← map_pow, Ideal.Quotient.eq, mem_cen]; exact hφ b
  have key : Ideal.Quotient.mk (cen A) ((φ ^ j) • b) = Ideal.Quotient.mk (cen A) b ^ (q ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, hφ', ih, ← pow_mul, pow_succ]
  rw [← map_pow, Ideal.Quotient.eq, mem_cen] at key
  exact key
private theorem dense (h : IsPlaceOver A v) (φ : Dec (F := F) A)
    (hφ : ∀ b : 𝓞 Ω, A.valuation (φ.1 b - b ^ Nat.card (𝓞 F ⧸ v.asIdeal)) < 1)
    (U : Subgroup (Dec (F := F) A)) (hU : IsOpen (U : Set (Dec (F := F) A)))
    (hI : (Ine A).subgroupOf (Dec A) ≤ U) (hφU : φ ∈ U) : U = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have : CompactSpace (Dec (F := F) A) := isCompact_iff_compactSpace.1 (dec_closed A).isCompact
  obtain ⟨σ, hσU, hσ⟩ := (U.isClosed_of_isOpen hU).isCompact.inter_iInter_nonempty
    (fun b : 𝓞 Ω ↦ {σ : Dec (F := F) A | A.valuation (σ.1 b - g.1 b) < 1})
    (fun b ↦ ⟨(lc_apply (F := F) (b : Ω)).comp_continuous continuous_subtype_val
      {y | A.valuation (y - g.1 b) < 1}ᶜ⟩)
    (fun S ↦ by
      obtain ⟨j, hj⟩ := exists_pow h g.2 S
      refine ⟨φ ^ j, pow_mem hφU j, ?_⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro b hb
      have := Valuation.map_sub_lt _ (frob_pow hφ j b) (hj b hb)
      rwa [sub_sub_sub_cancel_right] at this)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hσ
  have h1 : g⁻¹ * σ ∈ U := hI (mem_ine A (one_lt_q v).ne_bot (val_q h) (g⁻¹ * σ).2 fun b ↦ by
    rw [← dec_lt A g.2, map_sub]
    have : g.1 ((g⁻¹ * σ).1 b) = σ.1 b := g.1.apply_symm_apply _
    exact (congrArg (fun y ↦ A.valuation (y - g.1 b) < 1) this).mpr (hσ b))
  have h2 := mul_mem hσU (inv_mem h1)
  simpa using h2
private theorem levels (h : IsPlaceOver A v) (φ : Dec (F := F) A)
    (hφ : ∀ b : 𝓞 Ω, A.valuation (φ.1 b - b ^ Nat.card (𝓞 F ⧸ v.asIdeal)) < 1)
    (n : ℕ) (hn : 0 < n) : ∃ V : Subgroup (Dec (F := F) A), V.Normal ∧
      IsOpen (V : Set (Dec (F := F) A)) ∧ (Ine A).subgroupOf (Dec A) ≤ V ∧
      ∀ j : ℕ, φ ^ j ∈ V → n ∣ j := by
  have hq1 := one_lt_q v
  have hq := val_q h
  generalize Nat.card (𝓞 F ⧸ v.asIdeal) = q at hφ hq hq1
  have hqn : 1 < q ^ n := Nat.one_lt_pow hn.ne' hq1
  have hN : A.valuation ((q ^ n - 1 : ℕ) : Ω) = 1 := by
    rw [Nat.cast_sub hqn.le, Nat.cast_pow, Nat.cast_one, Valuation.map_sub_swap]
    apply Valuation.map_one_sub_of_lt
    rw [map_pow]
    exact pow_lt_one₀ zero_le hq hn.ne'
  have hN0 : q ^ n - 1 ≠ 0 := by omega
  have : NeZero (q ^ n - 1) := ⟨hN0⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (q ^ n - 1)
  have hroot : ∀ (σ : G F Ω) (x : Ω), x ^ (q ^ n - 1) = 1 → (σ x) ^ (q ^ n - 1) = 1 :=
    fun σ x hx ↦ by rw [← map_pow, hx, map_one]
  let V : Subgroup (Dec (F := F) A) :=
    { carrier := {σ | ∀ x : Ω, x ^ (q ^ n - 1) = 1 → σ.1 x = x}
      mul_mem' := fun {a b} ha hb x hx ↦ by
        show a.1 (b.1 x) = x
        rw [hb x hx, ha x hx]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun {a} ha x hx ↦ by
        show a.1.symm x = x
        rw [AlgEquiv.symm_apply_eq, ha x hx] }
  have hint : ∀ x : Ω, x ^ (q ^ n - 1) = 1 → IsIntegral ℤ x := fun x hx ↦
    IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) (hx ▸ isIntegral_one)
  refine ⟨V, ⟨fun a ha g x hx ↦ ?_⟩, ?_, fun σ hσ x hx ↦ ?_, fun j hj ↦ ?_⟩
  · show g.1 (a.1 (g.1⁻¹ x)) = x
    rw [ha _ (hroot _ x hx)]
    exact g.1.apply_symm_apply x
  · have : (V : Set (Dec (F := F) A)) = Subtype.val ⁻¹' {σ : G F Ω | σ ζ = ζ} := by
      ext σ
      refine ⟨fun hσ ↦ hσ ζ hζ.1, fun hσ x hx ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
      rw [map_pow, show σ.1 ζ = ζ from hσ]
    rw [this]
    exact (isOpen_fix ζ).preimage continuous_subtype_val
  · exact root_eq A hN (hroot _ x hx) hx (hσ.2 x (int_le A ⟨x, hint x hx⟩))
  · have h1 := frob_pow hφ j ⟨ζ, hint ζ hζ.1⟩
    have h2 : (φ.1 ^ j) ζ = ζ := hj ζ hζ.1
    have h3 : ζ = ζ ^ (q ^ j) := root_eq A hN hζ.1 (by rw [pow_right_comm, hζ.1, one_pow])
      (by
        change A.valuation ((φ.1 ^ j) ζ - ζ ^ (q ^ j)) < 1 at h1
        rwa [h2] at h1)
    have hqj : 1 ≤ q ^ j := Nat.one_le_pow _ _ (by omega)
    have h4 : ζ ^ (q ^ j - 1) = 1 := by
      have h0 : ζ ≠ 0 := hζ.ne_zero hN0
      apply mul_right_cancel₀ h0
      rw [← pow_succ, Nat.sub_add_cancel hqj, one_mul, ← h3]
    have h5 := Nat.gcd_eq_left (hζ.2 _ h4)
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at h5
    have h6 : q ^ n.gcd j = q ^ n := by
      have : 1 ≤ q ^ n.gcd j := Nat.one_le_pow _ _ (by omega)
      omega
    exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective hq1 h6)
omit [IsAlgClosure F Ω] in
private theorem ine_normal : ((Ine (F := F) A).subgroupOf (Dec A)).Normal := by
  refine ⟨fun a ha g ↦ ⟨(g * a * g⁻¹).2, fun x hx ↦ ?_⟩⟩
  have h1 : A.valuation (g.1⁻¹ x) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff] at hx ⊢
    exact ((mem_dec A).1 (inv_mem g.2) x).2 hx
  have h2 := (dec_lt A g.2 _).2 (ha.2 _ h1)
  rw [map_sub, show g.1 (g.1⁻¹ x) = x from g.1.apply_symm_apply x] at h2
  exact h2
end Fr
end UpperTheory.Reformulated.B.RootEquality
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.RootEquality
theorem _root_.solution :
    ∀ (l : Nat) [Fact (Nat.Prime l)] (F Ω : Type) [inst : Field F] [inst_1 : @NumberField F inst] [inst_2 : Field Ω]
      [inst_3 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))]
      [@IsAlgClosure F Ω (@Field.toCommRing F inst) inst_2 inst_3

          (@Module.Flat.isTorsionFree F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
            (@Semiring.toAddCommMonoid Ω
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))))
            (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
            (@Module.Flat.instOfIsDedekindDomainOfIsTorsionFree F Ω (@Field.toCommRing F inst)
              (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
              (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
              (@IsPrincipalIdealRing.isDedekindDomain F (@Field.toCommRing F inst)
                (@IsDomain.of_isSimpleRing F (@Field.toCommRing F inst)
                  (@DivisionRing.isSimpleRing F (@Field.toDivisionRing F inst)))
                (@IsPrincipalIdealRing.of_isSimpleRing F (@Field.toCommRing F inst)
                  (@DivisionRing.isSimpleRing F (@Field.toDivisionRing F inst))))
              (@Module.Flat.isTorsionFree F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@AddCommGroup.toAddCommMonoid Ω
                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                (@Module.FaithfullyFlat.toFlat F Ω (@Field.toCommRing F inst)
                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                  (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@Module.FaithfullyFlat.instOfNontrivialOfFree F Ω (@Field.toCommRing F inst)
                    (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                    (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@IsLocalRing.toNontrivial Ω
                      (@CommSemiring.toSemiring Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2)))
                      (@UpperTheory.V.Alg.IsCO.toIsLocalRing Ω Ω (@Field.toCommRing Ω inst_2)
                        (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                        (@Field.toCommRing Ω inst_2)
                        (@Algebra.id Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2)))
                        (@UpperTheory.V.Alg.IsCO.self Ω (@Field.toCommRing Ω inst_2)
                          (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                          (@instIsNoetherianRingOfIsArtinianRing Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))
                            (@instIsArtinianOfIsSemisimpleModuleOfFinite Ω
                              (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                              (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                              (@Semiring.toModule Ω
                                (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                              (@IsSemisimpleRing.isSemisimpleModule Ω
                                (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                (@Semiring.toModule Ω
                                  (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                (@instIsSemisimpleModuleOfIsSimpleModule Ω
                                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                  (@Semiring.toModule Ω
                                    (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@instIsSimpleModule Ω (@Field.toDivisionRing Ω inst_2))))
                              (@Module.Invertible.instFinite Ω Ω (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))
                                (@AddCommGroup.toAddCommMonoid Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                (@Semiring.toModule Ω
                                  (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                (@Module.Invertible.inst Ω (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))))))
                          (@UpperTheory.V.Alg.IsCO.complete Ω Ω (@Field.toCommRing Ω inst_2)

                            (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                            (@Field.toCommRing Ω inst_2)
                            (@Algebra.id Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2)))
                            (@UpperTheory.V.Alg.IsCO.self Ω (@Field.toCommRing Ω inst_2)
                              (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2) (@Field.henselian Ω inst_2))
                              (@instIsNoetherianRingOfIsArtinianRing Ω
                                (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))
                                (@instIsArtinianOfIsSemisimpleModuleOfFinite Ω
                                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                  (@Semiring.toModule Ω
                                    (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@IsSemisimpleRing.isSemisimpleModule Ω
                                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                    (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                    (@Semiring.toModule Ω
                                      (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@instIsSemisimpleModuleOfIsSimpleModule Ω
                                      (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                      (@Semiring.toModule Ω
                                        (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                      (@instIsSimpleModule Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@Module.Invertible.instFinite Ω Ω
                                    (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))
                                    (@AddCommGroup.toAddCommMonoid Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@Semiring.toModule Ω
                                      (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@Module.Invertible.inst Ω
                                      (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))))))
                              (@instIsAdicCompleteMaximalIdealOfIsArtinianRing Ω (@Field.toCommRing Ω inst_2)
                                (@instIsArtinianOfIsSemisimpleModuleOfFinite Ω
                                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                  (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                  (@Semiring.toModule Ω
                                    (@CommSemiring.toSemiring Ω (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2))))
                                  (@IsSemisimpleRing.isSemisimpleModule Ω
                                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                    (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                    (@Semiring.toModule Ω
                                      (@CommSemiring.toSemiring Ω
                                        (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2))))
                                    (@instIsSemisimpleModuleOfIsSimpleModule Ω
                                      (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)) Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                                      (@Semiring.toModule Ω
                                        (@Ring.toSemiring Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                      (@instIsSimpleModule Ω (@Field.toDivisionRing Ω inst_2))))
                                  (@Module.Invertible.instFinite Ω Ω
                                    (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2))
                                    (@AddCommGroup.toAddCommMonoid Ω
                                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2))))
                                    (@Semiring.toModule Ω
                                      (@CommSemiring.toSemiring Ω
                                        (@CommRing.toCommSemiring Ω (@Field.toCommRing Ω inst_2))))
                                    (@Module.Invertible.inst Ω
                                      (@Semifield.toCommSemiring Ω (@Field.toSemifield Ω inst_2)))))
                                (@HenselianLocalRing.toIsLocalRing Ω (@Field.toCommRing Ω inst_2)
                                  (@Field.henselian Ω inst_2))))))))

                    (@Module.Free.of_divisionRing F Ω (@Field.toDivisionRing F inst)
                      (@Ring.toAddCommGroup Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_2)))
                      (@Algebra.toModule F Ω (@CommRing.toCommSemiring F (@Field.toCommRing F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3)))))))]
      (A : @ValuationSubring Ω inst_2)
      (v :
        @IsDedekindDomain.HeightOneSpectrum (@NumberField.RingOfIntegers F inst)
          (@NumberField.instCommRingRingOfIntegers F inst))
      (C : Type) [inst_5 : CommGroup C] [Finite C]
      (χ :
        @MonoidHom (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)) C
          (@MulOneClass.toMulOne (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
            (@Monoid.toMulOneClass (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@DivInvMonoid.toMonoid (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Group.toDivInvMonoid (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))))))
          (@MulOneClass.toMulOne C
            (@Monoid.toMulOneClass C (@DivInvMonoid.toMonoid C (@Group.toDivInvMonoid C (@CommGroup.toGroup C inst_5)))))),
      @UpperTheory.Reformulated.B.RootEquality.IsPlaceOver F Ω inst inst_2 inst_3 A v →
        @IsOpen (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
            (@instTopologicalSpaceSubtype (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (fun (x : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) ↦
                @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3))
                  (@SetLike.instMembership
                    (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3))
                    (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@Subgroup.instSetLike (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3)))
                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A) x)
              (@krullTopology F Ω inst inst_2 inst_3))
            (@SetLike.coe
              (@Subgroup (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
              (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@Subgroup.instSetLike (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
              (@MonoidHom.ker (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)

                  (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                C
                (@Monoid.toMulOneClass C (@DivInvMonoid.toMonoid C (@Group.toDivInvMonoid C (@CommGroup.toGroup C inst_5))))
                χ)) →
          (Nat.card C).Coprime l →
            @UpperTheory.Reformulated.B.RootEquality.UnrCount l (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
              (@instTopologicalSpaceSubtype (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (fun (x : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) ↦
                  @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3))
                    (@SetLike.instMembership
                      (@Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                        (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                          inst_3))
                      (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@Subgroup.instSetLike (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                        (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                          inst_3)))
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A) x)
                (@krullTopology F Ω inst inst_2 inst_3))
              (@Min.min
                (@Subgroup (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
                (@Subgroup.instMin (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A)))
                (@Subgroup.subgroupOf (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
                  (@UpperTheory.Reformulated.B.RootEquality.Ine F Ω inst inst_1 inst_2 inst_3 A) (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                (@MonoidHom.ker (↥(@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  (@Subgroup.toGroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)
                    (@UpperTheory.Reformulated.B.RootEquality.Dec F Ω inst inst_2 inst_3 A))
                  C
                  (@Monoid.toMulOneClass C
                    (@DivInvMonoid.toMonoid C (@Group.toDivInvMonoid C (@CommGroup.toGroup C inst_5))))
                  χ)) := by
  intro l _ F Ω _ _ _ _ _ A v C _ _ χ h _ hl
  obtain ⟨φ, hφ, hφ'⟩ := UpperTheory.Reformulated.B.RootEquality.exists_frob h
  have := UpperTheory.Reformulated.B.RootEquality.ine_normal (F := F) (A := A)
  exact UpperTheory.Reformulated.B.RootEquality.count χ hl _ ⟨φ, hφ⟩ (UpperTheory.Reformulated.B.RootEquality.dense h ⟨φ, hφ⟩ hφ')
    (UpperTheory.Reformulated.B.RootEquality.levels h ⟨φ, hφ⟩ hφ')
end UpperTheory.Reformulated.B.RootEquality

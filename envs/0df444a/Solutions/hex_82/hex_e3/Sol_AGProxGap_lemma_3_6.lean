-- Prove2me | solution 1 for AGProxGap.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:22:52.243188+00:00
-- url     : https://prove2.me/submissions/97381217-b0d5-4c22-9310-4b45616a1f73

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_cd.hex_22.Def_AGProxGap_OnePointData
import Definitions.hex_5e.hex_b8.Def_AGProxGap_ConstExt
import Definitions.hex_2d.hex_0e.Def_AGProxGap_HasVanishing
import Definitions.hex_18.hex_e8.Def_AGProxGap_divG
import Definitions.hex_3f.hex_d7.Def_AGProxGap_rpoly
import Definitions.hex_f6.hex_b4.Def_AGProxGap_evalPolyAt
import Definitions.hex_f8.hex_98.Def_AGProxGap_agCode
import Definitions.hex_51.hex_bb.Def_AGProxGap_closeSet
import Definitions.hex_92.hex_cf.Def_BeatingGV42_goppaCode

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve
open Classical

universe u v

set_option maxHeartbeats 200000

open AGProxGap

namespace P2M_AGP

open IsDedekindDomain

section generic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem mem_maxIdeal_iff (v : Place K L) (a : v.toValuationSubring) :
    a ∈ IsLocalRing.maximalIdeal v.toValuationSubring ↔ v.adicValuation (a : L) < 1 := by
  rw [v.adicValuation_coe, HeightOneSpectrum.intValuation_lt_one_iff_mem,
    Place.heightOneSpectrum_asIdeal]

theorem mem_iff_adicVal_le_one (v : Place K L) (x : L) :
    x ∈ v.toValuationSubring ↔ v.adicValuation x ≤ 1 := by
  constructor
  · exact v.adicValuation_le_one_of_mem
  · intro h
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ v.toValuationSubring.zero_mem)
    have hinv : x⁻¹ ∈ v.toValuationSubring :=
      (v.toValuationSubring.mem_or_inv_mem x).resolve_left hx
    have hmax : (⟨x⁻¹, hinv⟩ : v.toValuationSubring) ∈
        IsLocalRing.maximalIdeal v.toValuationSubring := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨w, hw⟩
      apply hx
      have h1 : ((w : v.toValuationSubring) : L) *
          (((w⁻¹ : (v.toValuationSubring)ˣ) : v.toValuationSubring) : L) = 1 :=
        congrArg Subtype.val w.mul_inv
      rw [hw] at h1
      have h2 := (inv_mul_eq_one₀ hx0).mp h1
      rw [h2]; exact SetLike.coe_mem _
    have hlt := (mem_maxIdeal_iff v _).mp hmax
    simp only [map_inv₀] at hlt
    have hpos : 0 < v.adicValuation x := by
      rw [zero_lt_iff]; exact v.adicValuation_ne_zero hx0
    have := (one_le_inv₀ hpos).mpr h
    exact absurd hlt (not_lt.mpr this)

theorem le_exp_neg_one_iff (v : Place K L) (x : L) :
    v.adicValuation x ≤ WithZero.exp (-1 : ℤ) ↔ v.adicValuation x < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [v.adicValuation_eq_exp_neg_ord hx, WithZero.exp_le_exp, ← WithZero.exp_zero,
      WithZero.exp_lt_exp]
    omega

theorem mem_iff_ord_nonneg (v : Place K L) (x : L) :
    x ∈ v.toValuationSubring ↔ x = 0 ∨ 0 ≤ v.ord x := by
  rw [mem_iff_adicVal_le_one, v.adicValuation_le_one_iff]

end generic


section restrict

variable {Fq : Type u} [Field Fq] {F : Type v} [Field F] [Algebra Fq F] {n : ℕ}
  {P : Fin n → Place Fq F} {Pinf : Place Fq F}

theorem smul_basis_eq (E : ConstExt P Pinf) (c : Fq) (k : E.K) :
    algebraMap E.K E.FK (c • k) = (algebraMap Fq F c) • algebraMap E.K E.FK k := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply Fq E.K E.FK,
    ← IsScalarTower.algebraMap_apply Fq F E.FK]

/-- The `F`-span of the image of an `F_q`-basis of `K` is all of `FK`. -/
theorem span_basis_eq_top (E : ConstExt P Pinf) :
    Submodule.span F (Set.range (fun j => algebraMap E.K E.FK (Module.finBasis Fq E.K j))) = ⊤ := by
  set S : Set E.FK := Set.range (algebraMap E.K E.FK) with hS
  have h1 : IntermediateField.adjoin F S = ⊤ := by
    have h := congrArg IntermediateField.toSubfield E.adjoin_eq_top
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] at h
    rw [← IntermediateField.toSubfield_inj, IntermediateField.adjoin_toSubfield,
      IntermediateField.top_toSubfield, Set.union_comm, h]
  have halg : ∀ x ∈ S, IsAlgebraic F x := by
    rintro _ ⟨k, rfl⟩
    have hk : IsIntegral Fq k := Algebra.IsIntegral.isIntegral k
    have hk' : IsIntegral Fq (algebraMap E.K E.FK k) := by
      have := hk.map (IsScalarTower.toAlgHom Fq E.K E.FK)
      simpa using this
    exact (hk'.tower_top (A := F)).isAlgebraic
  have h2 : Algebra.adjoin F S = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic halg).mp h1
  have h3 : Subalgebra.toSubmodule (Algebra.adjoin F S) = Submodule.span F S := by
    rw [Algebra.adjoin_eq_span]
    congr 1
    have := Submonoid.closure_eq (MonoidHom.mrange (algebraMap E.K E.FK))
    rw [MonoidHom.coe_mrange] at this
    rw [hS, this, MonoidHom.coe_mrange]
  have h4 : (⊤ : Submodule F E.FK) = Submodule.span F S := by
    rw [← h3, h2, Algebra.top_toSubmodule]
  rw [eq_top_iff, h4]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  rw [← (Module.finBasis Fq E.K).sum_repr k, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [smul_basis_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem finrank_le (E : ConstExt P Pinf) :
    Module.finrank F E.FK ≤ Module.finrank Fq E.K := by
  have h := finrank_range_le_card (R := F)
    (fun j => algebraMap E.K E.FK (Module.finBasis Fq E.K j))
  rw [Set.finrank, span_basis_eq_top, finrank_top, Fintype.card_fin] at h
  exact h

theorem finiteDimensional (E : ConstExt P Pinf) : FiniteDimensional F E.FK := by
  refine ⟨⟨Finset.univ.image (fun j => algebraMap E.K E.FK (Module.finBasis Fq E.K j)), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact span_basis_eq_top E

theorem comap_ne_top (E : ConstExt P Pinf) (Q : Place E.K E.FK) :
    Q.toValuationSubring.comap (algebraMap F E.FK) ≠ ⊤ := by
  intro htop
  haveI := finiteDimensional E
  apply Q.ne_top'
  rw [eq_top_iff]
  intro x _
  have hmem : ∀ y : F, algebraMap F E.FK y ∈ Q.toValuationSubring := by
    intro y
    have : y ∈ Q.toValuationSubring.comap (algebraMap F E.FK) := htop ▸ ValuationSubring.mem_top y
    exact this
  let φ : F →+* Q.toValuationSubring := (algebraMap F E.FK).codRestrict Q.toValuationSubring hmem
  have hcomp : (algebraMap Q.toValuationSubring E.FK).comp φ = algebraMap F E.FK := by
    ext y; rfl
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hint' : IsIntegral Q.toValuationSubring x := by
    unfold IsIntegral at hint ⊢
    rw [← hcomp] at hint
    exact hint.of_comp
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  rw [← hy]; exact y.2

theorem comap_isPIR (E : ConstExt P Pinf) (Q : Place E.K E.FK) :
    IsPrincipalIdealRing (Q.toValuationSubring.comap (algebraMap F E.FK)) := by
  set A := Q.toValuationSubring.comap (algebraMap F E.FK) with hA
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hne : ∃ a ∈ I, a ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let N : A → ℕ := fun a => (Q.ord (algebraMap F E.FK (a : F))).toNat
  have hex : ∃ k : ℕ, ∃ a ∈ I, a ≠ 0 ∧ N a = k := by
    obtain ⟨a, haI, ha0⟩ := hne; exact ⟨N a, a, haI, ha0, rfl⟩
  obtain ⟨a0, ha0I, ha00, hk⟩ := Nat.find_spec hex
  have hmin : ∀ b ∈ I, b ≠ 0 → N a0 ≤ N b := by
    intro b hbI hb0
    rw [hk]; exact Nat.find_min' hex ⟨b, hbI, hb0, rfl⟩
  have hF0 : ∀ a : A, a ≠ 0 → (a : F) ≠ 0 := by
    intro a ha h; apply ha; ext; simpa using h
  have hord : ∀ a : A, a ≠ 0 → 0 ≤ Q.ord (algebraMap F E.FK (a : F)) := by
    intro a ha
    have hmemQ : algebraMap F E.FK (a : F) ∈ Q.toValuationSubring := a.2
    rcases (mem_iff_ord_nonneg Q _).mp hmemQ with h | h
    · exfalso; apply hF0 a ha
      exact (map_eq_zero_iff _ (algebraMap F E.FK).injective).mp h
    · exact h
  refine ⟨⟨a0, le_antisymm ?_ ?_⟩⟩
  · intro b hbI
    rw [Ideal.mem_span_singleton']
    by_cases hb0 : b = 0
    · exact ⟨0, by rw [hb0, zero_mul]⟩
    · have h1 := hmin b hbI hb0
      have h2 := hord a0 ha00
      have h3 := hord b hb0
      have hle : Q.ord (algebraMap F E.FK (a0 : F)) ≤ Q.ord (algebraMap F E.FK (b : F)) := by
        simp only [N] at h1; omega
      have ha0F := hF0 a0 ha00
      have hbF := hF0 b hb0
      have ha0F' : algebraMap F E.FK (a0 : F) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F E.FK).injective).mpr ha0F
      have hbF' : algebraMap F E.FK (b : F) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F E.FK).injective).mpr hbF
      refine ⟨⟨(b : F) / (a0 : F), ?_⟩, ?_⟩
      · show algebraMap F E.FK ((b : F) / (a0 : F)) ∈ Q.toValuationSubring
        rw [mem_iff_ord_nonneg]; right
        rw [map_div₀, div_eq_mul_inv, Q.ord_mul hbF' (inv_ne_zero ha0F'), Q.ord_inv]
        linarith
      · apply Subtype.ext
        show (b : F) / (a0 : F) * (a0 : F) = (b : F)
        field_simp
  · exact (Ideal.span_singleton_le_iff_mem I).mpr ha0I

/-- The restriction of a place of `FK/K` to `F/F_q`. -/
noncomputable def restrictPlace (E : ConstExt P Pinf) (Q : Place E.K E.FK) : Place Fq F where
  toValuationSubring := Q.toValuationSubring.comap (algebraMap F E.FK)
  algebraMap_mem' a := by
    show algebraMap F E.FK (algebraMap Fq F a) ∈ Q.toValuationSubring
    rw [← IsScalarTower.algebraMap_apply Fq F E.FK, IsScalarTower.algebraMap_apply Fq E.K E.FK]
    exact Q.algebraMap_mem' _
  ne_top' := comap_ne_top E Q
  isPrincipalIdealRing' := comap_isPIR E Q

theorem mem_restrict_iff (E : ConstExt P Pinf) (Q : Place E.K E.FK) (y : F) :
    y ∈ (restrictPlace E Q).toValuationSubring ↔ algebraMap F E.FK y ∈ Q.toValuationSubring :=
  Iff.rfl

theorem restrict_lift (E : ConstExt P Pinf) (i : Fin n) : restrictPlace E (E.lift i) = P i :=
  Place.ext (E.lift_comap i)

theorem restrict_liftInf (E : ConstExt P Pinf) : restrictPlace E E.liftInf = Pinf :=
  Place.ext E.liftInf_comap

theorem eq_liftInf_of (E : ConstExt P Pinf) (Q : Place E.K E.FK) (h : restrictPlace E Q = Pinf) :
    Q = E.liftInf :=
  E.liftInf_unique Q (congrArg Place.toValuationSubring h)

theorem lift_injective (E : ConstExt P Pinf) {m : ℕ} (hP : OnePointData P Pinf m) :
    Function.Injective E.lift := by
  intro i j h
  apply hP.injective
  rw [← restrict_lift E i, ← restrict_lift E j, h]

theorem lift_ne_liftInf (E : ConstExt P Pinf) {m : ℕ} (hP : OnePointData P Pinf m) (i : Fin n) :
    E.lift i ≠ E.liftInf := by
  intro h
  apply hP.ne_inf i
  rw [← restrict_lift E i, h, restrict_liftInf]

theorem algebraMap_mem_of_ne (E : ConstExt P Pinf) {m : ℕ} {f : F}
    (hf : f ∈ LSpace (divG Pinf m)) (Q : Place E.K E.FK) (hQ : Q ≠ E.liftInf) :
    algebraMap F E.FK f ∈ Q.toValuationSubring := by
  have hp : restrictPlace E Q ≠ Pinf := fun h => hQ (eq_liftInf_of E Q h)
  have := hf (restrictPlace E Q)
  rw [divG, Finsupp.single_apply, if_neg (Ne.symm hp), WithZero.exp_zero] at this
  exact (mem_iff_adicVal_le_one (restrictPlace E Q) f).mpr this

end restrict

section residue

variable {Fq : Type u} [Field Fq] {F : Type v} [Field F] [Algebra Fq F] {n : ℕ}
  {P : Fin n → Place Fq F} {Pinf : Place Fq F}

theorem mem_maxIdeal_restrict_iff (E : ConstExt P Pinf) (Q : Place E.K E.FK) (y : F)
    (hy : y ∈ (restrictPlace E Q).toValuationSubring) :
    (⟨y, hy⟩ : (restrictPlace E Q).toValuationSubring) ∈ IsLocalRing.maximalIdeal _ ↔
      (⟨algebraMap F E.FK y, hy⟩ : Q.toValuationSubring) ∈ IsLocalRing.maximalIdeal _ := by
  rw [ValuationSubring.valuation_lt_one_iff, ValuationSubring.valuation_lt_one_iff,
    ← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
  have e1 : (y = 0) ↔ (algebraMap F E.FK y = 0) :=
    (map_eq_zero_iff _ (algebraMap F E.FK).injective).symm
  have e2 : (y⁻¹ ∉ (restrictPlace E Q).toValuationSubring) ↔
      ((algebraMap F E.FK y)⁻¹ ∉ Q.toValuationSubring) := by
    rw [mem_restrict_iff, map_inv₀]
  exact or_congr e1 e2

theorem residue_algebraMap (E : ConstExt P Pinf) (Q : Place E.K E.FK)
    (hp : (restrictPlace E Q).IsRational) (y : F)
    (hy : y ∈ (restrictPlace E Q).toValuationSubring) :
    IsLocalRing.residue Q.toValuationSubring ⟨algebraMap F E.FK y, hy⟩ =
      algebraMap E.K Q.ResidueField (algebraMap Fq E.K ((restrictPlace E Q).evalAt y)) := by
  set p := restrictPlace E Q with hpdef
  set c := p.evalAt y with hcdef
  have h1 : algebraMap Fq p.ResidueField c = IsLocalRing.residue _ ⟨y, hy⟩ :=
    p.algebraMap_evalAt hp hy
  have hc : algebraMap Fq F c ∈ p.toValuationSubring := p.algebraMap_mem' c
  have hdiff : (⟨y - algebraMap Fq F c, sub_mem hy hc⟩ : p.toValuationSubring) ∈
      IsLocalRing.maximalIdeal _ := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have : (⟨y - algebraMap Fq F c, sub_mem hy hc⟩ : p.toValuationSubring) =
        ⟨y, hy⟩ - algebraMap Fq p.toValuationSubring c := rfl
    rw [this, map_sub, ← h1, sub_eq_zero]
    rfl
  have hdiff' := (mem_maxIdeal_restrict_iff E Q _ _).mp hdiff
  rw [← IsLocalRing.residue_eq_zero_iff] at hdiff'
  have hc' : algebraMap F E.FK (algebraMap Fq F c) = algebraMap E.K E.FK (algebraMap Fq E.K c) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : (⟨algebraMap F E.FK (y - algebraMap Fq F c), sub_mem hy hc⟩ : Q.toValuationSubring) =
      ⟨algebraMap F E.FK y, hy⟩ - algebraMap E.K Q.toValuationSubring (algebraMap Fq E.K c) := by
    apply Subtype.ext
    simp only [map_sub, hc']
    rfl
  rw [this, map_sub, sub_eq_zero] at hdiff'
  rw [hdiff']
  rfl

theorem normalize (E : ConstExt P Pinf) (Q : Place E.K E.FK)
    (hp : (restrictPlace E Q).IsRational)
    {ι : Type*} [Fintype ι] (ω : ι → Q.toValuationSubring)
    (hind : ∀ a : ι → Fq, ∑ j, algebraMap E.K Q.ResidueField (algebraMap Fq E.K (a j)) *
        IsLocalRing.residue _ (ω j) = 0 → ∀ j, a j = 0)
    (c : ι → F) (hc : ∃ j, c j ≠ 0) :
    ∃ j0, c j0 ≠ 0 ∧ ∃ w : E.FK, Q.adicValuation w = 1 ∧
      ∑ j, algebraMap F E.FK (c j) * (ω j : E.FK) = algebraMap F E.FK (c j0) * w := by
  set p := restrictPlace E Q with hpdef
  obtain ⟨j0, hj0mem, hj0min⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun j => c j ≠ 0)) (fun j => p.ord (c j))
    (by obtain ⟨j, hj⟩ := hc; exact ⟨j, by simp [hj]⟩)
  have hj0 : c j0 ≠ 0 := by simpa using hj0mem
  refine ⟨j0, hj0, ?_⟩
  set d : ι → F := fun j => c j / c j0 with hddef
  have hd : ∀ j, d j ∈ p.toValuationSubring := by
    intro j
    by_cases hcj : c j = 0
    · simp only [d, hcj, zero_div]; exact p.toValuationSubring.zero_mem
    · rw [mem_iff_ord_nonneg]; right
      have := hj0min j (by simp [hcj])
      simp only [d, div_eq_mul_inv]
      rw [p.ord_mul hcj (inv_ne_zero hj0), p.ord_inv]
      linarith
  let w' : Q.toValuationSubring :=
    ∑ j, (⟨algebraMap F E.FK (d j), hd j⟩ : Q.toValuationSubring) * ω j
  refine ⟨(w' : E.FK), ?_, ?_⟩
  · rw [Q.adicValuation_coe_eq_one_iff, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro hres
    simp only [w', map_sum, map_mul] at hres
    simp only [residue_algebraMap E Q hp] at hres
    have := hind _ hres j0
    simp only [d, div_self hj0, Place.evalAt_one] at this
    exact one_ne_zero this
  · simp only [w']
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [d]
    rw [map_div₀]
    have : algebraMap F E.FK (c j0) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F E.FK).injective).mpr hj0
    field_simp

theorem hind_basis (E : ConstExt P Pinf) (Q : Place E.K E.FK)
    (a : Fin (Module.finrank Fq E.K) → Fq)
    (ha : ∑ j, algebraMap E.K Q.ResidueField (algebraMap Fq E.K (a j)) *
        IsLocalRing.residue Q.toValuationSubring
          (algebraMap E.K Q.toValuationSubring (Module.finBasis Fq E.K j)) = 0) :
    ∀ j, a j = 0 := by
  have hsum : ∑ j, algebraMap E.K Q.ResidueField (algebraMap Fq E.K (a j)) *
      IsLocalRing.residue Q.toValuationSubring
        (algebraMap E.K Q.toValuationSubring (Module.finBasis Fq E.K j)) =
      algebraMap E.K Q.ResidueField (∑ j, a j • Module.finBasis Fq E.K j) := by
    rw [map_sum]; apply Finset.sum_congr rfl; intro j _
    rw [Algebra.smul_def, map_mul]; rfl
  rw [hsum, map_eq_zero_iff _ (algebraMap E.K Q.ResidueField).injective] at ha
  exact Fintype.linearIndependent_iff.mp (Module.finBasis Fq E.K).linearIndependent a ha

theorem isRational_of (E : ConstExt P Pinf) (Q : Place E.K E.FK)
    (hp : (restrictPlace E Q).IsRational) : Q.IsRational := by
  intro β
  by_contra hβ
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective β
  let ω : Option (Fin (Module.finrank Fq E.K)) → Q.toValuationSubring :=
    fun o => o.elim x (fun j => algebraMap E.K Q.toValuationSubring (Module.finBasis Fq E.K j))
  have hind : ∀ a : Option (Fin (Module.finrank Fq E.K)) → Fq,
      ∑ j, algebraMap E.K Q.ResidueField (algebraMap Fq E.K (a j)) *
        IsLocalRing.residue _ (ω j) = 0 → ∀ j, a j = 0 := by
    intro a ha
    rw [Fintype.sum_option] at ha
    simp only [ω, Option.elim, hx] at ha
    have hsum : ∑ j, algebraMap E.K Q.ResidueField (algebraMap Fq E.K (a (some j))) *
        IsLocalRing.residue Q.toValuationSubring
          (algebraMap E.K Q.toValuationSubring (Module.finBasis Fq E.K j)) =
        algebraMap E.K Q.ResidueField (∑ j, a (some j) • Module.finBasis Fq E.K j) := by
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hsum] at ha
    have hnone : a none = 0 := by
      by_contra hne
      apply hβ
      have hne' : algebraMap E.K Q.ResidueField (algebraMap Fq E.K (a none)) ≠ 0 := by
        rw [map_ne_zero_iff _ (algebraMap E.K Q.ResidueField).injective,
          map_ne_zero_iff _ (algebraMap Fq E.K).injective]
        exact hne
      refine ⟨-(algebraMap Fq E.K (a none))⁻¹ * ∑ j, a (some j) • Module.finBasis Fq E.K j, ?_⟩
      have hY : algebraMap E.K Q.ResidueField (∑ j, a (some j) • Module.finBasis Fq E.K j) =
          -(algebraMap E.K Q.ResidueField (algebraMap Fq E.K (a none)) * β) := by
        linear_combination ha
      rw [map_mul, map_neg, map_inv₀, hY, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hne',
        one_mul]
    rw [hnone, map_zero, map_zero, zero_mul, zero_add,
      map_eq_zero_iff _ (algebraMap E.K Q.ResidueField).injective] at ha
    have hlin := Fintype.linearIndependent_iff.mp (Module.finBasis Fq E.K).linearIndependent
      (fun j => a (some j)) ha
    intro j
    cases j with
    | none => exact hnone
    | some j => exact hlin j
  have hli : LinearIndependent F (fun o => (ω o : E.FK)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push_neg at hne
    obtain ⟨j0, hj0, w, hw, heq⟩ := normalize E Q hp ω hind g hne
    have h0 : ∑ j, algebraMap F E.FK (g j) * (ω j : E.FK) = 0 := by
      rw [← hg]; apply Finset.sum_congr rfl; intro j _; rw [Algebra.smul_def]
    rw [h0] at heq
    have hw0 : w ≠ 0 := by intro h; rw [h, map_zero] at hw; exact zero_ne_one hw
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F E.FK).injective).mpr hj0) hw0 heq.symm
  haveI := finiteDimensional E
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_fin] at h1
  have h2 := finrank_le E
  omega

theorem ord_algebraMap (E : ConstExt P Pinf) (Q : Place E.K E.FK)
    (hp : (restrictPlace E Q).IsRational) (x : F) :
    Q.ord (algebraMap F E.FK x) = (restrictPlace E Q).ord x := by
  set p := restrictPlace E Q with hpdef
  have hinj := (algebraMap F E.FK).injective
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible p.toValuationSubring
  set e := Q.ord (algebraMap F E.FK (t : F)) with he
  have htF : (t : F) ≠ 0 := by
    intro h; apply ht.ne_zero; exact Subtype.ext h
  have hunit : ∀ u : p.toValuationSubringˣ,
      Q.ord (algebraMap F E.FK ((u : p.toValuationSubring) : F)) = 0 := by
    intro u
    have h1 : algebraMap F E.FK ((u : p.toValuationSubring) : F) ∈ Q.toValuationSubring :=
      (u : p.toValuationSubring).2
    have h2 : algebraMap F E.FK (((u⁻¹ : p.toValuationSubringˣ) : p.toValuationSubring) : F) ∈
        Q.toValuationSubring := ((u⁻¹ : p.toValuationSubringˣ) : p.toValuationSubring).2
    have hprod : ((u : p.toValuationSubring) : F) *
        (((u⁻¹ : p.toValuationSubringˣ) : p.toValuationSubring) : F) = 1 :=
      congrArg Subtype.val u.mul_inv
    have hne1 : ((u : p.toValuationSubring) : F) ≠ 0 := left_ne_zero_of_mul_eq_one hprod
    have hne2 : (((u⁻¹ : p.toValuationSubringˣ) : p.toValuationSubring) : F) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hprod
    have hne1' := (map_ne_zero_iff _ hinj).mpr hne1
    have hne2' := (map_ne_zero_iff _ hinj).mpr hne2
    have h1' := ((mem_iff_ord_nonneg Q _).mp h1).resolve_left hne1'
    have h2' := ((mem_iff_ord_nonneg Q _).mp h2).resolve_left hne2'
    have := congrArg (fun z => Q.ord (algebraMap F E.FK z)) hprod
    simp only [map_mul, map_one, Q.ord_one] at this
    rw [Q.ord_mul hne1' hne2'] at this
    omega
  have hmul : ∀ y : F, y ≠ 0 → Q.ord (algebraMap F E.FK y) = p.ord y * e := by
    intro y hy
    obtain ⟨u, hu⟩ := p.exists_unit_mul_zpow hy ht
    have hu0 : algebraMap F E.FK ((u : p.toValuationSubring) : F) ≠ 0 := by
      rw [map_ne_zero_iff _ hinj]
      intro h3
      have h4 : ((u : p.toValuationSubring) : F) *
          (((u⁻¹ : p.toValuationSubringˣ) : p.toValuationSubring) : F) = 1 :=
        congrArg Subtype.val u.mul_inv
      rw [h3, zero_mul] at h4
      exact zero_ne_one h4
    have htF' : algebraMap F E.FK (t : F) ≠ 0 := (map_ne_zero_iff _ hinj).mpr htF
    conv_lhs => rw [hu]
    rw [map_mul, map_zpow₀, Q.ord_mul hu0 (zpow_ne_zero _ htF'), hunit u, Q.ord_zpow, zero_add]
  have he1 : e = 1 := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible Q.toValuationSubring
    have hπord : Q.ord (π : E.FK) = 1 := Q.ord_coe_irreducible hπ
    have hπ0 : (π : E.FK) ≠ 0 := by
      intro h; apply hπ.ne_zero; exact Subtype.ext h
    have hπmem : (π : E.FK) ∈ Submodule.span F
        (Set.range (fun j => algebraMap E.K E.FK (Module.finBasis Fq E.K j))) := by
      rw [span_basis_eq_top]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hπmem
    let ω : Fin (Module.finrank Fq E.K) → Q.toValuationSubring :=
      fun j => algebraMap E.K Q.toValuationSubring (Module.finBasis Fq E.K j)
    have hc0 : ∃ j, c j ≠ 0 := by
      by_contra h; push_neg at h
      apply hπ0; rw [← hc]; simp [h]
    obtain ⟨j0, hj0, w, hw, heq⟩ := normalize E Q hp ω (hind_basis E Q) c hc0
    have hπ' : (π : E.FK) = algebraMap F E.FK (c j0) * w := by
      rw [← heq, ← hc]; apply Finset.sum_congr rfl; intro j _; rw [Algebra.smul_def]; rfl
    have hw0 : w ≠ 0 := by intro h; rw [h, map_zero] at hw; exact zero_ne_one hw
    have hword : Q.ord w = 0 := by unfold Place.ord; rw [hw]; simp
    rw [hπ', Q.ord_mul ((map_ne_zero_iff _ hinj).mpr hj0) hw0, hword, add_zero,
      hmul _ hj0] at hπord
    have he0 : 0 ≤ e := by
      have h3 : algebraMap F E.FK (t : F) ∈ Q.toValuationSubring := t.2
      exact ((mem_iff_ord_nonneg Q _).mp h3).resolve_left ((map_ne_zero_iff _ hinj).mpr htF)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hπord with h | h
    · exact h.2
    · omega
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [hmul x hx, he1, mul_one]

theorem adicVal_algebraMap (E : ConstExt P Pinf) (Q : Place E.K E.FK)
    (hp : (restrictPlace E Q).IsRational) (x : F) :
    Q.adicValuation (algebraMap F E.FK x) = (restrictPlace E Q).adicValuation x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Q.adicValuation_eq_exp_neg_ord ((map_ne_zero_iff _ (algebraMap F E.FK).injective).mpr hx),
      (restrictPlace E Q).adicValuation_eq_exp_neg_ord hx, ord_algebraMap E Q hp]

end residue

section evalRational

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem eval_mem (Q : Place K L) (A : Polynomial L)
    (hA : ∀ j, A.coeff j ∈ Q.toValuationSubring) (c : K) :
    A.eval (algebraMap K L c) ∈ Q.toValuationSubring := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact sum_mem (fun j _ => mul_mem (hA j) (pow_mem (Q.algebraMap_mem' c) j))

theorem eval_evalPolyAt (Q : Place K L) (hQ : Q.IsRational) (A : Polynomial L)
    (hA : ∀ j, A.coeff j ∈ Q.toValuationSubring) (c : K)
    (h : A.eval (algebraMap K L c) ∈ Q.toValuationSubring) :
    algebraMap K Q.ResidueField ((evalPolyAt Q A).eval c) =
      IsLocalRing.residue _ ⟨A.eval (algebraMap K L c), h⟩ := by
  have hsum : (⟨A.eval (algebraMap K L c), h⟩ : Q.toValuationSubring) =
      ∑ j ∈ A.support, (⟨A.coeff j, hA j⟩ : Q.toValuationSubring) *
        (algebraMap K Q.toValuationSubring c) ^ j := by
    apply Subtype.ext
    show Polynomial.eval (algebraMap K L c) A = _
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      Place.coe_algebraMap, Subtype.coe_mk]
  rw [hsum, map_sum]
  simp only [evalPolyAt, Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    map_sum, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [Q.algebraMap_evalAt hQ (hA j)]
  rfl

theorem eval_mem_LSpace (D : Divisor K L) (A : Polynomial L) (hA : ∀ j, A.coeff j ∈ LSpace D)
    (c : K) : A.eval (algebraMap K L c) ∈ LSpace D := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply Submodule.sum_mem
  intro j _
  rw [mul_comm, ← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hA j)

theorem natDegree_evalPolyAt_le (Q : Place K L) (A : Polynomial L) :
    (evalPolyAt Q A).natDegree ≤ A.natDegree := by
  unfold evalPolyAt
  rw [Polynomial.sum_def]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp j hj)

end evalRational

section main

theorem divG_apply_ne {K L : Type*} [Field K] [Field L] [Algebra K L] {Q0 Q : Place K L}
    (m : ℕ) (h : Q0 ≠ Q) : (divG Q0 m) Q = 0 := by
  unfold divG; exact Finsupp.single_eq_of_ne' h

theorem divG_apply_self {K L : Type*} [Field K] [Field L] [Algebra K L] (Q0 : Place K L)
    (m : ℕ) : (divG Q0 m) Q0 = m := by
  unfold divG; exact Finsupp.single_eq_same

theorem mem_of_LSpace_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {D : Divisor K L}
    {x : L} (hx : x ∈ LSpace D) (Q : Place K L) (hQ : D Q = 0) :
    x ∈ Q.toValuationSubring := by
  rw [mem_iff_adicVal_le_one]
  have := mem_lSpace_iff.mp hx Q
  rwa [hQ, WithZero.exp_zero] at this

variable {Fq : Type u} [Field Fq] {F : Type v} [Field F] [Algebra Fq F] {n : ℕ}
  {P : Fin n → Place Fq F} {Pinf : Place Fq F}

theorem curve_apply {ℓ : ℕ} (u : Fin (ℓ + 1) → Fin n → Fq) (z : Fq) (i : Fin n) :
    curve u z i = (rpoly u i).eval z := by
  simp only [curve, rpoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  apply Finset.sum_congr rfl; intro j _; ring

theorem rational_lift (E : ConstExt P Pinf) {m : ℕ} (hP : OnePointData P Pinf m) (i : Fin n) :
    (E.lift i).IsRational :=
  isRational_of E (E.lift i) (by rw [restrict_lift]; exact hP.isRational i)

theorem residue_f (E : ConstExt P Pinf) {m : ℕ} (hP : OnePointData P Pinf m) (i : Fin n)
    (f : F) (hfmem : algebraMap F E.FK f ∈ (E.lift i).toValuationSubring) :
    IsLocalRing.residue _ (⟨algebraMap F E.FK f, hfmem⟩ : (E.lift i).toValuationSubring) =
      algebraMap E.K (E.lift i).ResidueField (algebraMap Fq E.K ((P i).evalAt f)) := by
  have hp : (restrictPlace E (E.lift i)).IsRational := by
    rw [restrict_lift]; exact hP.isRational i
  rw [residue_algebraMap E (E.lift i) hp f hfmem, restrict_lift]

theorem key (E : ConstExt P Pinf) {m e : ℕ} (hP : OnePointData P Pinf m)
    (H : Divisor E.K E.FK)
    (hHD : ∀ i, H (E.lift i) = 0) (hHG : H E.liftInf = 0) (hHvan : HasVanishing E m H e)
    {ℓ : ℕ} (u : Fin (ℓ + 1) → Fin n → Fq)
    (A B : Polynomial E.FK) (hAL : ∀ j, A.coeff j ∈ LSpace H)
    (hBL : ∀ j, B.coeff j ∈ LSpace (divG E.liftInf m + H))
    (hAB : ∀ i, evalPolyAt (E.lift i) A * (rpoly u i).map (algebraMap Fq E.K) =
      evalPolyAt (E.lift i) B)
    (z : Fq) (f : F) (hf : f ∈ LSpace (divG Pinf m))
    (hd : hammingDist (curve u z) (BeatingGV42.evalVec P f) ≤ e) :
    B.eval (algebraMap Fq E.FK z) = A.eval (algebraMap Fq E.FK z) * algebraMap F E.FK f := by
  rw [IsScalarTower.algebraMap_apply Fq E.K E.FK z]
  have hAgcard : n - e ≤
      (Finset.univ.filter (fun i => (rpoly u i).eval z = (P i).evalAt f)).card := by
    have h1 : hammingDist (curve u z) (BeatingGV42.evalVec P f) =
        (Finset.univ.filter (fun i => ¬ ((rpoly u i).eval z = (P i).evalAt f))).card := by
      unfold hammingDist
      exact congrArg Finset.card (Finset.filter_congr (fun i _ => by
        rw [curve_apply]; exact Iff.rfl))
    have h2 : (Finset.univ.filter (fun i => (rpoly u i).eval z = (P i).evalAt f)).card +
        (Finset.univ.filter (fun i => ¬ ((rpoly u i).eval z = (P i).evalAt f))).card = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨I, hIAg, hIcard⟩ := Finset.exists_subset_card_eq hAgcard
  have hvan := hHvan I hIcard
  have hABz : ∀ i, (evalPolyAt (E.lift i) A).eval (algebraMap Fq E.K z) *
      algebraMap Fq E.K ((rpoly u i).eval z) = (evalPolyAt (E.lift i) B).eval (algebraMap Fq E.K z) := by
    intro i
    have h := congrArg (Polynomial.eval (algebraMap Fq E.K z)) (hAB i)
    rwa [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h
  generalize hc : algebraMap Fq E.K z = c at hABz ⊢
  have hg : B.eval (algebraMap E.K E.FK c) - A.eval (algebraMap E.K E.FK c) * algebraMap F E.FK f ∈
      LSpace (divG E.liftInf m + H - ∑ i ∈ I, Finsupp.single (E.lift i) (1 : ℤ)) := by
    rw [mem_lSpace_iff]
    intro Q
    have hBQ := mem_lSpace_iff.mp (eval_mem_LSpace _ B hBL c) Q
    have hAQ := mem_lSpace_iff.mp (eval_mem_LSpace _ A hAL c) Q
    have hgle : Q.adicValuation (B.eval (algebraMap E.K E.FK c) -
          A.eval (algebraMap E.K E.FK c) * algebraMap F E.FK f) ≤
        max (Q.adicValuation (B.eval (algebraMap E.K E.FK c)))
          (Q.adicValuation (A.eval (algebraMap E.K E.FK c)) *
            Q.adicValuation (algebraMap F E.FK f)) := by
      have := Valuation.map_sub Q.adicValuation (B.eval (algebraMap E.K E.FK c))
        (A.eval (algebraMap E.K E.FK c) * algebraMap F E.FK f)
      rwa [map_mul] at this
    have hsumQ : (∑ i ∈ I, Finsupp.single (E.lift i) (1 : ℤ)) Q =
        ∑ i ∈ I, (if E.lift i = Q then (1:ℤ) else 0) := by
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl; intro i _; rw [Finsupp.single_apply]
    rw [Finsupp.sub_apply, Finsupp.add_apply, hsumQ]
    rw [Finsupp.add_apply] at hBQ
    by_cases hQI : ∃ i ∈ I, E.lift i = Q
    · obtain ⟨i, hiI, rfl⟩ := hQI
      have hsum1 : ∑ x ∈ I, (if E.lift x = E.lift i then (1:ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
        · intro b _ hb; rw [if_neg]; intro h; exact hb (lift_injective E hP h)
        · intro h; exact absurd hiI h
      have hne : E.liftInf ≠ E.lift i := Ne.symm (lift_ne_liftInf E hP i)
      rw [hsum1, divG_apply_ne m hne, hHD i, show (0:ℤ) + 0 - 1 = -1 by norm_num,
        le_exp_neg_one_iff]
      have hBcoef : ∀ j, B.coeff j ∈ (E.lift i).toValuationSubring := fun j =>
        mem_of_LSpace_zero (hBL j) _ (by rw [Finsupp.add_apply, divG_apply_ne m hne, hHD i,
          add_zero])
      have hAcoef : ∀ j, A.coeff j ∈ (E.lift i).toValuationSubring := fun j =>
        mem_of_LSpace_zero (hAL j) _ (hHD i)
      have hbmem := eval_mem (E.lift i) B hBcoef c
      have hamem := eval_mem (E.lift i) A hAcoef c
      have hfmem := algebraMap_mem_of_ne E hf (E.lift i) (lift_ne_liftInf E hP i)
      have hgmem := sub_mem hbmem (mul_mem hamem hfmem)
      apply (mem_maxIdeal_iff (E.lift i) ⟨_, hgmem⟩).mp
      rw [← IsLocalRing.residue_eq_zero_iff]
      have hsplit : (⟨_, hgmem⟩ : (E.lift i).toValuationSubring) =
          ⟨_, hbmem⟩ - ⟨_, hamem⟩ * ⟨_, hfmem⟩ := rfl
      have hQrat := rational_lift E hP i
      rw [hsplit, map_sub, map_mul, ← eval_evalPolyAt _ hQrat B hBcoef c hbmem,
        ← eval_evalPolyAt _ hQrat A hAcoef c hamem, residue_f E hP i f hfmem]
      have hiAg : (rpoly u i).eval z = (P i).evalAt f := by
        have := hIAg hiI; simpa using this
      rw [← hABz i, hiAg, map_mul]
      ring
    · have hsum0 : ∑ x ∈ I, (if E.lift x = Q then (1:ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx; rw [if_neg]; intro h; exact hQI ⟨x, hx, h⟩
      rw [hsum0, sub_zero]
      by_cases hQinf : Q = E.liftInf
      · subst hQinf
        rw [divG_apply_self, hHG, add_zero] at hBQ ⊢
        rw [hHG, WithZero.exp_zero] at hAQ
        have hfQ : E.liftInf.adicValuation (algebraMap F E.FK f) ≤ WithZero.exp (m : ℤ) := by
          have hp : (restrictPlace E E.liftInf).IsRational := by
            rw [restrict_liftInf]; exact hP.isRational_inf
          rw [adicVal_algebraMap E _ hp, restrict_liftInf]
          have := mem_lSpace_iff.mp hf Pinf
          rwa [divG_apply_self] at this
        refine hgle.trans (max_le hBQ ?_)
        calc E.liftInf.adicValuation (A.eval (algebraMap E.K E.FK c)) *
              E.liftInf.adicValuation (algebraMap F E.FK f) ≤ 1 * WithZero.exp (m : ℤ) :=
              mul_le_mul' hAQ hfQ
          _ = WithZero.exp (m : ℤ) := one_mul _
      · rw [divG_apply_ne m (Ne.symm hQinf), zero_add] at hBQ ⊢
        have hfQ : Q.adicValuation (algebraMap F E.FK f) ≤ 1 :=
          (mem_iff_adicVal_le_one Q _).mp (algebraMap_mem_of_ne E hf Q hQinf)
        refine hgle.trans (max_le hBQ ?_)
        calc Q.adicValuation (A.eval (algebraMap E.K E.FK c)) *
              Q.adicValuation (algebraMap F E.FK f) ≤ WithZero.exp (H Q) * 1 :=
              mul_le_mul' hAQ hfQ
          _ = WithZero.exp (H Q) := mul_one _
  rw [hvan] at hg
  exact sub_eq_zero.mp ((Submodule.mem_bot _).mp hg)

theorem root_of_err (E : ConstExt P Pinf) {m e : ℕ} (hP : OnePointData P Pinf m)
    (H : Divisor E.K E.FK)
    (hHD : ∀ i, H (E.lift i) = 0) (hHG : H E.liftInf = 0) (hHvan : HasVanishing E m H e)
    {ℓ : ℕ} (u : Fin (ℓ + 1) → Fin n → Fq)
    (A B : Polynomial E.FK) (hAL : ∀ j, A.coeff j ∈ LSpace H)
    (hBL : ∀ j, B.coeff j ∈ LSpace (divG E.liftInf m + H))
    (hAB : ∀ i, evalPolyAt (E.lift i) A * (rpoly u i).map (algebraMap Fq E.K) =
      evalPolyAt (E.lift i) B)
    (z : Fq) (f : F) (hf : f ∈ LSpace (divG Pinf m))
    (hd : hammingDist (curve u z) (BeatingGV42.evalVec P f) ≤ e)
    (i : Fin n) (hi : (rpoly u i).eval z ≠ (P i).evalAt f) :
    (evalPolyAt (E.lift i) A).eval (algebraMap Fq E.K z) = 0 := by
  have hkey := key E hP H hHD hHG hHvan u A B hAL hBL hAB z f hf hd
  rw [IsScalarTower.algebraMap_apply Fq E.K E.FK z] at hkey
  have hne : E.liftInf ≠ E.lift i := Ne.symm (lift_ne_liftInf E hP i)
  have hQrat := rational_lift E hP i
  have hBcoef : ∀ j, B.coeff j ∈ (E.lift i).toValuationSubring := fun j =>
    mem_of_LSpace_zero (hBL j) _ (by rw [Finsupp.add_apply, divG_apply_ne m hne, hHD i,
      add_zero])
  have hAcoef : ∀ j, A.coeff j ∈ (E.lift i).toValuationSubring := fun j =>
    mem_of_LSpace_zero (hAL j) _ (hHD i)
  have hbmem := eval_mem (E.lift i) B hBcoef (algebraMap Fq E.K z)
  have hamem := eval_mem (E.lift i) A hAcoef (algebraMap Fq E.K z)
  have hfmem := algebraMap_mem_of_ne E hf (E.lift i) (lift_ne_liftInf E hP i)
  have hres : IsLocalRing.residue _ (⟨_, hbmem⟩ : (E.lift i).toValuationSubring) =
      IsLocalRing.residue _ ((⟨_, hamem⟩ : (E.lift i).toValuationSubring) * ⟨_, hfmem⟩) := by
    congr 1; exact Subtype.ext hkey
  rw [map_mul, ← eval_evalPolyAt _ hQrat B hBcoef _ hbmem,
    ← eval_evalPolyAt _ hQrat A hAcoef _ hamem, residue_f E hP i f hfmem, ← map_mul] at hres
  have hres' := (algebraMap E.K (E.lift i).ResidueField).injective hres
  have hABi := congrArg (Polynomial.eval (algebraMap Fq E.K z)) (hAB i)
  rw [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hABi
  rw [← hABi] at hres'
  have hdiff : algebraMap Fq E.K ((rpoly u i).eval z) - algebraMap Fq E.K ((P i).evalAt f) ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hi ((algebraMap Fq E.K).injective h)
  have h0 : (evalPolyAt (E.lift i) A).eval (algebraMap Fq E.K z) *
      (algebraMap Fq E.K ((rpoly u i).eval z) - algebraMap Fq E.K ((P i).evalAt f)) = 0 := by
    rw [mul_sub, hres', sub_self]
  exact (mul_eq_zero.mp h0).resolve_right hdiff

theorem card_roots_le {K : Type*} [Field K] [Algebra Fq K] [Fintype Fq] (p : Polynomial K)
    (hp : p ≠ 0) :
    (Finset.univ.filter (fun z : Fq => p.eval (algebraMap Fq K z) = 0)).card ≤ p.natDegree := by
  rw [← Finset.card_image_of_injective _ (algebraMap Fq K).injective]
  apply Polynomial.card_le_degree_of_subset_roots
  intro a ha
  rw [Finset.mem_val, Finset.mem_image] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  rw [Finset.mem_filter] at hz
  rw [Polynomial.mem_roots hp]
  exact hz.2

end main

end P2M_AGP


theorem solution {Fq : Type u} [Field Fq] [Fintype Fq] {F : Type v} [Field F] [Algebra Fq F]
    [IsCurveOver Fq F] [Algebra.EssFiniteType Fq F] (hF : ConstantsAreBase Fq F)
    {n m : ℕ} {P : Fin n → Place Fq F} {Pinf : Place Fq F} (hP : OnePointData P Pinf m)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {e : ℕ} (he : 2 * e < n - m)
    (E : ConstExt P Pinf) (H : Divisor E.K E.FK) (hH0 : 0 ≤ H)
    (hHdeg : Divisor.degree H = (n : ℤ) - m - e + genusFF Fq F - 1)
    (hHD : ∀ i, H (E.lift i) = 0) (hHG : H E.liftInf = 0) (hHvan : HasVanishing E m H e)
    (DZ : ℕ) (hDZ : 1 ≤ DZ) (hDZe : ℓ * e < (n - m - 2 * e) * DZ)
    (u : Fin (ℓ + 1) → Fin n → Fq)
    (A B : Polynomial E.FK) (hA0 : A ≠ 0) (hAL : ∀ j, A.coeff j ∈ LSpace H)
    (hAdeg : A.natDegree ≤ DZ - 1) (hBL : ∀ j, B.coeff j ∈ LSpace (divG E.liftInf m + H))
    (hBdeg : B.natDegree ≤ DZ + ℓ - 1)
    (hAB : ∀ i, evalPolyAt (E.lift i) A * (rpoly u i).map (algebraMap Fq E.K) =
      evalPolyAt (E.lift i) B)
    (fz : Fq → F)
    (hfz : ∀ z ∈ closeSet (agCode P Pinf m) u e, fz z ∈ LSpace (divG Pinf m) ∧
      hammingDist (curve u z) (BeatingGV42.evalVec P (fz z)) ≤ e) :
    ∑ z ∈ closeSet (agCode P Pinf m) u e,
      ((Finset.univ.filter fun i => (rpoly u i).eval z ≠ (P i).evalAt (fz z)) \
        (Finset.univ.filter fun i => evalPolyAt (E.lift i) A = 0)).card ≤ n * (DZ - 1) := by
  set S := closeSet (agCode P Pinf m) u e with hS
  let R : Fin n → Finset Fq := fun i => Finset.univ.filter (fun z =>
    evalPolyAt (E.lift i) A ≠ 0 ∧ (evalPolyAt (E.lift i) A).eval (algebraMap Fq E.K z) = 0)
  have hsub : ∀ z ∈ S, ((Finset.univ.filter fun i => (rpoly u i).eval z ≠ (P i).evalAt (fz z)) \
        (Finset.univ.filter fun i => evalPolyAt (E.lift i) A = 0)) ⊆
        Finset.univ.filter (fun i => z ∈ R i) := by
    intro z hz i hi
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [R, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h => hi.2 ⟨Finset.mem_univ _, h⟩,
      P2M_AGP.root_of_err E hP H hHD hHG hHvan u A B hAL hBL hAB z (fz z) (hfz z hz).1
        (hfz z hz).2 i hi.1.2⟩
  have hRcard : ∀ i, (R i).card ≤ DZ - 1 := by
    intro i
    by_cases h0 : evalPolyAt (E.lift i) A = 0
    · have : R i = ∅ := by
        ext z; simp [R, h0]
      rw [this, Finset.card_empty]; exact Nat.zero_le _
    · have h1 : R i = Finset.univ.filter
          (fun z : Fq => (evalPolyAt (E.lift i) A).eval (algebraMap Fq E.K z) = 0) := by
        ext z; simp [R, h0]
      rw [h1]
      exact (P2M_AGP.card_roots_le _ h0).trans
        ((P2M_AGP.natDegree_evalPolyAt_le _ A).trans hAdeg)
  calc ∑ z ∈ S, (((Finset.univ.filter fun i => (rpoly u i).eval z ≠ (P i).evalAt (fz z)) \
        (Finset.univ.filter fun i => evalPolyAt (E.lift i) A = 0)).card)
      ≤ ∑ z ∈ S, (Finset.univ.filter (fun i => z ∈ R i)).card :=
        Finset.sum_le_sum (fun z hz => Finset.card_le_card (hsub z hz))
    _ ≤ ∑ z : Fq, (Finset.univ.filter (fun i => z ∈ R i)).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = ∑ i : Fin n, (R i).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.card_eq_sum_ite (Finset.subset_univ _)).symm
    _ ≤ ∑ i : Fin n, (DZ - 1) := Finset.sum_le_sum (fun i _ => hRcard i)
    _ = n * (DZ - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

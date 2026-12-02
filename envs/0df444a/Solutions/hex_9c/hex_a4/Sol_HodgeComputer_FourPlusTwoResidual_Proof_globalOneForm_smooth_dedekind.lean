-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_smooth_dedekind
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:57:37.165331+00:00
-- url     : https://prove2.me/submissions/998439d8-80c7-4918-bea2-83aadc0fad2a

import Definitions.hex_61.hex_0f.Def_HodgeComputerFPT_GlobalOneForm_Part3
import Mathlib.RingTheory.Etale.Kaehler

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section SmoothDedekindProof

private lemma polynomial_derivative_ne_zero_of_charZero {K : Type*} [Field K] [CharZero K]
    {P : Polynomial K} (hpos : 0 < P.natDegree) : P.derivative ≠ 0 := by
  intro h0
  have hc := congrArg (fun q : Polynomial K => q.coeff (P.natDegree - 1)) h0
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_add_one,
    Nat.sub_add_cancel hpos, Polynomial.coeff_natDegree] at hc
  have hne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun hP0 => by
    rw [hP0, Polynomial.natDegree_zero] at hpos; exact Nat.not_lt_zero 0 hpos
  have hn : ((P.natDegree : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  exact mul_ne_zero hne hn hc

private lemma kaehlerMap_comp_apply {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower K A B] [IsScalarTower K B C] [IsScalarTower K A C] [IsScalarTower A B C]
    (ω : KaehlerDifferential K A) :
    KaehlerDifferential.map K K B C (KaehlerDifferential.map K K A B ω) =
      KaehlerDifferential.map K K A C ω := by
  have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, map_add, map_add, hx, hy])
    (fun a x _ hx => by
      rw [map_smul, ← algebraMap_smul B a, map_smul, map_smul, hx,
        ← algebraMap_smul C, ← algebraMap_smul C, ← IsScalarTower.algebraMap_apply A B C]
      simp only [algebraMap_smul]) hmem
  rintro _ ⟨a, rfl⟩
  rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply A B C]

private lemma isField_of_finiteDimensional_isDomain {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [FiniteDimensional K A] : IsField A := by
  refine
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => ?_ }
  let L : A →ₗ[K] A := LinearMap.mulLeft K a
  have hL_inj : Function.Injective L := fun x y hxy => mul_left_cancel₀ ha hxy
  have hL_surj : Function.Surjective L := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.ker_eq_bot.mpr hL_inj, finrank_bot, add_zero] at hrk
    have htop : LinearMap.range L = ⊤ := Submodule.eq_top_of_finrank_eq hrk
    exact LinearMap.range_eq_top.mp htop
  obtain ⟨b, hb⟩ := hL_surj 1
  exact ⟨b, hb⟩

private lemma isFractionRing_atPrime {O L : Type*} [CommRing O] [IsDomain O]
    [Field L] [Algebra O L] [IsFractionRing O L]
    (v : Ideal O) [v.IsPrime]
    [Algebra (Localization.AtPrime v) L] [IsScalarTower O (Localization.AtPrime v) L] :
    IsFractionRing (Localization.AtPrime v) L := by
  let Ov := Localization.AtPrime v
  have : IsDomain Ov := IsLocalization.isDomain_of_le_nonZeroDivisors Ov v.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap Ov L) := by
    intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective v.primeCompl x
    obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective v.primeCompl y
    have heq1 : algebraMap Ov L (IsLocalization.mk' Ov a₁ s₁) * algebraMap O L s₁.1 = algebraMap O L a₁ := by
      rw [IsScalarTower.algebraMap_apply O Ov L, ← map_mul, IsLocalization.mk'_spec Ov a₁ s₁]
      exact (IsScalarTower.algebraMap_apply O Ov L a₁).symm
    have heq2 : algebraMap Ov L (IsLocalization.mk' Ov a₂ s₂) * algebraMap O L s₂.1 = algebraMap O L a₂ := by
      rw [IsScalarTower.algebraMap_apply O Ov L, ← map_mul, IsLocalization.mk'_spec Ov a₂ s₂]
      exact (IsScalarTower.algebraMap_apply O Ov L a₂).symm
    have hcross : algebraMap O L (s₂.1 * a₁) = algebraMap O L (s₁.1 * a₂) := by
      rw [map_mul, map_mul, ← heq1, ← heq2, hxy]; ring
    have hOeq : s₂.1 * a₁ = s₁.1 * a₂ := IsFractionRing.injective O L hcross
    exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap O Ov) hOeq)
  refine
    { map_units := fun s =>
        isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero s.2 (hinj (by rw [map_zero]; exact h0)))
      surj := fun x => by
        obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors O) x
        refine ⟨⟨algebraMap O Ov a, ⟨algebraMap O Ov b.1,
          mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero b.2
            (IsLocalization.injective Ov v.primeCompl_le_nonZeroDivisors (by rw [map_zero]; exact h0))⟩⟩, ?_⟩
        rwa [← IsScalarTower.algebraMap_apply O Ov L, ← IsScalarTower.algebraMap_apply O Ov L]
      exists_of_eq := fun {a b} hab =>
        ⟨⟨1, one_mem _⟩, by rw [one_mul, one_mul]; exact hinj hab⟩ }

/-- For ANY localization `B` of `A` at `M` (over a base ring `K`), `Ω¹_{B/K}` is the localization
of `Ω¹_{A/K}` at `M` via `KaehlerDifferential.map K K A B`. -/
theorem isLocalizedModule_kaehler {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (M : Submonoid A) [IsLocalization M B] :
    IsLocalizedModule M ((KaehlerDifferential.map K K A B).restrictScalars A) := by
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  refine (isLocalizedModule_iff_isBaseChange M B
    ((KaehlerDifferential.map K K A B).restrictScalars A)).mpr ?_
  change Function.Bijective _
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B
  convert e.bijective using 1
  apply funext; intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b ω =>
    change b • KaehlerDifferential.map K K A B ω = KaehlerDifferential.mapBaseChange K A B (b ⊗ₜ[A] ω)
    exact (KaehlerDifferential.mapBaseChange_tmul K A B b ω).symm
  | add x y hx hy =>
    change _ = e (x + y)
    rw [map_add, map_add, hx, hy]

/-- **Nakayama + Primitive Element Theorem for Smooth DVR Kähler Differentials:**
Over ANY char-0 field `K`, for ANY DVR `D` essentially of finite type over `K` whose residue field
`κ = D / m` is finite-dimensional over `K`, and whose fraction field `L = Frac(D)` satisfies
`Nontrivial (KaehlerDifferential K L)`:
1. For EVERY uniformizer `ϖ : D` (`Irreducible ϖ`), `{D ϖ}` is a FREE `D`-basis of `Ω¹_{D/K}`!
2. Hence `Module.Basis (Fin 1) D (KaehlerDifferential K D)` and `Module.Free D (KaehlerDifferential K D)`! -/
theorem kaehler_dvr_basis_of_uniformizer
    {K D L : Type*} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    {ϖ : D} (hϖ : Irreducible ϖ) :
    LinearIndependent D (fun _ : Fin 1 => KaehlerDifferential.D K D ϖ) ∧
      Submodule.span D (Set.range fun _ : Fin 1 => KaehlerDifferential.D K D ϖ) = ⊤ := by
  let κ := IsLocalRing.ResidueField D
  let res : D →+* κ := IsLocalRing.residue D
  have hm_eq : IsLocalRing.maximalIdeal D = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  -- Step 1: Primitive element `αbar ∈ κ` over char-0 `K`, lifted to `α ∈ D`:
  have : Algebra.IsAlgebraic K κ := Algebra.IsAlgebraic.of_finite K κ
  have : Algebra.IsSeparable K κ := inferInstance
  obtain ⟨αbar, hαbar⟩ := Field.exists_primitive_element K κ
  obtain ⟨α, hα⟩ := IsLocalRing.residue_surjective αbar
  have hcomp : ∀ Q : Polynomial K, res (Polynomial.aeval α Q) = Polynomial.aeval αbar Q := fun Q => by
    have h1 := (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K D κ) α Q).symm
    have h2 : (IsScalarTower.toAlgHom K D κ : D → κ) = res := by
      funext x
      exact congrArg (fun f : D →+* κ => f x) (IsLocalRing.ResidueField.algebraMap_eq D)
    rw [h2, hα] at h1
    exact h1
  let P : Polynomial K := minpoly K αbar
  have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral αbar)
  have hP_deriv_ne : Polynomial.aeval αbar P.derivative ≠ 0 := by
    have hnd : P.derivative ≠ 0 := polynomial_derivative_ne_zero_of_charZero hP_pos
    have hlt : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt hP_pos.ne'
    intro h0
    have hdvd : P ∣ P.derivative := minpoly.dvd K αbar h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnd
    omega
  -- `P(α) ∈ m = (ϖ)`, while `P'(α) ∈ Dˣ`:
  have hPα_mem : Polynomial.aeval α P ∈ IsLocalRing.maximalIdeal D := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    change res (Polynomial.aeval α P) = 0
    rw [hcomp]
    exact minpoly.aeval K αbar
  have hP'α_unit : IsUnit (Polynomial.aeval α P.derivative) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    change res (Polynomial.aeval α P.derivative) ≠ 0
    rw [hcomp]
    exact hP_deriv_ne
  -- Write `P(α) = ϖ * z` and apply `D`: `P'(α) • D α = ϖ • D z + z • D ϖ`:
  let N : Submodule D (KaehlerDifferential K D) :=
    Submodule.span D (Set.range fun _ : Fin 1 => KaehlerDifferential.D K D ϖ)
  let I : Ideal D := IsLocalRing.maximalIdeal D
  have hϖI : ϖ ∈ I := by
    change ϖ ∈ IsLocalRing.maximalIdeal D
    rw [hm_eq]; exact Ideal.mem_span_singleton_self ϖ
  have hDϖ_mem : KaehlerDifferential.D K D ϖ ∈ N := Submodule.subset_span ⟨0, rfl⟩
  have hDα_mem : KaehlerDifferential.D K D α ∈ N ⊔ I • (⊤ : Submodule D (KaehlerDifferential K D)) := by
    rw [hm_eq, Ideal.mem_span_singleton] at hPα_mem
    obtain ⟨z, hz⟩ := hPα_mem
    have hD := congrArg (KaehlerDifferential.D K D) hz
    rw [(KaehlerDifferential.D K D).map_aeval, Derivation.leibniz] at hD
    obtain ⟨u, hu⟩ := hP'α_unit
    have hmul : KaehlerDifferential.D K D α =
        (u⁻¹ : Dˣ).1 • (ϖ • KaehlerDifferential.D K D z + z • KaehlerDifferential.D K D ϖ) := by
      rw [← hD, ← hu, smul_smul, Units.inv_mul, one_smul]
    rw [hmul]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_right (Submodule.smul_mem_smul hϖI Submodule.mem_top)
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ hDϖ_mem)
  -- Step 2: Every `x : D` writes as `Q(α) + ϖ * y`, so `D x ∈ N ⊔ I • ⊤`:
  have hAdjoin_eq_top : Algebra.adjoin K ({αbar} : Set κ) = ⊤ := by
    have hsub_field : IsField (Algebra.adjoin K ({αbar} : Set κ)) :=
      isField_of_finiteDimensional_isDomain (K := K) (A := Algebra.adjoin K ({αbar} : Set κ))
    let E : IntermediateField K κ :=
      { Algebra.adjoin K ({αbar} : Set κ) with
        inv_mem' := fun x hx => by
          by_cases hx0 : x = 0
          · rw [hx0, inv_zero]; exact Subalgebra.zero_mem _
          · have hne : (⟨x, hx⟩ : Algebra.adjoin K ({αbar} : Set κ)) ≠ 0 :=
              fun h => hx0 (congrArg Subtype.val h)
            obtain ⟨⟨y, hy⟩, hxy⟩ := hsub_field.mul_inv_cancel hne
            have hxy' : x * y = 1 := congrArg Subtype.val hxy
            have hy_eq : x⁻¹ = y := inv_eq_of_mul_eq_one_right hxy'
            rwa [hy_eq] }
    have hle : K⟮αbar⟯ ≤ E := IntermediateField.adjoin_le_iff.mpr (by
      intro y hy
      exact Algebra.subset_adjoin hy)
    rw [eq_top_iff]; intro y _
    have hy1 : y ∈ K⟮αbar⟯ := by rw [hαbar]; trivial
    exact hle hy1
  have hDx_mem : ∀ x : D,
      KaehlerDifferential.D K D x ∈ N ⊔ I • (⊤ : Submodule D (KaehlerDifferential K D)) := by
    intro x
    have hrx' : res x ∈ Algebra.adjoin K ({αbar} : Set κ) := by rw [hAdjoin_eq_top]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hrx'
    obtain ⟨Q, hQ⟩ := hrx'
    change Polynomial.aeval αbar Q = res x at hQ
    have hdiff_mem : x - Polynomial.aeval α Q ∈ IsLocalRing.maximalIdeal D := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
      change res x - res (Polynomial.aeval α Q) = 0
      rw [hcomp, hQ, sub_self]
    rw [hm_eq, Ideal.mem_span_singleton] at hdiff_mem
    obtain ⟨y, hy⟩ := hdiff_mem
    have hx_eq : x = Polynomial.aeval α Q + ϖ * y := eq_add_of_sub_eq' hy
    rw [hx_eq, map_add, (KaehlerDifferential.D K D).map_aeval, Derivation.leibniz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ hDα_mem) (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_right (Submodule.smul_mem_smul hϖI Submodule.mem_top)
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ hDϖ_mem)
  -- Step 3: Nakayama's Lemma (`Submodule.le_of_le_smul_of_le_jacobson`) gives `N = ⊤`!
  have htop_le : (⊤ : Submodule D (KaehlerDifferential K D)) ≤
      N ⊔ I • (⊤ : Submodule D (KaehlerDifferential K D)) := by
    conv_lhs => rw [← KaehlerDifferential.span_range_derivation]
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact hDx_mem x
  have hfg : (⊤ : Submodule D (KaehlerDifferential K D)).FG := Module.Finite.fg_top
  have hIJ : I ≤ Ideal.jacobson (⊥ : Ideal D) := IsLocalRing.maximalIdeal_le_jacobson ⊥
  have hN_top : N = ⊤ := top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot hfg hIJ htop_le)
  -- Step 4: Linear independence of `D ϖ` via non-triviality of `Ω¹_{L/K}`!
  have hDϖL_ne : KaehlerDifferential.map K K D L (KaehlerDifferential.D K D ϖ) ≠ 0 := by
    intro h0
    have hmap0 : ∀ ω : KaehlerDifferential K D, KaehlerDifferential.map K K D L ω = 0 := by
      intro ω
      have hωN : ω ∈ N := by rw [hN_top]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hωN
      obtain ⟨c, rfl⟩ := hωN
      rw [Fin.sum_univ_one, map_smul, h0, smul_zero]
    have hDL0 : ∀ x : L, KaehlerDifferential.D K L x = 0 := by
      intro x
      obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors D) x
      have hb_ne : algebraMap D L b.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
      have hD := congrArg (KaehlerDifferential.D K L) hx
      rw [Derivation.leibniz] at hD
      have hDa : KaehlerDifferential.D K L (algebraMap D L a) = 0 := by
        have := hmap0 (KaehlerDifferential.D K D a)
        rwa [KaehlerDifferential.map_D] at this
      have hDb : KaehlerDifferential.D K L (algebraMap D L b.1) = 0 := by
        have := hmap0 (KaehlerDifferential.D K D b.1)
        rwa [KaehlerDifferential.map_D] at this
      rw [hDa, hDb, smul_zero, zero_add] at hD
      have hinv := congrArg (fun ω => (algebraMap D L b.1)⁻¹ • ω) hD
      rw [smul_smul, inv_mul_cancel₀ hb_ne, one_smul, smul_zero] at hinv
      exact hinv
    have hsub : Subsingleton (KaehlerDifferential K L) := by
      refine ⟨fun u v => ?_⟩
      have hu : u = 0 := by
        have hmem : u ∈ Submodule.span L (Set.range (KaehlerDifferential.D K L)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero])
          (fun _ _ _ ha => by rw [ha, smul_zero]) hmem
        rintro _ ⟨x, rfl⟩; exact hDL0 x
      have hv : v = 0 := by
        have hmem : v ∈ Submodule.span L (Set.range (KaehlerDifferential.D K L)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero])
          (fun _ _ _ ha => by rw [ha, smul_zero]) hmem
        rintro _ ⟨x, rfl⟩; exact hDL0 x
      rw [hu, hv]
    exact not_subsingleton_iff_nontrivial.mpr hL_nontriv hsub
  have hli : LinearIndependent D (fun _ : Fin 1 => KaehlerDifferential.D K D ϖ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_one] at hc
    have hmap := congrArg (KaehlerDifferential.map K K D L) hc
    rw [map_smul, map_zero] at hmap
    have halg0 : algebraMap D L (c 0) = 0 := by
      by_contra hne
      have h1 := congrArg (fun ω => (algebraMap D L (c 0))⁻¹ • ω) hmap
      rw [← algebraMap_smul L (c 0), smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h1
      exact hDϖL_ne h1
    have hc0 : c 0 = 0 := IsFractionRing.injective D L (by simpa using halg0)
    fin_cases i; exact hc0
  exact ⟨hli, hN_top⟩

/-- Explicit rank-1 `D`-basis of `Ω¹_{D/K}` at any uniformizer `ϖ`. -/
def kaehlerBasisDvr {K D L : Type*} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    {ϖ : D} (hϖ : Irreducible ϖ) :
    Module.Basis (Fin 1) D (KaehlerDifferential K D) :=
  Module.Basis.mk (kaehler_dvr_basis_of_uniformizer hL_nontriv hϖ).1
    (le_of_eq (kaehler_dvr_basis_of_uniformizer hL_nontriv hϖ).2.symm)

lemma kaehlerBasisDvr_zero {K D L : Type*} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    {ϖ : D} (hϖ : Irreducible ϖ) :
    kaehlerBasisDvr hL_nontriv hϖ 0 = KaehlerDifferential.D K D ϖ :=
  Module.Basis.mk_apply _ _ 0

/-- `Module.Free D (KaehlerDifferential K D)` for every smooth DVR `D`. -/
theorem kaehler_free_dvr {K D L : Type*} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra.EssFiniteType K D]
    [FiniteDimensional K (IsLocalRing.ResidueField D)]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L)) :
    Module.Free D (KaehlerDifferential K D) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  exact Module.Free.of_basis (kaehlerBasisDvr hL_nontriv hϖ)

/-- Any domain `O` finite over `K[X]` is of finite type over `K` (`Algebra.FiniteType K O`). -/
theorem finiteType_of_finite_over_poly {K O : Type*} [Field K] [CommRing O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O] :
    Algebra.FiniteType K O := by
  have : Algebra.FiniteType (Polynomial K) O := by
    obtain ⟨s, hs⟩ := ‹Module.Finite (Polynomial K) O›
    refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
    have hx : x ∈ Submodule.span (Polynomial K) (s : Set O) := by rw [hs]; trivial
    refine Submodule.span_induction (fun y hy => Algebra.subset_adjoin hy)
      (Subalgebra.zero_mem _) (fun a b _ _ ha hb => Subalgebra.add_mem _ ha hb)
      (fun r a _ ha => by
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) ha) hx
  exact Algebra.FiniteType.trans (S := Polynomial K) inferInstance inferInstance

/-- For any domain `O` finite over `K[X]` and ANY nonzero prime ideal `v : Ideal O`, the residue
field `IsLocalRing.ResidueField (Localization.AtPrime v)` is finite-dimensional over `K`! -/
theorem finiteDimensional_residueField_atPrime_of_finite_over_poly
    {K O : Type*} [Field K] [CommRing O] [IsDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O]
    (v : Ideal O) [hv : v.IsPrime] (hv_ne : v ≠ ⊥) :
    FiniteDimensional K (IsLocalRing.ResidueField (Localization.AtPrime v)) := by
  classical
  -- Step 1: `p := v ∩ K[X]` is a nonzero ideal of the PID `K[X]`:
  let p : Ideal (Polynomial K) := v.comap (algebraMap (Polynomial K) O)
  have hp_ne : p ≠ ⊥ := by
    obtain ⟨a, ha_v, ha0⟩ : ∃ a ∈ v, a ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hv_ne
    have hint : IsIntegral (Polynomial K) a := Algebra.IsIntegral.isIntegral a
    have hex : ∃ n : ℕ, ∃ f : Polynomial (Polynomial K), f ≠ 0 ∧ f.natDegree = n ∧ Polynomial.aeval a f = 0 :=
      ⟨hint.choose.natDegree, hint.choose, hint.choose_spec.1.ne_zero, rfl, hint.choose_spec.2⟩
    let n₀ := Nat.find hex
    obtain ⟨f, hf0, hfn, hfa⟩ := Nat.find_spec hex
    have hcoeff0 : f.coeff 0 ≠ 0 := by
      intro hc0
      have hdvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr hc0
      obtain ⟨g, rfl⟩ := hdvd
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hf0
      have hga : Polynomial.aeval a g = 0 := by
        rw [map_mul, Polynomial.aeval_X] at hfa
        exact (mul_eq_zero.mp hfa).resolve_left ha0
      have hlt : g.natDegree < n₀ := by
        dsimp only [n₀]
        rw [← hfn, Polynomial.natDegree_X_mul hg0]; omega
      exact Nat.find_min hex hlt ⟨g, hg0, rfl, hga⟩
    have hc0_mem : f.coeff 0 ∈ p := by
      change algebraMap (Polynomial K) O (f.coeff 0) ∈ v
      have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
        ext k
        cases k with
        | zero => simp
        | succ k => simp [Polynomial.coeff_X_mul]
      have hev := congrArg (Polynomial.aeval a) hsplit
      rw [hfa, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at hev
      have hneg : algebraMap (Polynomial K) O (f.coeff 0) = -(a * Polynomial.aeval a f.divX) :=
        eq_neg_of_add_eq_zero_left hev.symm
      rw [hneg]
      exact v.neg_mem (v.mul_mem_right _ ha_v)
    intro hpbot
    rw [hpbot, Ideal.mem_bot] at hc0_mem
    exact hcoeff0 hc0_mem
  -- Step 2: `K[X] / p` is finite-dimensional over `K` (spanned by `{X^k | k < deg q}` for `p = (q)`):
  obtain ⟨q, hq_span⟩ := IsPrincipalIdealRing.principal p
  have hq0 : q ≠ 0 := fun h0 => hp_ne (by rw [hq_span, h0]; simp)
  have hfin_poly : FiniteDimensional K (Polynomial K ⧸ p) := by
    let π : Polynomial K →ₐ[K] Polynomial K ⧸ p := Ideal.Quotient.mkₐ K p
    let S : Submodule K (Polynomial K ⧸ p) :=
      Submodule.span K ((fun k : ℕ => π (Polynomial.X ^ k)) '' ↑(Finset.range q.natDegree))
    have hS_top : S = ⊤ := by
      rw [eq_top_iff]; intro x _
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change π g ∈ S
      let qm := q * Polynomial.C q.leadingCoeff⁻¹
      have hqm_mon : qm.Monic := Polynomial.monic_mul_leadingCoeff_inv hq0
      have hqm_deg : qm.natDegree = q.natDegree := by
        rw [show qm = Polynomial.C q.leadingCoeff⁻¹ * q by dsimp only [qm]; ring,
          Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0))]
      have hqm_mem : qm ∈ p := by
        rw [hq_span]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self q)
      have hred : π g = π (g %ₘ qm) := by
        apply Ideal.Quotient.eq.mpr
        have hdiv := Polynomial.modByMonic_add_div g qm
        have hsub : g - g %ₘ qm = qm * (g /ₘ qm) := eq_sub_of_add_eq' hdiv |>.symm
        rw [hsub]; exact p.mul_mem_right _ hqm_mem
      rw [hred]
      let r := g %ₘ qm
      have hr_supp : r.support ⊆ Finset.range q.natDegree := by
        intro k hk
        rw [Finset.mem_range]
        have hr0 : r ≠ 0 := fun h0 => by simp [h0] at hk
        have hle : (k : WithBot ℕ) ≤ r.degree := Polynomial.le_degree_of_mem_supp k hk
        have hlt : r.degree < qm.degree := Polynomial.degree_modByMonic_lt g hqm_mon
        rw [Polynomial.degree_eq_natDegree hqm_mon.ne_zero, hqm_deg] at hlt
        exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt hle hlt)
      have hr_eq : r = ∑ k ∈ r.support, Polynomial.C (r.coeff k) * Polynomial.X ^ k :=
        Polynomial.as_sum_support_C_mul_X_pow r
      change π r ∈ S
      rw [hr_eq, map_sum]
      refine S.sum_mem fun k hk => ?_
      rw [← Polynomial.smul_eq_C_mul, map_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨k, hr_supp hk, rfl⟩)
    exact Module.Finite.of_fg_top (hS_top ▸
      ⟨(Finset.range q.natDegree).image (fun k => π (Polynomial.X ^ k)), by rw [Finset.coe_image]⟩)
  -- Step 3: `O / v` is finite over `K[X] / p` hence finite over `K`, and `O / v ↠ ResidueField O_v`!
  have hfin_Ov : FiniteDimensional K (O ⧸ v) := by
    have : Module.Finite (Polynomial K) (O ⧸ v) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ (Polynomial K) v).toLinearMap
        Ideal.Quotient.mk_surjective
    let f : Polynomial K ⧸ p →+* O ⧸ v := Ideal.Quotient.lift p ((Ideal.Quotient.mk v).comp (algebraMap (Polynomial K) O))
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    let : Algebra (Polynomial K ⧸ p) (O ⧸ v) := f.toAlgebra
    have : IsScalarTower K (Polynomial K ⧸ p) (O ⧸ v) :=
      ⟨fun c x y => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        change f (Ideal.Quotient.mk p (c • g)) * Ideal.Quotient.mk v z =
          c • (f (Ideal.Quotient.mk p g) * Ideal.Quotient.mk v z)
        rw [Polynomial.smul_eq_C_mul]
        change Ideal.Quotient.mk v (algebraMap (Polynomial K) O (Polynomial.C c * g)) * Ideal.Quotient.mk v z =
          Ideal.Quotient.mk v (c • (algebraMap (Polynomial K) O g * z))
        rw [map_mul, ← map_mul (Ideal.Quotient.mk v), Algebra.smul_def, mul_assoc,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) O c]⟩
    have : Module.Finite (Polynomial K ⧸ p) (O ⧸ v) := by
      obtain ⟨s, hs⟩ := ‹Module.Finite (Polynomial K) (O ⧸ v)›
      refine ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
      have hx : x ∈ Submodule.span (Polynomial K) (s : Set (O ⧸ v)) := by rw [hs]; trivial
      refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun a b _ _ ha hb => Submodule.add_mem _ ha hb) (fun r a _ ha => ?_) hx
      have hsmul : r • a = (Ideal.Quotient.mk p r) • a := by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hsmul]; exact Submodule.smul_mem _ _ ha
    exact Module.Finite.trans (Polynomial K ⧸ p) (O ⧸ v)
  have hfield_Ov : IsField (O ⧸ v) := by
    have : IsDomain (O ⧸ v) := Ideal.Quotient.isDomain v
    exact isField_of_finiteDimensional_isDomain (K := K) (A := O ⧸ v)
  have : v.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient v).mpr hfield_Ov
  let φ : (O ⧸ v) →ₐ[K] IsLocalRing.ResidueField (Localization.AtPrime v) :=
    Ideal.Quotient.liftₐ v (IsScalarTower.toAlgHom K O (IsLocalRing.ResidueField (Localization.AtPrime v)))
      (fun a ha => by
        change IsLocalRing.residue (Localization.AtPrime v) (algebraMap O (Localization.AtPrime v) a) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime v) v a).mpr ha)
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj v.primeCompl z
    have hs_ne : Ideal.Quotient.mk v s.1 ≠ 0 :=
      fun h0 => s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨u, hu⟩ := hfield_Ov.mul_inv_cancel hs_ne
    refine ⟨Ideal.Quotient.mk v a * u, ?_⟩
    have hres_alg : ∀ r : O,
        IsLocalRing.residue (Localization.AtPrime v) (algebraMap O (Localization.AtPrime v) r) =
          φ (Ideal.Quotient.mk v r) := fun r => by
      change IsLocalRing.residue (Localization.AtPrime v) (algebraMap O (Localization.AtPrime v) r) =
        algebraMap O (IsLocalRing.ResidueField (Localization.AtPrime v)) r
      rw [IsScalarTower.algebraMap_apply O (Localization.AtPrime v)
        (IsLocalRing.ResidueField (Localization.AtPrime v)),
        IsLocalRing.ResidueField.algebraMap_eq (Localization.AtPrime v)]
    have hmul : φ (Ideal.Quotient.mk v s.1) * IsLocalRing.residue _ z = φ (Ideal.Quotient.mk v a) := by
      have h1 := congrArg (IsLocalRing.residue (Localization.AtPrime v)) hz
      rw [map_mul, mul_comm, hres_alg, hres_alg] at h1
      exact h1
    have hφs_ne : φ (Ideal.Quotient.mk v s.1) ≠ 0 := by
      rw [← hres_alg, ne_eq, IsLocalRing.residue_eq_zero_iff]
      intro hmem
      exact s.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime v) v s.1).mp hmem)
    apply mul_left_cancel₀ hφs_ne
    rw [hmul, map_mul, ← mul_assoc, mul_comm (φ (Ideal.Quotient.mk v s.1)), mul_assoc, ← map_mul,
      hu, map_one, mul_one]
  exact Module.Finite.of_surjective φ.toLinearMap hφ_surj

/-- **Torsion-Freeness (`kaehler_map_injective_of_local_free`):**
If a domain `O` over `K` (with fraction field `L`) has `Module.Free O_v Ω¹_{O_v/K}` at EVERY
maximal ideal `v` of `O`, then `KaehlerDifferential.map K K O L : Ω¹_{O/K} → Ω¹_{L/K}` is INJECTIVE! -/
theorem kaehler_map_injective_of_local_free {K O L : Type*} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (hfree : ∀ (v : Ideal O) [v.IsMaximal],
      Module.Free (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v))) :
    Function.Injective (KaehlerDifferential.map K K O L) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  let ann : Ideal O :=
    { carrier := {s : O | s • ω = 0}
      add_mem' := fun {a b} ha hb => by change (a + b) • ω = 0; rw [add_smul, ha, hb, add_zero]
      zero_mem' := zero_smul O ω
      smul_mem' := fun c {x} hx => by change (c * x) • ω = 0; rw [mul_smul, hx, smul_zero] }
  by_contra hω_ne
  have hann_ne : ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : O) ∈ ann := by rw [htop]; trivial
    exact hω_ne (by simpa [ann] using h1)
  obtain ⟨v, hv_max, hann_le⟩ := Ideal.exists_le_maximal ann hann_ne
  let _ : v.IsMaximal := hv_max
  let Ov := Localization.AtPrime v
  have : IsDomain Ov := IsLocalization.isDomain_of_le_nonZeroDivisors Ov v.primeCompl_le_nonZeroDivisors
  let : Algebra Ov L := (IsLocalization.lift (M := v.primeCompl) (g := algebraMap O L)
    (fun s => (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (v.primeCompl_le_nonZeroDivisors s.2)).isUnit)).toAlgebra
  have : IsScalarTower O Ov L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq _ a).symm
  have : IsScalarTower K Ov L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K O L, IsScalarTower.algebraMap_apply K O Ov,
      ← IsScalarTower.algebraMap_apply O Ov L]
  have : IsFractionRing Ov L := isFractionRing_atPrime v
  have : Module.Free Ov (KaehlerDifferential K Ov) := hfree v
  have hmap_Ov_inj : Function.Injective (KaehlerDifferential.map K K Ov L) := by
    have : IsLocalizedModule (nonZeroDivisors Ov) ((KaehlerDifferential.map K K Ov L).restrictScalars Ov) :=
      isLocalizedModule_kaehler (nonZeroDivisors Ov)
    rw [injective_iff_map_eq_zero]
    intro η hη
    obtain ⟨⟨s, hs⟩, hsη⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors Ov)
      ((KaehlerDifferential.map K K Ov L).restrictScalars Ov)).mp hη
    rw [Submonoid.smul_def] at hsη
    let b := Module.Free.chooseBasis Ov (KaehlerDifferential K Ov)
    apply b.repr.injective
    ext i
    have hci := congrArg (fun x => b.repr x i) hsη
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hci
    rw [map_zero, Finsupp.zero_apply]
    exact (mul_eq_zero.mp hci).resolve_left (nonZeroDivisors.ne_zero hs)
  have hω_Ov : KaehlerDifferential.map K K O Ov ω = 0 := by
    apply hmap_Ov_inj
    rw [map_zero, kaehlerMap_comp_apply]
    exact hω
  have : IsLocalizedModule v.primeCompl ((KaehlerDifferential.map K K O Ov).restrictScalars O) :=
    isLocalizedModule_kaehler v.primeCompl
  obtain ⟨⟨s, hs⟩, hsω⟩ := (IsLocalizedModule.eq_zero_iff v.primeCompl
    ((KaehlerDifferential.map K K O Ov).restrictScalars O)).mp hω_Ov
  exact hs (hann_le hsω)

/-- **4-Line Dedekind Gluing (`exists_mem_kaehler_of_local_regular`):**
If `η_L ∈ Ω¹_{L/K}` lifts to `Ω¹_{O_v/K}` for EVERY maximal ideal `v` of `O`, then `η_L` lifts
globally to `Ω¹_{O/K}`! -/
theorem exists_mem_kaehler_of_local_regular {K O L : Type*} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (ηL : KaehlerDifferential K L)
    (hloc : ∀ (v : Ideal O) [v.IsMaximal],
      ∃ (s : O), s ∉ v ∧ ∃ (ω : KaehlerDifferential K O),
        KaehlerDifferential.map K K O L ω = (algebraMap O L s) • ηL) :
    ∃ (η : KaehlerDifferential K O), KaehlerDifferential.map K K O L η = ηL := by
  let J : Ideal O :=
    { carrier := {s : O | ∃ ω : KaehlerDifferential K O,
        KaehlerDifferential.map K K O L ω = (algebraMap O L s) • ηL}
      add_mem' := fun {a b} ⟨ωa, ha⟩ ⟨ωb, hb⟩ =>
        ⟨ωa + ωb, by rw [map_add, ha, hb, map_add, add_smul]⟩
      zero_mem' := ⟨0, by rw [map_zero, map_zero, zero_smul]⟩
      smul_mem' := fun c {x} ⟨ωx, hx⟩ =>
        ⟨c • ωx, by rw [smul_eq_mul, map_mul, map_smul, hx, ← algebraMap_smul L c, smul_smul]⟩ }
  have hJ_top : J = ⊤ := by
    by_contra hne
    obtain ⟨v, hv_max, hJv⟩ := Ideal.exists_le_maximal J hne
    let : v.IsMaximal := hv_max
    obtain ⟨s, hsv, ω, hω⟩ := hloc v
    exact hsv (hJv ⟨ω, hω⟩)
  have h1 : (1 : O) ∈ J := by rw [hJ_top]; trivial
  obtain ⟨η, hη⟩ := h1
  exact ⟨η, by simpa using hη⟩

/-- **20-Line Char-0 DVR Pole-Order Contradiction (`mem_domain_of_dvr_regular_exact`):**
If `O` is a Dedekind domain finite over `K[X]` (`CharZero K`, fraction field `L` with
`Nontrivial Ω¹_{L/K}`) and `f ∈ L` satisfies `D_L f = map(ω)` for some `ω ∈ Ω¹_{O/K}`, then
`f` lies in `O` (`∃ a : O, algebraMap O L a = f`)! -/
theorem mem_domain_of_dvr_regular_exact {K O L : Type*} [Field K] [CharZero K]
    [CommRing O] [IsDedekindDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O]
    [Field L] [Algebra K L] [Algebra O L] [IsScalarTower K O L] [IsFractionRing O L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    (f : L) (ω : KaehlerDifferential K O)
    (hω : KaehlerDifferential.map K K O L ω = KaehlerDifferential.D K L f) :
    ∃ a : O, algebraMap O L a = f := by
  let J : Ideal O :=
    { carrier := {s : O | ∃ a : O, algebraMap O L a = algebraMap O L s * f}
      add_mem' := fun {s₁ s₂} ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ =>
        ⟨a₁ + a₂, by rw [map_add, h₁, h₂, map_add, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {s} ⟨a, ha⟩ =>
        ⟨c * a, by rw [smul_eq_mul, map_mul, ha, map_mul, mul_assoc]⟩ }
  have hJ_top : J = ⊤ := by
    by_contra hne
    obtain ⟨v, hv_max, hJv⟩ := Ideal.exists_le_maximal J hne
    let : v.IsMaximal := hv_max
    by_cases hv_bot : v = ⊥
    · have hqf : IsField (O ⧸ (⊥ : Ideal O)) :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient ⊥).mp (hv_bot ▸ hv_max)
      obtain ⟨⟨a, b⟩, hf⟩ := IsLocalization.surj (nonZeroDivisors O) f
      have hb_mk_ne : Ideal.Quotient.mk (⊥ : Ideal O) b.1 ≠ 0 := fun h0 =>
        nonZeroDivisors.ne_zero b.2 (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
      obtain ⟨u, hu⟩ := hqf.mul_inv_cancel hb_mk_ne
      obtain ⟨b_inv, rfl⟩ := Ideal.Quotient.mk_surjective u
      have hb_inv : b.1 * b_inv = 1 := by
        have h1 : Ideal.Quotient.mk (⊥ : Ideal O) (b.1 * b_inv - 1) = 0 := by
          rw [map_sub, map_mul, map_one, hu, sub_self]
        exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1))
      have h1 : (1 : O) ∈ J := ⟨a * b_inv, by
        rw [map_one, one_mul, map_mul]
        apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
        rw [hf, mul_assoc, mul_comm (algebraMap O L b_inv), ← map_mul, hb_inv, map_one, mul_one]⟩
      exact hne (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one)
    · let Ov := Localization.AtPrime v
      have : IsDiscreteValuationRing Ov :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hv_bot Ov
      have : Algebra.FiniteType K O := finiteType_of_finite_over_poly
      have : Algebra.EssFiniteType O Ov := Algebra.EssFiniteType.of_isLocalization (S := Ov) v.primeCompl
      have : Algebra.EssFiniteType K Ov := Algebra.EssFiniteType.comp K O Ov
      have : FiniteDimensional K (IsLocalRing.ResidueField Ov) :=
        finiteDimensional_residueField_atPrime_of_finite_over_poly v hv_bot
      let : Algebra Ov L := (IsLocalization.lift (M := v.primeCompl) (g := algebraMap O L)
        (fun s => (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (v.primeCompl_le_nonZeroDivisors s.2)).isUnit)).toAlgebra
      have : IsScalarTower O Ov L := IsScalarTower.of_algebraMap_eq fun a =>
        (IsLocalization.lift_eq _ a).symm
      have : IsScalarTower K Ov L := IsScalarTower.of_algebraMap_eq fun c => by
        rw [IsScalarTower.algebraMap_apply K O L, IsScalarTower.algebraMap_apply K O Ov,
          ← IsScalarTower.algebraMap_apply O Ov L]
      have : IsFractionRing Ov L := isFractionRing_atPrime v
      have hOvL_inj : Function.Injective (algebraMap Ov L) := IsFractionRing.injective Ov L
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
      let bD := kaehlerBasisDvr (L := L) hL_nontriv hϖ
      have hbD0 : bD 0 = KaehlerDifferential.D K Ov ϖ := kaehlerBasisDvr_zero hL_nontriv hϖ
      have hf_Ov : ∃ x : Ov, algebraMap Ov L x = f := by
        by_cases hf0 : f = 0
        · exact ⟨0, by rw [map_zero, hf0]⟩
        · obtain ⟨⟨a, b⟩, hfab⟩ := IsLocalization.surj (nonZeroDivisors Ov) f
          have ha0 : a ≠ 0 := fun h0 => hf0 (by
            rw [h0, map_zero] at hfab
            exact (mul_eq_zero.mp hfab).resolve_right
              (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2))
          have hb0 : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
          obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
          obtain ⟨nb, ub, hub⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hϖ
          have ha_eq : a = ϖ ^ na * (ua⁻¹ : Ovˣ).1 := by
            rw [← hua, mul_assoc, Units.mul_inv, mul_one]
          have hb_eq : b.1 = ϖ ^ nb * (ub⁻¹ : Ovˣ).1 := by
            rw [← hub, mul_assoc, Units.mul_inv, mul_one]
          by_cases hle : nb ≤ na
          · refine ⟨ϖ ^ (na - nb) * (ua⁻¹ : Ovˣ).1 * ub.1, ?_⟩
            apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
            rw [hfab, ← map_mul]
            congr 1
            calc ϖ ^ (na - nb) * (ua⁻¹ : Ovˣ).1 * ub.1 * b.1
                = ϖ ^ (na - nb) * (ua⁻¹ : Ovˣ).1 * (ub.1 * (ϖ ^ nb * (ub⁻¹ : Ovˣ).1)) := by
                  rw [hb_eq]; ring
              _ = (ϖ ^ (na - nb) * ϖ ^ nb) * (ua⁻¹ : Ovˣ).1 * (ub.1 * (ub⁻¹ : Ovˣ).1) := by ring
              _ = ϖ ^ na * (ua⁻¹ : Ovˣ).1 := by
                  rw [← pow_add, Nat.sub_add_cancel hle, Units.mul_inv, mul_one]
              _ = a := ha_eq.symm
          · exfalso
            let k := nb - na
            have hk : 1 ≤ k := by omega
            let u : Ovˣ := ua⁻¹ * ub
            have hϖkf : algebraMap Ov L (ϖ ^ k) * f = algebraMap Ov L u.1 := by
              have h1 : algebraMap Ov L (ϖ ^ nb * (ub⁻¹ : Ovˣ).1) * f =
                  algebraMap Ov L (ϖ ^ na * (ua⁻¹ : Ovˣ).1) := by
                rw [← hb_eq, ← ha_eq, mul_comm, hfab]
              have hna_ne : algebraMap Ov L (ϖ ^ na) ≠ 0 :=
                fun h0 => pow_ne_zero na hϖ.ne_zero (hOvL_inj (h0.trans (map_zero _).symm))
              have hub_ne : algebraMap Ov L (ub⁻¹ : Ovˣ).1 ≠ 0 :=
                fun h0 => (ub⁻¹ : Ovˣ).ne_zero (hOvL_inj (h0.trans (map_zero _).symm))
              apply mul_left_cancel₀ (mul_ne_zero hna_ne hub_ne)
              calc (algebraMap Ov L (ϖ ^ na) * algebraMap Ov L (ub⁻¹ : Ovˣ).1) * (algebraMap Ov L (ϖ ^ k) * f)
                  = algebraMap Ov L (ϖ ^ (na + k) * (ub⁻¹ : Ovˣ).1) * f := by
                    rw [pow_add, map_mul, map_mul, map_pow, map_pow]; ring
                _ = algebraMap Ov L (ϖ ^ nb * (ub⁻¹ : Ovˣ).1) * f := by
                    rw [show na + k = nb by omega]
                _ = algebraMap Ov L (ϖ ^ na * (ua⁻¹ : Ovˣ).1) := h1
                _ = (algebraMap Ov L (ϖ ^ na) * algebraMap Ov L (ub⁻¹ : Ovˣ).1) * algebraMap Ov L u.1 := by
                    simp only [u, Units.val_mul, map_mul]
                    have hinv : algebraMap Ov L (ub⁻¹ : Ovˣ).1 * algebraMap Ov L ub.1 = 1 := by
                      rw [← map_mul, Units.inv_mul, map_one]
                    linear_combination algebraMap Ov L (ϖ ^ na) * algebraMap Ov L (ua⁻¹ : Ovˣ).1 * hinv.symm
            have hD := congrArg (KaehlerDifferential.D K L) hϖkf
            rw [Derivation.leibniz, map_pow] at hD
            have hDpow : KaehlerDifferential.D K L ((algebraMap Ov L ϖ) ^ k) =
                ((k : L) * (algebraMap Ov L ϖ) ^ (k - 1)) • KaehlerDifferential.D K L (algebraMap Ov L ϖ) := by
              have hp : (Polynomial.X ^ k : Polynomial K).derivative = Polynomial.C (k : K) * Polynomial.X ^ (k - 1) := by
                simp [Polynomial.derivative_X_pow]
              have h1 := (KaehlerDifferential.D K L).map_aeval (Polynomial.X ^ k : Polynomial K) (algebraMap Ov L ϖ)
              simpa [hp, Algebra.smul_def] using h1
            rw [hDpow, smul_smul] at hD
            have hmulϖ := congrArg (fun η => algebraMap Ov L ϖ • η) hD
            rw [smul_add, smul_smul, smul_smul] at hmulϖ
            have hcoeff_u : algebraMap Ov L ϖ * (f * ((k : L) * (algebraMap Ov L ϖ) ^ (k - 1))) =
                algebraMap Ov L ((k : Ov) * u.1) := by
              have hpow : algebraMap Ov L ϖ * (algebraMap Ov L ϖ) ^ (k - 1) = algebraMap Ov L (ϖ ^ k) := by
                rw [← pow_succ', Nat.sub_add_cancel hk, map_pow]
              calc algebraMap Ov L ϖ * (f * ((k : L) * (algebraMap Ov L ϖ) ^ (k - 1)))
                  = (k : L) * ((algebraMap Ov L ϖ * (algebraMap Ov L ϖ) ^ (k - 1)) * f) := by ring
                _ = (k : L) * (algebraMap Ov L (ϖ ^ k) * f) := by rw [hpow]
                _ = (k : L) * algebraMap Ov L u.1 := by rw [hϖkf]
                _ = algebraMap Ov L ((k : Ov) * u.1) := by rw [map_mul, map_natCast]
            let ωv : KaehlerDifferential K Ov := KaehlerDifferential.map K K O Ov ω
            let c : Ov := bD.repr ωv 0
            let cu : Ov := bD.repr (KaehlerDifferential.D K Ov u.1) 0
            have hωv_eq : ωv = c • KaehlerDifferential.D K Ov ϖ := by
              have h := bD.sum_repr ωv
              rw [Fin.sum_univ_one, hbD0] at h
              exact h.symm
            have hDu_eq : KaehlerDifferential.D K Ov u.1 = cu • KaehlerDifferential.D K Ov ϖ := by
              have h := bD.sum_repr (KaehlerDifferential.D K Ov u.1)
              rw [Fin.sum_univ_one, hbD0] at h
              exact h.symm
            have hDf_L : KaehlerDifferential.D K L f = algebraMap Ov L c • KaehlerDifferential.D K L (algebraMap Ov L ϖ) := by
              rw [← hω, ← kaehlerMap_comp_apply (B := Ov)]
              change KaehlerDifferential.map K K Ov L ωv = _
              rw [hωv_eq, map_smul, KaehlerDifferential.map_D, ← algebraMap_smul L c]
            have hDu_L : KaehlerDifferential.D K L (algebraMap Ov L u.1) =
                algebraMap Ov L cu • KaehlerDifferential.D K L (algebraMap Ov L ϖ) := by
              have h1 := congrArg (KaehlerDifferential.map K K Ov L) hDu_eq
              rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D, ← algebraMap_smul L cu] at h1
              exact h1
            rw [hcoeff_u, hDf_L, hDu_L, smul_smul, smul_smul, ← add_smul] at hmulϖ
            have hDϖL_ne : KaehlerDifferential.D K L (algebraMap Ov L ϖ) ≠ 0 := by
              intro h0
              have h1 : KaehlerDifferential.map K K Ov L (KaehlerDifferential.D K Ov ϖ) = 0 := by
                rwa [KaehlerDifferential.map_D]
              have hmap0 : ∀ η : KaehlerDifferential K Ov, KaehlerDifferential.map K K Ov L η = 0 := fun η => by
                have h := bD.sum_repr η
                rw [Fin.sum_univ_one, hbD0] at h
                rw [← h, map_smul, h1, smul_zero]
              have hDL0 : ∀ x : L, KaehlerDifferential.D K L x = 0 := fun x => by
                obtain ⟨⟨a', b'⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors Ov) x
                dsimp only at hx
                have hb' : algebraMap Ov L b'.1 ≠ 0 :=
                  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := L) b'.2
                have hDx := congrArg (KaehlerDifferential.D K L) hx
                rw [Derivation.leibniz] at hDx
                have hDa' : KaehlerDifferential.D K L (algebraMap Ov L a') = 0 := by
                  simpa [KaehlerDifferential.map_D] using hmap0 (KaehlerDifferential.D K Ov a')
                have hDb' : KaehlerDifferential.D K L (algebraMap Ov L b'.1) = 0 := by
                  simpa [KaehlerDifferential.map_D] using hmap0 (KaehlerDifferential.D K Ov b'.1)
                rw [hDa', hDb', smul_zero, zero_add] at hDx
                have hinv := congrArg (fun t => (algebraMap Ov L b'.1)⁻¹ • t) hDx
                rwa [smul_smul, inv_mul_cancel₀ hb', one_smul, smul_zero] at hinv
              have hsub : Subsingleton (KaehlerDifferential K L) := ⟨fun η₁ η₂ => by
                have hzero : ∀ η : KaehlerDifferential K L, η = 0 := fun η => by
                  have hmem : η ∈ Submodule.span L (Set.range (KaehlerDifferential.D K L)) := by
                    rw [KaehlerDifferential.span_range_derivation]; trivial
                  refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero])
                    (fun _ _ _ ha => by rw [ha, smul_zero]) hmem
                  rintro _ ⟨x, rfl⟩; exact hDL0 x
                rw [hzero η₁, hzero η₂]⟩
              exact not_subsingleton_iff_nontrivial.mpr hL_nontriv hsub
            have hcoeff_eq : algebraMap Ov L (ϖ ^ (k + 1) * c + (k : Ov) * u.1) =
                algebraMap Ov L (ϖ * cu) := by
              have hsub0 : (algebraMap Ov L (ϖ ^ (k + 1) * c + (k : Ov) * u.1) - algebraMap Ov L (ϖ * cu)) •
                  KaehlerDifferential.D K L (algebraMap Ov L ϖ) = 0 := by
                rw [sub_smul, sub_eq_zero]
                simpa only [map_add, map_mul, map_pow, pow_succ', mul_assoc] using hmulϖ
              by_contra hne'
              have hinv := congrArg (fun t => (algebraMap Ov L (ϖ ^ (k + 1) * c + (k : Ov) * u.1) -
                  algebraMap Ov L (ϖ * cu))⁻¹ • t) hsub0
              rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne'), one_smul, smul_zero] at hinv
              exact hDϖL_ne hinv
            have hOv_eq : ϖ ^ (k + 1) * c + (k : Ov) * u.1 = ϖ * cu := hOvL_inj hcoeff_eq
            have hku_mem : (k : Ov) * u.1 ∈ IsLocalRing.maximalIdeal Ov := by
              rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
              refine ⟨cu - ϖ ^ k * c, ?_⟩
              rw [pow_succ'] at hOv_eq
              linear_combination hOv_eq
            have hk_unit : IsUnit ((k : Ov) * u.1) := by
              have hkK : ((k : K) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hkOv : IsUnit (k : Ov) := by
                rw [show (k : Ov) = algebraMap K Ov (k : K) by simp]
                exact (hkK.isUnit).map (algebraMap K Ov)
              exact hkOv.mul u.isUnit
            exact IsLocalRing.notMem_maximalIdeal.mpr hk_unit hku_mem
      obtain ⟨x, hx⟩ := hf_Ov
      obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj v.primeCompl x
      have hsJ : s.1 ∈ J := ⟨a, by
        have h1 := congrArg (algebraMap Ov L) hxs
        rw [map_mul, hx, ← IsScalarTower.algebraMap_apply O Ov L, ← IsScalarTower.algebraMap_apply O Ov L,
          mul_comm] at h1
        exact h1.symm⟩
      exact s.2 (hJv hsJ)
  have h1 : (1 : O) ∈ J := by rw [hJ_top]; trivial
  obtain ⟨a, ha⟩ := h1
  exact ⟨a, by simpa using ha⟩

/-- Over a characteristic-0 field `K`, any algebraic element `f ∈ L` satisfies `D_{L/K}(f) = 0`. -/
theorem kaehler_D_eq_zero_of_isAlgebraic {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    {f : L} (halg : IsAlgebraic K f) : KaehlerDifferential.D K L f = 0 := by
  have hint : IsIntegral K f := halg.isIntegral
  let P := minpoly K f
  have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hP_deriv_ne : Polynomial.aeval f P.derivative ≠ 0 := by
    have hnd : P.derivative ≠ 0 := polynomial_derivative_ne_zero_of_charZero hP_pos
    have hlt : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt hP_pos.ne'
    intro hzero
    have hdvd : P ∣ P.derivative := minpoly.dvd K f hzero
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnd
    omega
  have hD := congrArg (KaehlerDifferential.D K L) (minpoly.aeval K f)
  rw [(KaehlerDifferential.D K L).map_aeval, map_zero] at hD
  have hinv := congrArg (fun η => (Polynomial.aeval f P.derivative)⁻¹ • η) hD
  rw [smul_smul, inv_mul_cancel₀ hP_deriv_ne, one_smul, smul_zero] at hinv
  exact hinv

/-- **Char-0 Injectivity `H⁰(C, Ω¹_C) ↪ H¹_dR(U₁)` (`global_oneForm_eq_zero_of_exact_in_L`):**
If `ω₀ ∈ Ω¹_{O₀/K}` and `ω∞ ∈ Ω¹_{O∞/K}` agree in `Ω¹_{L/K}` (where every element of `O₀ ∩ O∞`
in `L` is algebraic over `K`, as proved in `FptNormContactMap.globalFunc_isAlgebraic_over_K`!)
AND their common image equals `D_L f` for some `f ∈ L`, then **`D_L f = 0`** (hence `ω₀ = 0` and
`ω∞ = 0` by `kaehler_map_injective_of_local_free`!)! -/
theorem global_oneForm_eq_zero_of_exact_in_L
    {K O₀ OInf L : Type*} [Field K] [CharZero K]
    [CommRing O₀] [IsDedekindDomain O₀]
    [Algebra K O₀] [Algebra (Polynomial K) O₀] [IsScalarTower K (Polynomial K) O₀]
    [Module.Finite (Polynomial K) O₀]
    [CommRing OInf] [IsDedekindDomain OInf]
    [Algebra K OInf] [Algebra (Polynomial K) OInf] [IsScalarTower K (Polynomial K) OInf]
    [Module.Finite (Polynomial K) OInf]
    [Field L] [Algebra K L] [Algebra O₀ L] [IsScalarTower K O₀ L] [IsFractionRing O₀ L]
    [Algebra OInf L] [IsScalarTower K OInf L] [IsFractionRing OInf L]
    (hL_nontriv : Nontrivial (KaehlerDifferential K L))
    (hglob_alg : ∀ (x : O₀) (y : OInf), algebraMap O₀ L x = algebraMap OInf L y →
      IsAlgebraic K (algebraMap O₀ L x))
    (ω₀ : KaehlerDifferential K O₀) (ωInf : KaehlerDifferential K OInf)
    (f : L)
    (h0 : KaehlerDifferential.map K K O₀ L ω₀ = KaehlerDifferential.D K L f)
    (hInf : KaehlerDifferential.map K K OInf L ωInf = KaehlerDifferential.D K L f) :
    KaehlerDifferential.D K L f = 0 := by
  obtain ⟨a₀, ha₀⟩ := mem_domain_of_dvr_regular_exact hL_nontriv f ω₀ h0
  obtain ⟨aInf, haInf⟩ := mem_domain_of_dvr_regular_exact hL_nontriv f ωInf hInf
  have halg : IsAlgebraic K f := by
    rw [← ha₀]
    exact hglob_alg a₀ aInf (ha₀.trans haInf.symm)
  exact kaehler_D_eq_zero_of_isAlgebraic halg

end SmoothDedekindProof

end FptGlobalOneForm

end

universe u

theorem solution : FptGlobalOneForm.SmoothDedekindBundle.{u} where
  isLocalizedModule_kaehler := fun {_ _ _} _ _ _ _ _ _ _ M _ =>
    FptGlobalOneForm.isLocalizedModule_kaehler M
  kaehler_dvr_basis_of_uniformizer := fun {_ _ _} _ _ _ _ _ _ _ _ _ _ _ _ _ hL {_} hϖ =>
    FptGlobalOneForm.kaehler_dvr_basis_of_uniformizer hL hϖ
  finiteType_of_finite_over_poly := fun {_ _} _ _ _ _ _ _ =>
    FptGlobalOneForm.finiteType_of_finite_over_poly
  finiteDimensional_residueField_atPrime_of_finite_over_poly := fun {_ _} _ _ _ _ _ _ _ v _ hv =>
    FptGlobalOneForm.finiteDimensional_residueField_atPrime_of_finite_over_poly v hv
  kaehler_map_injective_of_local_free := fun {_ _ _} _ _ _ _ _ _ _ _ _ hfree =>
    FptGlobalOneForm.kaehler_map_injective_of_local_free hfree
  exists_mem_kaehler_of_local_regular := fun {_ _ _} _ _ _ _ _ _ _ _ _ ηL hloc =>
    FptGlobalOneForm.exists_mem_kaehler_of_local_regular ηL hloc
  mem_domain_of_dvr_regular_exact := fun {_ _ _} _ _ _ _ _ _ _ _ _ _ _ _ _ hL f ω hω =>
    FptGlobalOneForm.mem_domain_of_dvr_regular_exact hL f ω hω
  kaehler_D_eq_zero_of_isAlgebraic := fun {_ _} _ _ _ _ {_} halg =>
    FptGlobalOneForm.kaehler_D_eq_zero_of_isAlgebraic halg
  global_oneForm_eq_zero_of_exact_in_L := fun {_ _ _ _} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hga ω₀ ωInf f h0 hInf =>
    FptGlobalOneForm.global_oneForm_eq_zero_of_exact_in_L hL hga ω₀ ωInf f h0 hInf

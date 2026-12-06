-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.mvEx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:43.60449+00:00
-- url     : https://prove2.me/submissions/d9c3d1b0-119b-4bad-99ca-585a795875ee

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_a6.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_KumLagr
import Definitions.hex_49.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_KumUn
import Definitions.hex_4e.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ComapLtOne
import Definitions.hex_89.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_DifB
import Definitions.hex_03.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvEx
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Theorems.hex_f1.hex_c0.Thm_GlobalTheory_KZ_UnRoot_exists_comap_eq
import Theorems.hex_48.hex_a6.Thm_GlobalTheory_KZ_UnRoot_val_comap_eq_one
import Theorems.hex_a4.hex_72.Thm_GlobalTheory_KumVal_exists_inert_moves_root
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_inert_fixes_root_of_unit_ratio
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_b3.hex_ae.Thm_UpperTheory_V_Z_Kato_Sym_difB
import Theorems.hex_83.hex_79.Thm_UpperTheory_V_Z_Kato_Sym_kum
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
import Theorems.hex_15.hex_07.Thm_UpperTheory_V_Z_Kato_Sym_mvPt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open GlobalTheory.NeedB Polynomial
namespace GlobalTheory.KumVal
theorem exists_unit_of_inert_fixes (W K Ω : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K]
    [CharZero K] [Algebra W K] [IsFractionRing W K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (B : ValuationSubring Ω) (h1 : ∀ x : W, algebraMap K Ω (algebraMap W K x) ∈ B)
    (h2 : ∀ x ∈ IsLocalRing.maximalIdeal W, algebraMap K Ω (algebraMap W K x) ∈ B.nonunits)
    (N : ℕ) (hN : 0 < N) (hvN : B.valuation (N : Ω) = 1) (ζ : Ω) (hζ : IsPrimitiveRoot ζ N)
    (w : K) (θ : Ω) (hw : w ≠ 0) (hθ : θ ^ N = algebraMap K Ω w)
    (hfix : ∀ g : Ω ≃ₐ[K] Ω, Inert B g → g θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by
  letI : Algebra W Ω := ((algebraMap K Ω).comp (algebraMap W K)).toAlgebra
  haveI : IsScalarTower W K Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap W Ω ϖ) hN
  obtain ⟨σ, ξ, hσ, hξ, hσπ⟩ := exists_inert_moves_root W K Ω B h1 h2 ϖ hϖ N hN.ne' ζ π hζ hπ
  obtain ⟨m, u, hwu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := K) hϖ hw
  have hϖK : algebraMap W K ϖ ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective W K)]; exact hϖ.ne_zero
  have hπ' : π ^ N = algebraMap K Ω (algebraMap W K ϖ) := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', eq_comm] at hπ'
    exact hϖK ((_root_.map_eq_zero _).1 hπ')
  have hu1 : B.valuation (algebraMap K Ω (algebraMap W K (u : W))) = 1 :=
    ValuationSubring.valuation_unit B (Units.map (((algebraMap W Ω).codRestrict B h1).toMonoidHom) u)
  rw [Units.smul_def, Algebra.smul_def] at hwu
  have hpow : (θ / π ^ m) ^ N = algebraMap K Ω (algebraMap W K (u : W)) := by
    rw [div_pow, hθ, hwu, map_mul, map_zpow₀, ← hπ', ← zpow_natCast (π ^ m), ← zpow_natCast π, ← zpow_mul,
      ← zpow_mul, mul_comm m, mul_div_cancel_right₀ _ (zpow_ne_zero _ hπ0)]
  have hq : σ (θ / π ^ m) = θ / π ^ m := by
    refine GlobalTheory.inert_fixes_root_of_unit_ratio K Ω B σ N 1 _ hN hvN hσ (map_one σ) one_ne_zero ?_ ?_
    · rw [hpow]; exact σ.commutes _
    · rw [one_pow, div_one, hpow, hu1]
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', eq_comm] at hθ
    exact hw ((_root_.map_eq_zero _).1 hθ)
  have hξm : ξ ^ m = 1 := by
    rw [map_div₀, hfix σ hσ, map_zpow₀, hσπ, mul_zpow, div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hθ0, inv_inj] at hq
    exact (mul_eq_right₀ (zpow_ne_zero _ hπ0)).1 hq
  obtain ⟨q, hq⟩ := (hξ.zpow_eq_one_iff_dvd m).1 hξm
  refine ⟨algebraMap W K ϖ ^ q, zpow_ne_zero _ hϖK, ?_⟩
  rw [hwu, hq, ← zpow_natCast (algebraMap W K ϖ ^ q), ← zpow_mul, mul_comm q,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ hϖK), hu1]
end GlobalTheory.KumVal
end
section
open GlobalTheory.NeedB Polynomial
namespace GlobalTheory.KumVal
theorem exists_unit_of_inert_fixes_dedekind (A K Ω : Type) [CommRing A] [IsDedekindDomain A] [Field K]
    [CharZero K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (B : ValuationSubring Ω) (hB : ∀ x : A, algebraMap K Ω (algebraMap A K x) ∈ B)
    (N : ℕ) (hN : 0 < N) (hvN : B.valuation (N : Ω) = 1) (ζ : Ω) (hζ : IsPrimitiveRoot ζ N)
    (w : K) (θ : Ω) (hw : w ≠ 0) (hθ : θ ^ N = algebraMap K Ω w)
    (hfix : ∀ g : Ω ≃ₐ[K] Ω, Inert B g → g θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by
  let f : A →+* B := ((algebraMap K Ω).comp (algebraMap A K)).codRestrict B hB
  let P : Ideal A := (IsLocalRing.maximalIdeal B).comap f
  have hP : ∀ a : A, a ∈ P ↔ B.valuation (algebraMap K Ω (algebraMap A K a)) < 1 := fun a =>
    B.valuation_lt_one_iff (f a)
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  have hone : ∀ a : A, a ∉ P → B.valuation (algebraMap K Ω (algebraMap A K a)) = 1 := fun a ha =>
    le_antisymm ((B.valuation_le_one_iff _).2 (hB a)) (not_lt.1 fun h => ha ((hP a).2 h))
  by_cases hP0 : P = ⊥
  · refine ⟨1, one_ne_zero, ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) w
    have ha0 : a ≠ 0 := by rintro rfl; simp at hw
    rw [one_pow, div_one, map_div₀, map_div₀, hone a (by rw [hP0]; simpa using ha0),
      hone b (by rw [hP0]; simpa using nonZeroDivisors.ne_zero hb), div_one]
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨P, inferInstance, hP0⟩
  let W := v.valuationSubringAtPrime K
  haveI : IsLocalization P.primeCompl W :=
    Localization.subalgebra.isLocalization_ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  haveI : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP0 W
  have key : ∀ (a : A) (s : P.primeCompl), B.valuation (algebraMap K Ω (algebraMap W K (IsLocalization.mk' W a s))) =
      B.valuation (algebraMap K Ω (algebraMap A K a)) := fun a s => by
    have e := congrArg (fun y => B.valuation (algebraMap K Ω (algebraMap W K y))) (IsLocalization.mk'_spec W a s)
    simp only [map_mul, ← IsScalarTower.algebraMap_apply A W K] at e
    rwa [hone s s.2, _root_.mul_one] at e
  refine exists_unit_of_inert_fixes W K Ω B (fun x => ?_) (fun x hx => ?_) N hN hvN ζ hζ w θ hw hθ hfix
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    rw [← B.valuation_le_one_iff, key, B.valuation_le_one_iff]
    exact hB a
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    rw [ValuationSubring.mem_nonunits_iff, key, ← hP]
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff W P a s).1 hx
end GlobalTheory.KumVal
end
section
open GlobalTheory.NeedB Polynomial
namespace GlobalTheory.KumVal
theorem exists_unit_of_kum_eq_zero : ∀ (k K Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (N : ℕ) (ζ : Ω), 0 < N → IsPrimitiveRoot ζ N →
    ∀ (w : K) (θ : Ω), w ≠ 0 → θ ^ N = algebraMap K Ω w →
    ∀ B : ValuationSubring Ω, GlobalTheory.NeedB.Over (FunctionField.ringOfIntegers k K).toSubring B →
      (∀ g : Ω ≃ₐ[K] Ω, Inert B g → kum (N := N) ζ θ g = 0) →
      ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K Ω (w / c ^ N)) = 1 := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ N ζ hN hζ w θ hw hθ B hB hk
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : CharZero K := (((algebraMap k[X] K).comp Polynomial.C).charZero_iff (RingHom.injective _)).1 inferInstance
  haveI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have hNK0 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hNinv : (N : K)⁻¹ ∈ FunctionField.ringOfIntegers k K := by
    have : ((algebraMap k[X] K).comp Polynomial.C) ((N : k)⁻¹) = (N : K)⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [← this]
    exact Subalgebra.algebraMap_mem _ _
  have hvN : B.valuation (N : Ω) = 1 := by
    have h1 : B.valuation (N : Ω) ≤ 1 := (B.valuation_le_one_iff _).2 (natCast_mem B N)
    have h2 := (B.valuation_le_one_iff _).2 (hB _ hNinv)
    have h0 : (N : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap K Ω)]; exact (_root_.map_ne_zero _).2 hNK0
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at h2
    exact le_antisymm h1 h2
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne', eq_comm] at hθ
    exact hw ((_root_.map_eq_zero _).1 hθ)
  refine exists_unit_of_inert_fixes_dedekind (FunctionField.ringOfIntegers k K) K Ω B (fun x => hB _ x.2) N hN hvN ζ hζ
    w θ hw hθ fun g hg => ?_
  have hξ : (g θ / θ) ^ N = 1 := by
    rw [div_pow, ← map_pow, hθ, g.commutes, div_self ((_root_.map_ne_zero _).2 hw)]
  obtain ⟨i, hiN, hi⟩ := hζ.eq_pow_of_pow_eq_one hξ
  have h1 : g θ = ζ ^ ((i : ZMod N)).val * θ := by
    rw [ZMod.val_cast_of_lt hiN, hi]; field_simp
  have h2 := kum_choose_spec (N := N) ⟨_, h1⟩
  rwa [hk g hg, ZMod.val_zero, pow_zero, _root_.one_mul] at h2
end GlobalTheory.KumVal
end
section
open scoped MatrixGroups TensorProduct
open Polynomial
namespace GlobalTheory.KZ.UnRoot
theorem core {k K L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [Algebra.IsAlgebraic (RatFunc k) K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (B : ValuationSubring L) (hB : ∀ p : k[X], algebraMap K L (algebraMap k[X] K p) ∈ B) {l : ℕ} (hl : 0 < l)
    (f : K) (hf : f ≠ 0) (θ : L) (hθ : θ ^ l = algebraMap K L f) (T : Finset K)
    (hT : ∀ φ : L →+* L, (∀ x, B.valuation x ≤ 1 → B.valuation (φ x - x) < 1) →
      (∀ t ∈ T, φ (algebraMap K L t) = algebraMap K L t) → φ θ = θ) :
    ∃ c : K, c ≠ 0 ∧ B.valuation (algebraMap K L (f / c ^ l)) = 1 := by
  classical
  let E : IntermediateField (RatFunc k) K := IntermediateField.adjoin (RatFunc k) ((insert f T : Finset K) : Set K)
  have hE : ∀ t ∈ insert f T, t ∈ E := fun t ht => IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 ht)
  haveI : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  haveI : Algebra.IsAlgebraic K L := IsAlgClosure.isAlgebraic
  haveI : Algebra.IsAlgebraic E K := inferInstance
  haveI : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  haveI : IsAlgClosure E L := ⟨inferInstance, Algebra.IsAlgebraic.trans E K L⟩
  haveI : CharZero K := charZero_of_injective_ringHom (algebraMap (RatFunc k) K).injective
  haveI : CharZero L := charZero_of_injective_ringHom (algebraMap K L).injective
  haveI : NeZero (l : L) := ⟨Nat.cast_ne_zero.2 hl.ne'⟩
  haveI : NeZero l := ⟨hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L l
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hθ
    exact hf ((map_eq_zero _).1 hθ.symm)
  obtain ⟨c, hc, hv⟩ := GlobalTheory.KumVal.exists_unit_of_kum_eq_zero k E L l ζ hl hζ ⟨f, hE f (Finset.mem_insert_self _ _)⟩ θ
    (fun h => hf (congrArg Subtype.val h)) hθ B (by
      intro x hx
      have hx' : IsIntegral k[X] x := hx
      obtain ⟨p, hp, hpx⟩ := hx'
      let ρ : k[X] →+* B := ((algebraMap K L).comp (algebraMap k[X] K)).codRestrict B hB
      have hi : IsIntegral B (algebraMap E L x) := by
        refine ⟨p.map ρ, hp.map ρ, ?_⟩
        rw [eval₂_map]
        have := congrArg (algebraMap E L) hpx
        rw [hom_eval₂, map_zero] at this
        exact this
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
      rw [← hy]; exact y.2)
    (fun g hg => GlobalTheory.NeedB.kum_eq_of hζ hθ0 0 (by
      have := hT (g : L →+* L) hg fun t ht => g.commutes ⟨t, hE t (Finset.mem_insert_of_mem ht)⟩
      simpa using this))
  refine ⟨c, fun h => hc (Subtype.ext h), ?_⟩
  exact hv
end GlobalTheory.KZ.UnRoot
end
section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
private theorem exists_limit {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (φ : Finset K → (L →+* L)) (hφ : ∀ T, ∀ t ∈ T, φ T (algebraMap K L t) = algebraMap K L t) :
    ∃ ψ : L ≃ₐ[K] L, ∀ z, ∃ T, φ T z = ψ z := by
  classical
  let U : Ultrafilter (Finset K) := Ultrafilter.of Filter.atTop
  have hU : (U : Filter (Finset K)) ≤ Filter.atTop := Ultrafilter.of_le _
  have ev : ∀ P : Prop, (∀ᶠ _T in (U : Filter (Finset K)), P) → P :=
    fun P h => h.exists.elim fun _ h => h
  have hfix : ∀ t : K, ∀ᶠ T in (U : Filter (Finset K)), φ T (algebraMap K L t) = algebraMap K L t := by
    intro t
    filter_upwards [hU (Filter.eventually_ge_atTop {t})] with T hT
    exact hφ T t (hT (Finset.mem_singleton_self t))
  have key : ∀ z : L, ∃ w : L, ∀ᶠ T in (U : Filter (Finset K)), φ T z = w := by
    intro z
    obtain ⟨p, hp0, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) z
    let S : Finset K := p.support.image p.coeff
    have hroot : ∀ᶠ T in (U : Filter (Finset K)),
        φ T z ∈ ((p.map (algebraMap K L)).roots.toFinset : Set L) := by
      filter_upwards [hU (Filter.eventually_ge_atTop S)] with T hT
      have hmap : p.map (algebraMap K L) = p.map ((φ T).comp (algebraMap K L)) := by
        ext n
        simp only [Polynomial.coeff_map, RingHom.comp_apply]
        by_cases hn : p.coeff n = 0
        · simp [hn]
        · rw [hφ T _ (hT (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hn)))]
      have hne : p.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hp0
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hne]
      change Polynomial.eval _ _ = 0
      have h0 : Polynomial.eval₂ (algebraMap K L) z p = 0 := hpz
      rw [hmap, Polynomial.eval_map, ← Polynomial.hom_eval₂, h0, map_zero]
    obtain ⟨w, -, hw⟩ := Ultrafilter.eq_pure_of_finite_mem
      (f := U.map (fun T => φ T z)) (Finset.finite_toSet _) (Ultrafilter.mem_map.mpr hroot)
    refine ⟨w, ?_⟩
    have hmem : ({w} : Set L) ∈ U.map (fun T => φ T z) := by
      rw [hw]
      exact Ultrafilter.mem_pure.mpr rfl
    exact Ultrafilter.mem_map.mp hmem
  choose ψ0 hψ0 using key
  let ψ1 : L →ₐ[K] L :=
    { toFun := ψ0
      map_one' := ev _ ((hψ0 1).mono fun T h => by rw [← h, map_one])
      map_mul' := fun x y => ev _ (((hψ0 x).and ((hψ0 y).and (hψ0 (x * y)))).mono
        fun T h => by rw [← h.1, ← h.2.1, ← h.2.2, map_mul])
      map_zero' := ev _ ((hψ0 0).mono fun T h => by rw [← h, map_zero])
      map_add' := fun x y => ev _ (((hψ0 x).and ((hψ0 y).and (hψ0 (x + y)))).mono
        fun T h => by rw [← h.1, ← h.2.1, ← h.2.2, map_add])
      commutes' := fun t => ev _ (((hψ0 (algebraMap K L t)).and (hfix t)).mono
        fun T h => by rw [← h.1, h.2]) }
  refine ⟨AlgEquiv.ofBijective ψ1 (Algebra.IsAlgebraic.algHom_bijective ψ1), fun z => ?_⟩
  obtain ⟨T, hT⟩ := (hψ0 z).exists
  exact ⟨T, hT⟩
end
section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
theorem UpperTheory.V.Z.Kato.Sym.kumUn :
    UpperTheory.V.Z.Kato.Sym.KumUn := by
  unfold UpperTheory.V.Z.Kato.Sym.KumUn
  rintro Ω _ _ _ ε X m hm φ f ⟨θ, hθ, hka⟩ hU
  rw [Tower.Un, Set.mem_setOf_eq]
  intro W hW
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  have hinj : Function.Injective (Polynomial.aeval (R := Ω) X.jK) :=
    transcendental_iff_injective.mp (jK_transcendental X)
  let P : Polynomial Ω →ₐ[Ω] X.K := Polynomial.aeval X.jK
  let Λ : RatFunc Ω →ₐ[Ω] X.K :=
    RatFunc.liftAlgHom P (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  letI : Algebra (Polynomial Ω) X.K := P.toRingHom.toAlgebra
  letI : Algebra (RatFunc Ω) X.K := Λ.toRingHom.toAlgebra
  have hΛP : ∀ p : Polynomial Ω, Λ (algebraMap (Polynomial Ω) (RatFunc Ω) p) = P p := fun p => by
    simpa using RatFunc.liftAlgHom_apply_div P
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj) p 1
  haveI : IsScalarTower (Polynomial Ω) (RatFunc Ω) X.K :=
    IsScalarTower.of_algebraMap_eq fun p => (hΛP p).symm
  haveI : Algebra.IsAlgebraic (RatFunc Ω) X.K := by
    refine ⟨fun g => ?_⟩
    obtain ⟨p, hp0, hpg⟩ := X.alg_j g
    have hle : ∀ y ∈ IntermediateField.adjoin Ω {X.jK}, ∃ r, Λ r = y := by
      intro y hy
      have hsub : IntermediateField.adjoin Ω {X.jK} ≤ Λ.fieldRange :=
        IntermediateField.adjoin_simple_le_iff.mpr
          (AlgHom.mem_fieldRange.mpr ⟨algebraMap _ _ Polynomial.X, by rw [hΛP]; simp [P]⟩)
      exact AlgHom.mem_fieldRange.mp (hsub hy)
    have hl : p.map (algebraMap (IntermediateField.adjoin Ω {X.jK}) X.K) ∈ Polynomial.lifts Λ.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact hle _ (p.coeff n).2
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hl
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      exact hp0 ((Polynomial.map_eq_zero _).mp (by rw [← hq, Polynomial.map_zero]))
    · have h0 : Polynomial.eval₂ Λ.toRingHom g q = 0 := by
        rw [Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map]
        exact hpg
      exact h0
  obtain ⟨B, hB⟩ := UnRoot.exists_comap_eq (io X) W
  have hf0 : (f : X.K) ≠ 0 := f.ne_zero
  have hTex : ∃ T : Finset X.K, ∀ φ' : Kb X →+* Kb X,
      (∀ x, B.valuation x ≤ 1 → B.valuation (φ' x - x) < 1) →
      (∀ t ∈ T, φ' (algebraMap X.K (Kb X) t) = algebraMap X.K (Kb X) t) → φ' θ = θ := by
    by_contra hcon
    push_neg at hcon
    choose φ' hin hfx hne using hcon
    obtain ⟨ψ, hψ⟩ := exists_limit φ' hfx
    let h : RingAut (Kb X) := ψ.toRingEquiv
    have hInD : InD X h := fun g => ψ.commutes g
    have hiner : ∀ z, B.valuation z ≤ 1 → B.valuation (h z - z) < 1 := by
      intro z hz
      obtain ⟨T, hT⟩ := hψ z
      have hv := hin T z hz
      rw [hT] at hv
      exact hv
    have hOver : X.OverY (B.comap (io X)) := hB ▸ hW
    have h0 : φ h = 0 := hU B h hOver hInD hiner
    have hk : lg X m (h θ) θ = 0 := by
      change ka X m θ h = 0
      rw [hka h hInD, h0]
    obtain ⟨-, hlg2, -⟩ := lgB Ω ε X m hm
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hθ
      exact hf0 ((map_eq_zero (io X)).mp hθ.symm)
    have hpow : (h θ) ^ m = θ ^ m := by
      rw [← map_pow, hθ]
      exact hInD f
    have hfix : h θ = θ := by
      have h1 := hlg2 (h θ) θ hθ0 hpow
      rw [hk] at h1
      simpa using h1
    obtain ⟨T, hT⟩ := hψ θ
    exact hne T (hT.trans hfix)
  obtain ⟨T, hT⟩ := hTex
  have hP : ∀ p : Polynomial Ω, algebraMap X.K (Kb X) (algebraMap (Polynomial Ω) X.K p) ∈ B := by
    intro p
    have hpW : Polynomial.aeval X.jK p ∈ W := by
      refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
      · rw [Polynomial.aeval_C]
        exact hW.1 a
      · rw [map_add]
        exact W.add_mem _ _ hp hq
      · rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
        exact W.mul_mem _ _ ih hW.2
    rw [← hB] at hpW
    exact hpW
  obtain ⟨c, hc0, hcv⟩ := UnRoot.core (k := Ω) B hP hm (f : X.K) hf0 θ hθ T hT
  refine ⟨Units.mk0 c hc0, ?_⟩
  rw [← hB]
  exact (UnRoot.val_comap_eq_one (io X) B _).mpr hcv
end
section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
private theorem isKum_one_of_vanish_on_inD {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
    (X : Tower Ω ε) (m : ℕ) (hm : 0 < m) (φ : RingAut (Kb X) → ZMod m)
    (hφ : ∀ h, InD X h → φ h = 0) : IsKum X m φ 1 := by
  refine ⟨1, by simp, fun h hh => ?_⟩
  rw [hφ h hh]
  show lg X m (h 1) 1 = 0
  rw [map_one]
  exact (lgB Ω ε X m hm).2.2.1 1 1 0 one_ne_zero (by simp)
end
section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
private theorem pt_mv_mul_eq_mv_mv_one {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} {X : Tower Ω ε} {m : ℕ}
    (σ ρ : RingAut (Kb X)) (χ : ZMod m) (P : Pt X m) :
    Pt.mv (σ * ρ) χ P = Pt.mv σ χ (Pt.mv ρ 1 P) := by
  simp only [Pt.mv, one_pow, one_mul, Pt.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext h
  simp only [mul_inv_rev, mul_assoc]
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
theorem solution :
    UpperTheory.V.Z.Kato.Sym.MvEx := by
  intro Ω _ _ _ ε X m hm τ s hadm u v P hP
  obtain ⟨-, -, hrefl, -, -, -, hlift, -⟩ := admB Ω ε X
  have hD := difB Ω ε X m hm
  have hK := kum Ω ε X m hm
  have hKU := kumUn Ω ε X m hm
  have hMv := mvPt Ω ε X m hm
  have hcyc1 : cyc m (1 : Gal(Ω/ℚ)) = 1 := ((lgB Ω ε X m hm).2.2.2.2.2.2 1 1).2.1
  have hInv : ∀ (g : RingAut (Kb X)) (x : Kb X), g⁻¹ (g x) = x := by
    intro g x
    show (g⁻¹ * g) x = x
    rw [inv_mul_cancel]
    rfl
  obtain ⟨σ, hσ⟩ := hlift τ
  have hP' : IsPt X m (τ u) (τ v) (Pt.mv σ (cyc m s) P) := hMv τ s hadm σ hσ u v P hP
  have hInD1 : InD X 1 := fun f => rfl
  have hLift1 : Lifts X 1 (RingEquiv.refl X.K) := fun f => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨hadd, hlc, hunr, -⟩ := hD (τ u) (τ v) _ Q hP' hQ
    obtain ⟨f, hf⟩ := hK.1 _ hadd hlc
    exact ⟨f, hKU _ f hf hunr, σ, hσ, hf⟩
  · refine ⟨_, hP', σ, hσ, isKum_one_of_vanish_on_inD X m hm _ ?_⟩
    intro h hh
    exact (hD (τ u) (τ v) _ _ hP' hP').2.2.2.2.1 h hh
  · refine ⟨1, hLift1, isKum_one_of_vanish_on_inD X m hm _ ?_⟩
    intro h hh
    rw [hcyc1]
    exact (hD u v _ _ hP hP).2.2.2.2.2.1 1 hInD1 h hh
  · intro Q hQ f f' hf
    obtain ⟨σ₀, hσ₀, hf₀⟩ := hf
    constructor
    · rintro ⟨σ₁, hσ₁, hf₁⟩
      refine (hK.2 _ _ f f' hf₀ ?_).mp hf₁
      intro h hh
      have hρ : InD X (σ₀⁻¹ * σ₁) := fun f => by
        show σ₀⁻¹ (σ₁ (io X f)) = io X f
        rw [hσ₁ f, ← hσ₀ f, hInv]
      have hP1 : IsPt X m u v (Pt.mv (σ₀⁻¹ * σ₁) 1 P) := by
        have := hMv (RingEquiv.refl X.K) 1 hrefl (σ₀⁻¹ * σ₁) (fun f => hρ f) u v P hP
        rw [hcyc1] at this
        exact this
      have hconj : InD X (σ₀⁻¹ * h * σ₀) := fun f => by
        show σ₀⁻¹ (h (σ₀ (io X f))) = io X f
        rw [hσ₀ f, hh (τ f), ← hσ₀ f, hInv]
      have hA : IsPt X m (τ u) (τ v) (Pt.mv σ₁ (cyc m s) P) := hMv τ s hadm σ₁ hσ₁ u v P hP
      have hB : IsPt X m (τ u) (τ v) (Pt.mv σ₀ (cyc m s) P) := hMv τ s hadm σ₀ hσ₀ u v P hP
      have hsplit := (hD (τ u) (τ v) _ _ hA hB).2.2.2.1 Q hQ h hh
      have hzero : dif X (Pt.mv σ₁ (cyc m s) P) (Pt.mv σ₀ (cyc m s) P) h = 0 := by
        rw [show σ₁ = σ₀ * (σ₀⁻¹ * σ₁) from (mul_inv_cancel_left σ₀ σ₁).symm, pt_mv_mul_eq_mv_mv_one]
        rw [(hD u v _ P hP1 hP).2.2.2.2.2.2 τ s hadm σ₀ hσ₀ h hh,
          (hD u v P P hP hP).2.2.2.2.2.1 _ hρ _ hconj, mul_zero]
      rw [hsplit, hzero, zero_add]
    · intro hc
      exact ⟨σ₀, hσ₀, (hK.2 _ _ f f' hf₀ (fun _ _ => rfl)).mpr hc⟩

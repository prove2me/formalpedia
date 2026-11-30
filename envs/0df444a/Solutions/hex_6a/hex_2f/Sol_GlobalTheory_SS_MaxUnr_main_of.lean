-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.main_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:56.716208+00:00
-- url     : https://prove2.me/submissions/9986d6f2-f06a-41ec-a078-0f7c1bdc6c73

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame
import Theorems.hex_a5.hex_11.Thm_GlobalTheory_SS_MaxUnr_one_lt_card
import Theorems.hex_f3.hex_0a.Thm_GlobalTheory_SS_MaxUnr_isIntegral_of_teich
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_SS_MaxUnr_isLocalRing_of_isIntegral
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_SS_MaxUnr_isLocalHom_of_injective
import Theorems.hex_ca.hex_ae.Thm_GlobalTheory_SS_MaxUnr_exists_prime
import Theorems.hex_12.hex_5a.Thm_GlobalTheory_SS_MaxUnr_isIntegral_of_gen
import Theorems.hex_b2.hex_c3.Thm_GlobalTheory_SS_MaxUnr_teich_quot_of_gen
import Theorems.hex_b2.hex_7a.Thm_GlobalTheory_SS_MaxUnr_maximalIdeal_of_gen
import Theorems.hex_37.hex_5a.Thm_GlobalTheory_SS_MaxUnr_gen_adjoin
import Theorems.hex_a6.hex_21.Thm_GlobalTheory_SS_MaxUnr_exists_stage
import Theorems.hex_17.hex_1b.Thm_GlobalTheory_SS_MaxUnr_irreducible_of_gen
import Theorems.hex_28.hex_4f.Thm_P2M_GlobalTheory_SS_MaxUnr_dvr_of_gen__06d775fae2ea
import Theorems.hex_05.hex_6d.Thm_GlobalTheory_SS_MaxUnr_henselian_of_gen
import Theorems.hex_9a.hex_d4.Thm_GlobalTheory_SS_MaxUnr_teich_inj
import Theorems.hex_70.hex_a1.Thm_GlobalTheory_SS_MaxUnr_faithful_sub
import Theorems.hex_1d.hex_94.Thm_GlobalTheory_SS_MaxUnr_isAlgClosed_residue
import Theorems.hex_d8.hex_2c.Thm_GlobalTheory_SS_MaxUnr_exists_fractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
open GlobalTheory.SS
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution (hT : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [CharZero K] [Algebra R K], SH R K → ∀ (π : R), Irreducible π → ∀ (l : ℕ), l.Prime → IsUnit (l : R) → ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], (∀ L : IntermediateField K Ω, FiniteDimensional K L → Normal K L → IsPGroup l (L ≃ₐ[K] L) → ∃ (m : ℕ) (ρ : Ω), ρ ^ l ^ m = algebraMap K Ω (algebraMap R K π) ∧ L ≤ IntermediateField.adjoin K {ρ}) ∧ (∀ (m : ℕ) (ζ : Ω), ζ ^ l ^ m = 1 → ζ ∈ Set.range (algebraMap K Ω)) ∧ ∃ σ : Ω ≃ₐ[K] Ω, ∀ (m : ℕ) (ρ : Ω), ρ ^ l ^ m = algebraMap K Ω (algebraMap R K π) → ∃ ζ, IsPrimitiveRoot ζ (l ^ m) ∧ σ ρ = ζ * ρ) (hA : ∀ (K K' Ω : Type) [Field K] [Field K'] [Field Ω] [Algebra K K'] [Algebra K' Ω] [Algebra K Ω] [IsScalarTower K K' Ω] (l : ℕ) (L : IntermediateField K Ω), FiniteDimensional K L → Normal K L → IsPGroup l (L ≃ₐ[K] L) → FiniteDimensional K' (IntermediateField.adjoin K' (L : Set Ω)) ∧ Normal K' (IntermediateField.adjoin K' (L : Set Ω)) ∧ IsPGroup l (IntermediateField.adjoin K' (L : Set Ω) ≃ₐ[K'] IntermediateField.adjoin K' (L : Set Ω))) (hB : ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] (n q : ℕ) (ρ ζ : Ω) (c : F) (σ : Ω ≃ₐ[F] Ω) (φ : Ω →+* Ω), 0 < n → ρ ^ n = algebraMap F Ω c → φ (algebraMap F Ω c) = algebraMap F Ω c → (∀ a : F, φ (algebraMap F Ω a) ∈ Set.range (algebraMap F Ω)) → (∀ ξ : Ω, ξ ^ n = 1 → ξ ∈ Set.range (algebraMap F Ω)) → IsPrimitiveRoot ζ n → σ ρ = ζ * ρ → φ ζ = ζ ^ q → ∀ x ∈ IntermediateField.adjoin F ({ρ} : Set Ω), φ (σ x) = (σ ^ q) (φ x) ∧ (σ x = x → x ∈ Set.range (algebraMap F Ω))) (hC : ∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [CharZero K] [Algebra V K] [IsFractionRing V K], Finite (IsLocalRing.ResidueField V) → ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra V Ω] [IsScalarTower V K Ω] [IsLocalRing (integralClosure V Ω)], ∃ φ : Ω ≃ₐ[K] Ω, ∀ x : integralClosure V Ω, ∃ y : integralClosure V Ω, (y : Ω) = φ x ∧ y - x ^ Nat.card (IsLocalRing.ResidueField V) ∈ IsLocalRing.maximalIdeal (integralClosure V Ω)) :
    ∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field K] [CharZero K] [Algebra V K] [IsFractionRing V K], Finite (IsLocalRing.ResidueField V) → ∀ (l : ℕ), l.Prime → IsUnit (l : V) → ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra V Ω] [IsScalarTower V K Ω] (q : ℕ), q = Nat.card (IsLocalRing.ResidueField V) → ∃ (R : Subalgebra V Ω) (_ : IsLocalRing R) (σ φ : Ω ≃ₐ[K] Ω), SH R (FractionRing R) ∧ IsLocalHom (algebraMap V R) ∧ (∀ c : IsLocalRing.ResidueField R, ∃ m, 1 ≤ m ∧ c ^ (q ^ m) = c) ∧ (∀ s : Finset R, ∃ (W : Subalgebra V R) (_ : IsDiscreteValuationRing W), (↑s : Set R) ⊆ W ∧ IsAdicComplete (IsLocalRing.maximalIdeal W) W ∧ Module.Finite V W ∧ IsLocalHom W.val.toRingHom ∧ ∃ f, 1 ≤ f ∧ ∀ x ∈ W, (φ ^ f) ((x : R) : Ω) = x) ∧ (∀ x ∈ R, σ x = x) ∧ (∀ x : R, ∃ y : R, (y : Ω) = φ x ∧ y - x ^ q ∈ IsLocalRing.maximalIdeal R) ∧ (∀ (m : ℕ) (ζ : Ω), ζ ^ l ^ m = 1 → σ ζ = ζ ∧ φ ζ = ζ ^ q) ∧ ∀ L : IntermediateField K Ω, FiniteDimensional K L → Normal K L → IsPGroup l (L ≃ₐ[K] L) → ∀ x ∈ L, φ (σ x) = (σ ^ q) (φ x) ∧ (σ x = x → ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a) := by
  intro V K _ _ _ _ _ _ _ _ hfin l hl hlu Ω _ _ _ _ _ q hq
  subst hq
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : FaithfulSMul V Ω := (faithfulSMul_iff_algebraMap_injective V Ω).2 (by
    rw [IsScalarTower.algebraMap_eq V K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective V K))
  have hAloc : IsLocalRing (integralClosure V Ω) := isLocalRing_of_isIntegral (V := V) _
  obtain ⟨φ, hφ⟩ := hC V K hfin Ω
  set q := Nat.card (ResidueField V) with hq
  have hres := @isAlgClosed_residue V _ _ _ _ Ω _ _ _ _ _
  rw [← hq] at hres
  set R := Algebra.adjoin V (Teich q Ω) with hR
  have hg : Algebra.adjoin V (Teich q R) = ⊤ := gen_adjoin subset_rfl
  have hRI : Algebra.IsIntegral V R := isIntegral_of_gen hg
  have hle : R ≤ integralClosure V Ω := Algebra.adjoin_le fun t ht => isIntegral_of_teich one_lt_card ht
  have := faithful_sub R
  have := faithful_sub (integralClosure V Ω)
  have hRloc : IsLocalRing R := isLocalRing_of_isIntegral (V := V) _
  have hVR : IsLocalHom (algebraMap V R) :=
    isLocalHom_of_injective (Algebra.ofId V _) (FaithfulSMul.algebraMap_injective V _)
  have hVA : IsLocalHom (algebraMap V (integralClosure V Ω)) :=
    isLocalHom_of_injective (Algebra.ofId V _) (FaithfulSMul.algebraMap_injective V _)
  have hSH : SH R (FractionRing R) := ⟨dvr_of_gen' hg, henselian_of_gen hg, hres, inferInstance⟩
  have hφV : ∀ v : V, φ (algebraMap V Ω v) = algebraMap V Ω v := fun v => by
    rw [IsScalarTower.algebraMap_apply V K Ω, AlgEquiv.commutes]
  have hφT : ∀ t ∈ Teich q Ω, φ t = t ^ q := by
    rintro t ⟨f, hf, ht⟩
    obtain ⟨y, hy, hy'⟩ := hφ ⟨t, isIntegral_of_teich one_lt_card ⟨f, hf, ht⟩⟩
    have := teich_inj (V := V) ⟨f, hf, Subtype.ext (by
        rw [Subalgebra.coe_pow, hy, ← map_pow]; exact congrArg φ ht)⟩
      ⟨f, hf, Subtype.ext (by
        rw [Subalgebra.coe_pow, Subalgebra.coe_pow, ← pow_mul, mul_comm, pow_mul]
        exact congrArg (· ^ q) ht)⟩ hy'
    exact hy.symm.trans (congrArg Subtype.val this)
  have hTq : ∀ t ∈ Teich q Ω, ∀ n, t ^ n ∈ Teich q Ω := by
    rintro t ⟨f, hf, ht⟩ n
    exact ⟨f, hf, by rw [← pow_mul, mul_comm, pow_mul, ht]⟩
  have hφR : ∀ x ∈ R, φ x ∈ R := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => rw [hφT x hx]; exact Algebra.subset_adjoin (hTq x hx q)
    | algebraMap v => rw [hφV]; exact Subalgebra.algebraMap_mem _ v
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hφn : ∀ t ∈ Teich q Ω, ∀ n, (φ ^ n) t = t ^ q ^ n := by
    intro t ht n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hφT _ (hTq t ht _), ← pow_mul, pow_succ]
  have hζ : ∀ (m : ℕ) (ζ : Ω), ζ ^ l ^ m = 1 → ζ ∈ Teich q Ω := by
    intro m ζ h
    obtain ⟨p, n, hp, hpm, hqp⟩ := exists_prime (V := V)
    have hne : p ≠ l := by
      rintro rfl
      exact hpm hlu
    have hco : Nat.Coprime q (l ^ m) := by
      rw [hq, hqp]
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl).2 hne)
    refine ⟨(l ^ m).totient, Nat.totient_pos.2 (pow_pos hl.pos m), ?_⟩
    have h1 := Nat.ModEq.pow_totient hco
    rw [pow_eq_pow_of_modEq h1 h, pow_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨F, _, _, hF, _, _, _, _⟩ := exists_fractionField (V := V) (Ω := Ω) K R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsAlgClosure F Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  obtain ⟨hT1, hT2, σ, hσ⟩ := hT R F ⟨hSH.1, hSH.2.1, hSH.2.2.1, hF⟩ _ (irreducible_of_gen hg hπ) l hl
    (by simpa using hlu.map (algebraMap V R)) Ω
  have hRF : ∀ x : R, algebraMap F Ω (algebraMap R F x) = x := fun x =>
    (IsScalarTower.algebraMap_apply R F Ω x).symm
  have hσR : ∀ x ∈ R, σ x = x := fun x hx => by
    have := σ.commutes (algebraMap R F ⟨x, hx⟩)
    rwa [hRF] at this
  refine ⟨R, hRloc, σ.restrictScalars K, φ, hSH, hVR, fun c => ?_, fun s => ?_, hσR, fun x => ?_,
    fun m ζ h => ⟨hσR ζ (Algebra.subset_adjoin (hζ m ζ h)), hφT ζ (hζ m ζ h)⟩, ?_⟩
  · exact teich_quot_of_gen hg (maximalIdeal R) (maximalIdeal_of_gen hg).le c
  · obtain ⟨W, hW, h1, h2, h3, h4, -, f, hf, hWf⟩ := exists_stage hg s
    refine ⟨W, hW, h1, h2, h3, h4, f, hf, fun x hx => ?_⟩
    rw [hWf] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have hx' : (x : Ω) ^ q ^ f = x := congrArg Subtype.val hx
      rw [hφn x ⟨f, hf, hx'⟩, hx']
    | algebraMap v =>
      show (φ ^ f) (algebraMap V Ω v) = algebraMap V Ω v
      rw [IsScalarTower.algebraMap_apply V K Ω, AlgEquiv.commutes]
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [Subalgebra.coe_mul, map_mul, hx, hy]
  · refine ⟨⟨φ x, hφR x x.2⟩, rfl, fun hu => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hφ ⟨x, hle x.2⟩
    refine hy' ?_
    convert hu.map (Subalgebra.inclusion hle) using 1
    apply Subtype.ext
    simp [hy]
  · intro L h1 h2 h3 x hx
    obtain ⟨a1, a2, a3⟩ := hA K F Ω l L h1 h2 h3
    obtain ⟨m, ρ, hρ, hL⟩ := hT1 _ a1 a2 a3
    obtain ⟨ζ, hζp, hσρ⟩ := hσ m ρ hρ
    have hfrac : ∀ a : F, ∃ u v : R, v ≠ 0 ∧ algebraMap F Ω a = (u : Ω) / v := fun a => by
      obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := R) a
      exact ⟨u, v, nonZeroDivisors.ne_zero hv, by rw [map_div₀, hRF, hRF]⟩
    obtain ⟨b1, b2⟩ := hB F Ω (l ^ m) q ρ ζ _ σ (φ : Ω →+* Ω) (pow_pos hl.pos m) hρ
      (by rw [hRF]; exact hφV π)
      (fun a => by
        obtain ⟨u, v, -, h⟩ := hfrac a
        refine ⟨algebraMap R F ⟨φ u, hφR u u.2⟩ / algebraMap R F ⟨φ v, hφR v v.2⟩, ?_⟩
        rw [h, map_div₀, map_div₀, hRF, hRF]; rfl)
      (hT2 m) hζp hσρ (hφT ζ (hζ m ζ hζp.pow_eq_one)) x
      (hL (IntermediateField.subset_adjoin F _ hx))
    refine ⟨b1.trans ?_, fun h => ?_⟩
    · have : ∀ (n : ℕ) (y : Ω), (σ ^ n) y = (σ.restrictScalars K ^ n) y := fun n => by
        induction n with
        | zero => intro y; rfl
        | succ n ih => intro y; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
      exact this _ _
    · obtain ⟨a, rfl⟩ := b2 h
      obtain ⟨u, v, hv, h⟩ := hfrac a
      have hv' : (v : Ω) ≠ 0 := fun e => hv (Subtype.ext e)
      exact ⟨u, u.2, v, v.2, hv', by rw [h, div_mul_cancel₀ _ hv']⟩
end GlobalTheory.SS.MaxUnr

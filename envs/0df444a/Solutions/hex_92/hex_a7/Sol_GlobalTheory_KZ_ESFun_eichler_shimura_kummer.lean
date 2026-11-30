-- Prove2me | solution 1 for GlobalTheory.KZ.ESFun.eichler_shimura_kummer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:48:37.077074+00:00
-- url     : https://prove2.me/submissions/1c61d369-ec5a-4f53-9412-1edaad8332c3

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Definitions.hex_c2.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunctionStatement
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevelStatement
import Definitions.hex_ae.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimesStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerHeckeProductInvariantPrincipalLevelStatement
import Definitions.hex_58.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisActionPreservesGammaLevelStatement
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerUnitGroupStableSlashGaloisStatement
import Definitions.hex_3a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerRatioReducesToConstModValuationStatement
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelFunctionsIntermediateFieldStatement
import Definitions.hex_00.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendentalStatement
import Definitions.hex_42.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootOfUnityCloseOfPowReducesOneStatement
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerModularUnit
import Theorems.hex_86.hex_72.Thm_GlobalTheory_KZ_ESFun_comap_lt_one
import Theorems.hex_04.hex_8b.Thm_GlobalTheory_KZ_ESFun_comap_eq_one
import Theorems.hex_3c.hex_6c.Thm_GlobalTheory_KZ_ESFun_frob_symm
import Theorems.hex_e0.hex_03.Thm_GlobalTheory_KZ_ESFun_lev_sl
import Theorems.hex_d7.hex_25.Thm_GlobalTheory_KZ_ESFun_levKron
import Theorems.hex_0b.hex_80.Thm_GlobalTheory_KZ_ESFun_levGal
import Theorems.hex_2e.hex_91.Thm_GlobalTheory_KZ_ESFun_unMap
import Theorems.hex_84.hex_ec.Thm_GlobalTheory_KZ_ESFun_red1
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_KZ_ESFun_finLev
import Theorems.hex_58.hex_56.Thm_GlobalTheory_KZ_ESFun_jTr
import Theorems.hex_10.hex_d0.Thm_GlobalTheory_KZ_ESFun_rootLift
import Theorems.hex_9b.hex_5a.Thm_GlobalTheory_KZ_ESFun_prod_mem_Un
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_92.hex_56.Thm_GlobalTheory_KZ_UnClosure_inv_mem
import Theorems.hex_0e.hex_d0.Thm_GlobalTheory_KZ_UnClosure_mul_mem
import Theorems.hex_4f.hex_92.Thm_GlobalTheory_KZ_UnClosure_pow_mem
import Theorems.hex_ea.hex_8f.Thm_GlobalTheory_KZ_UnClosure_val_eq_one_of_pow
import Theorems.hex_7e.hex_93.Thm_GlobalTheory_LthPowRed_val_eq_one_of_pow
import Theorems.hex_3c.hex_fc.Thm_GlobalTheory_T_exists_valuationSubring_gauss_modularFunction
import Theorems.hex_91.hex_21.Thm_GlobalTheory_T_modularTower_units_finite_mod_powers_at_level
import Theorems.hex_9e.hex_15.Thm_GlobalTheory_T_nonLthPower_reduction_almost_all_primes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ESFun
namespace GlobalTheory.KZ.ESFun
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l : ℕ) [Fact l.Prime] (M n : ℕ) (f : X.Kˣ), 0 < M → l ∣ M → f ∈ X.Un (l ^ n) → (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (f : X.K) = f) → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ s : Ω ≃ₐ[ℚ] Ω, FrobAt q s → ∀ σ : SL(2, ℤ), ((en σ 0 1 : ZMod M) = 0 ∧ (en σ 1 0 : ZMod M) = 0 ∧ (en σ 1 1 : ZMod M) = q) → ∃ g : X.Kˣ, (∏ j ∈ Finset.range q, X.sl (toGQ !![1, (j * M : ℤ); 0, (q : ℤ)]) (f : X.K)) * X.sl (toGQ ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K) = X.gal s (f : X.K) * (X.gal s.symm (X.sl (ofSL σ) (f : X.K))) ^ q * (g : X.K) ^ (l ^ n) := by
  intro Ω _ _ _ ε X hε hj l hl M n f hM hlM hfU hfM
  classical
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := algebraRat.charZero Ω
  haveI : @Algebra.IsAlgebraic ℚ Ω _ _ DivisionRing.toRatAlgebra := by
    convert (IsAlgClosure.isAlgebraic : Algebra.IsAlgebraic ℚ Ω)
    exact Subsingleton.elim _ _
  have hl' : l.Prime := hl.out
  have hlpos : 0 < l := hl'.pos
  obtain ⟨L, hL, hjL, hfd⟩ := finLev ε X hε hj M hM
  have htr : Transcendental Ω (⟨X.jK, hjL⟩ : L) := by
    intro halg
    exact jTr X (by simpa using halg.algHom L.val)
  obtain ⟨R, hR⟩ := GlobalTheory.T.modularTower_units_finite_mod_powers_at_level ε X hε hj M (l ^ n) hM (pow_pos hlpos n)
  have key : ∀ r : X.Kˣ, ∃ S : Finset ℕ, (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (r : X.K) = r) →
      (¬ ∃ c : Ω, c ≠ 0 ∧ ∃ u : X.Kˣ, (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (u : X.K) = u) ∧
        (r : X.K) = algebraMap Ω X.K c * (u : X.K) ^ (l ^ n)) →
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring Ω, ((q : ℕ) : Ω) ∈ V.nonunits →
      ∀ W : ValuationSubring X.K, (∀ a : Ω, algebraMap Ω X.K a ∈ W ↔ a ∈ V) →
      (∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ V) → (∃ i, P.coeff i ∈ V ∧ P.coeff i ≠ 0 ∧ (P.coeff i)⁻¹ ∈ V) →
        W.valuation (Polynomial.aeval X.jK P) = 1) →
      ∀ h : X.K, h ∈ L → h ≠ 0 → ∀ C : Ω, C ≠ 0 →
        ¬ W.valuation (algebraMap Ω X.K C * (r : X.K) * h ^ (l ^ n) - 1) < 1 := by
    intro r
    by_cases hr : (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (r : X.K) = r) ∧
        ¬ ∃ c : Ω, c ≠ 0 ∧ ∃ u : X.Kˣ, (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (u : X.K) = u) ∧
          (r : X.K) = algebraMap Ω X.K c * (u : X.K) ^ (l ^ n)
    swap
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
    obtain ⟨hrM, hng⟩ := hr
    have hrL : (r : X.K) ∈ L := (hL _).2 hrM
    let Pa : ℕ → Prop := fun a => ∃ c : Ω, c ≠ 0 ∧ ∃ z : L, z ≠ 0 ∧
      (r : X.K) = algebraMap Ω X.K c * ((z : L) : X.K) ^ (l ^ a)
    have hP0 : Pa 0 := ⟨1, one_ne_zero, ⟨r, hrL⟩, by
        intro h; exact r.ne_zero (by simpa using congrArg Subtype.val h), by simp⟩
    have hPa : Pa (Nat.findGreatest Pa n) := Nat.findGreatest_spec (Nat.zero_le n) hP0
    have han : Nat.findGreatest Pa n ≤ n := Nat.findGreatest_le n
    have hmax : ¬ Pa (Nat.findGreatest Pa n + 1) ∨ n < Nat.findGreatest Pa n + 1 := by
      by_cases h : Nat.findGreatest Pa n + 1 ≤ n
      · exact Or.inl (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h)
      · exact Or.inr (by omega)
    generalize Nat.findGreatest Pa n = a at hPa han hmax
    obtain ⟨c1, hc1, z, hz, hrz⟩ := hPa
    have hlt : a < n := by
      rcases lt_or_eq_of_le han with h | h
      · exact h
      · exfalso; apply hng
        refine ⟨c1, hc1, Units.mk0 ((z : L) : X.K) (by simpa using hz), ?_, ?_⟩
        · exact (hL _).1 z.2
        · rw [← h]; simpa using hrz
    have hzl : ∀ u : L, u ^ l ≠ z := by
      intro u hu
      have hu0 : u ≠ 0 := by
        rintro rfl; exact hz (by rw [← hu, zero_pow hl'.ne_zero])
      have hPa1 : Pa (a + 1) := ⟨c1, hc1, u, hu0, by
        rw [hrz, ← hu]; push_cast; rw [← pow_mul, pow_succ, mul_comm l]⟩
      rcases hmax with h | h
      · exact h hPa1
      · omega
    obtain ⟨S, hS⟩ := GlobalTheory.T.nonLthPower_reduction_almost_all_primes (F := Ω) (K := L) (⟨X.jK, hjL⟩ : L) htr hfd l hl' z hzl
    refine ⟨S, fun _ _ q hq hqS V hqV W hWa hWb h hhL hh0 C hC hv => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, n = a + k + 1 := ⟨n - a - 1, by omega⟩
    have e1 : l ^ n = l ^ (k + 1) * l ^ a := by rw [← pow_add]; congr 1; omega
    let φ : L →+* X.K := algebraMap L X.K
    have hWLa : ∀ b : Ω, algebraMap Ω L b ∈ W.comap φ ↔ b ∈ V := fun b => by
      rw [ValuationSubring.mem_comap]; exact hWa b
    have hWLb : ∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ V) → (∃ i, P.coeff i ∈ V ∧ P.coeff i ≠ 0 ∧ (P.coeff i)⁻¹ ∈ V) →
        (W.comap φ).valuation (Polynomial.aeval (⟨X.jK, hjL⟩ : L) P) = 1 := by
      intro P h1 h2
      rw [comap_eq_one]
      have e2 : φ (Polynomial.aeval (⟨X.jK, hjL⟩ : L) P) = Polynomial.aeval X.jK P := by
        have := Polynomial.aeval_algHom_apply L.val (⟨X.jK, hjL⟩ : L) P
        show ((Polynomial.aeval (⟨X.jK, hjL⟩ : L) P : L) : X.K) = _
        simpa using this.symm
      rw [e2]; exact hWb P h1 h2
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (C * c1) (pow_pos hlpos a)
    have hx : W.valuation ((algebraMap Ω X.K e * ((z : L) : X.K) * h ^ (l ^ (k + 1))) ^ (l ^ a) - 1) < 1 := by
      have e3 : (algebraMap Ω X.K e * ((z : L) : X.K) * h ^ (l ^ (k + 1))) ^ (l ^ a)
          = algebraMap Ω X.K C * (r : X.K) * h ^ (l ^ n) := by
        rw [e1, hrz, mul_pow, mul_pow, ← map_pow, he, ← pow_mul, map_mul]; ring
      rw [e3]; exact hv
    obtain ⟨ζ, hζ, hv2⟩ := rootLift (Ω := Ω) W _ (l ^ a) (pow_pos hlpos a) hx
    obtain ⟨e₁, he₁⟩ := IsAlgClosed.exists_pow_nat_eq e hlpos
    have he₁0 : e₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow hl'.ne_zero] at he₁
      rw [← he₁, zero_pow (pow_pos hlpos a).ne'] at he
      exact mul_ne_zero hC hc1 he.symm
    let H : L := ⟨algebraMap Ω X.K e₁ * h ^ (l ^ k), L.mul_mem (L.algebraMap_mem e₁) (pow_mem hhL _)⟩
    have hH0 : H ≠ 0 := by
      intro h0
      have := congrArg Subtype.val h0
      simp only [H, IntermediateField.coe_zero] at this
      rcases mul_eq_zero.1 this with h5 | h5
      · exact he₁0 (by simpa using h5)
      · exact hh0 (pow_eq_zero_iff (pow_pos hlpos k).ne' |>.1 h5)
    have hζ1 : V.valuation ζ = 1 :=
      UnClosure.val_eq_one_of_pow V ζ (l ^ a) (pow_pos hlpos a) (by rw [hζ, map_one])
    have hζ0 : ζ ≠ 0 := by
      rintro rfl; rw [zero_pow (pow_pos hlpos a).ne'] at hζ; exact zero_ne_one hζ
    have hζV : ζ ∈ V := (V.valuation_le_one_iff _).1 hζ1.le
    have hζV' : ζ⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hζ1, inv_one])
    apply hS q hq hqS V hqV (W.comap φ) ⟨hWLa, fun P h1 h2 => hWLb P h1 (by obtain ⟨i, hi⟩ := h2; exact ⟨i, by tauto⟩)⟩ H ζ hH0 hζ0 hζV hζV'
    rw [comap_lt_one]
    convert hv2 using 2
    simp only [φ, H, map_sub, map_mul, map_pow]
    show ((z : L) : X.K) * (algebraMap Ω X.K e₁ * h ^ (l ^ k)) ^ l - algebraMap Ω X.K ζ = _
    rw [mul_pow, ← map_pow, he₁, ← pow_mul, ← pow_succ]; ring
  choose Sr hSr using key
  obtain ⟨SE, hSE⟩ := red1 ε X hε hj M f hM hfM
  refine ⟨SE ∪ M.primeFactors ∪ R.biUnion Sr, ?_⟩
  intro q hq hqS s hs σ hσ
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hqS
  obtain ⟨⟨hqE, hqM⟩, hqR⟩ := hqS
  have hcop : Nat.Coprime q M := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd; exact hqM (Nat.mem_primeFactors.2 ⟨hq, hd, hM.ne'⟩)
  obtain ⟨V, hqV, hsV⟩ := hs
  have hsymm := frob_symm q hq.pos s V hsV
  have hV' : ∀ x ∈ V, s x ∈ V ∧ s.symm x ∈ V ∧ V.valuation (s x - x ^ q) < 1 :=
    fun x hx => ⟨(hsV x hx).1, hsymm x hx, (hsV x hx).2⟩
  obtain ⟨W, hWa, hWb, hWc⟩ := GlobalTheory.T.exists_valuationSubring_gauss_modularFunction ε X hε hj q hq V hqV
  obtain ⟨κ, hκ, hred⟩ := hSE q hq hqE V s hqV hV' σ hσ W hWa hWc
  have hU := unMap ε X hε hj (l ^ n) f hfU
  have hne : ∀ g : GQ, X.sl g (f : X.K) ≠ 0 := fun g => (map_ne_zero (X.sl g)).2 f.ne_zero
  have hσU : Units.mk0 _ (hne (ofSL σ)) ∈ X.Un (l ^ n) := hU.1 _ _ rfl
  have hne2 : X.gal s.symm (X.sl (ofSL σ) (f : X.K)) ≠ 0 := (map_ne_zero (X.gal s.symm)).2 (hne _)
  have hne3 : X.gal s (f : X.K) ≠ 0 := (map_ne_zero (X.gal s)).2 f.ne_zero
  let PU : X.Kˣ := (∏ j ∈ Finset.range q, Units.mk0 _ (hne (toGQ !![1, (j * M : ℤ); 0, (q : ℤ)]))) *
    Units.mk0 _ (hne (toGQ ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])))
  let BU : X.Kˣ := Units.mk0 _ hne3 * (Units.mk0 _ hne2) ^ q
  have hPU : PU ∈ X.Un (l ^ n) :=
    UnClosure.mul_mem X _ _ _ (prod_mem_Un X _ _ _ fun j _ => hU.1 _ _ rfl) (hU.1 _ _ rfl)
  have hBU : BU ∈ X.Un (l ^ n) :=
    UnClosure.mul_mem X _ _ _ (hU.2 _ _ rfl)
      (UnClosure.pow_mem X _ _ _ ((unMap ε X hε hj (l ^ n) _ hσU).2 s.symm _ rfl))
  have hPv : (PU : X.K) = (∏ j ∈ Finset.range q, X.sl (toGQ !![1, (j * M : ℤ); 0, (q : ℤ)]) (f : X.K)) *
      X.sl (toGQ ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K) := by
    simp only [PU, Units.val_mul, Units.coe_prod, Units.val_mk0]
  have hBv : (BU : X.K) = X.gal s (f : X.K) * (X.gal s.symm (X.sl (ofSL σ) (f : X.K))) ^ q := by
    simp only [BU, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
  let rU : X.Kˣ := PU * BU⁻¹
  have hrUn : rU ∈ X.Un (l ^ n) := UnClosure.mul_mem X _ _ _ hPU (UnClosure.inv_mem X _ _ hBU)
  have hrv : (rU : X.K) = (PU : X.K) / (BU : X.K) := by
    simp only [rU, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  have hrM : ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (rU : X.K) = rU := by
    intro γ hγ
    rw [hrv, hPv, hBv, map_div₀, levKron X M q σ (f : X.K) hM hq hcop hfM hσ γ hγ, map_mul, map_pow,
      levGal X M s (f : X.K) hM hfM γ hγ, levGal X M s.symm _ hM (lev_sl X M σ _ hfM) γ hγ]
  obtain ⟨r0, hr0R, g, hgM, c, hc, hrep⟩ := hR rU hrUn hrM
  have hr0M : ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (r0 : X.K) = r0 := by
    intro γ hγ
    have e : (r0 : X.K) = (rU : X.K) / ((g : X.K) ^ (l ^ n) * algebraMap Ω X.K c) := by
      have hc0 : algebraMap Ω X.K c ≠ 0 := by simpa using hc
      rw [hrep, mul_assoc, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ g.ne_zero) hc0), mul_one]
    rw [e, map_div₀, map_mul, map_pow, AlgEquiv.commutes, hrM γ hγ, hgM γ hγ]
  have hB0 : (BU : X.K) ≠ 0 := BU.ne_zero
  by_cases hgood : ∃ c' : Ω, c' ≠ 0 ∧ ∃ u : X.Kˣ, (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) (u : X.K) = u) ∧
      (r0 : X.K) = algebraMap Ω X.K c' * (u : X.K) ^ (l ^ n)
  · obtain ⟨c', hc', u, -, hr0u⟩ := hgood
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c' * c) (pow_pos hlpos n)
    have hd0 : d ≠ 0 := by
      rintro rfl; rw [zero_pow (pow_pos hlpos n).ne'] at hd; exact mul_ne_zero hc' hc hd.symm
    refine ⟨Units.mk0 (algebraMap Ω X.K d * (u : X.K) * (g : X.K))
      (mul_ne_zero (mul_ne_zero (by simpa using hd0) u.ne_zero) g.ne_zero), ?_⟩
    rw [← hPv, ← hBv]
    calc (PU : X.K) = (BU : X.K) * ((PU : X.K) / (BU : X.K)) := (mul_div_cancel₀ _ hB0).symm
      _ = _ := by
        rw [← hrv, hrep, hr0u, Units.val_mk0, mul_pow, mul_pow, ← map_pow, hd, map_mul]; ring
  · exfalso
    refine hSr r0 hr0M hgood q hq (hqR r0 hr0R) V hqV W hWa (fun P h1 h2 => hWb P h1 (by obtain ⟨i, hi⟩ := h2; exact ⟨i, by tauto⟩)) (g : X.K) ((hL _).2 hgM) g.ne_zero (κ * c)
      (mul_ne_zero hκ hc) ?_
    have e : algebraMap Ω X.K (κ * c) * (r0 : X.K) * (g : X.K) ^ (l ^ n) =
        algebraMap Ω X.K κ * ((PU : X.K) / (BU : X.K)) := by
      rw [← hrv, hrep, map_mul]; ring
    rw [e, hPv, hBv, ← mul_div_assoc]
    exact hred
end GlobalTheory.KZ.ESFun

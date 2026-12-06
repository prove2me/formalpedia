-- Prove2me | solution 1 for GlobalTheory.KZ.ES.eichlerShimura_unit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:15:04.494401+00:00
-- url     : https://prove2.me/submissions/0c2c047d-f810-4f7e-923a-e249bbf13b68

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OverAffineJLineComapSlGal
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceModularFunctionTowerLevelStatement
import Definitions.hex_1f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimesStatement
import Definitions.hex_c3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemGammaOfMul
import Definitions.hex_4a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDomGauss
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerFunctionUniformExceptionalPr
import Theorems.hex_e3.hex_c8.Thm_GlobalTheory_KZ_Betti_toGQ_sl
import Theorems.hex_32.hex_20.Thm_GlobalTheory_KZ_ES_Ues_const_mem_un
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_KZ_ES_Ues_lev_const
import Theorems.hex_4a.hex_d9.Thm_GlobalTheory_KZ_ES_Ues_lev_div
import Theorems.hex_db.hex_56.Thm_GlobalTheory_KZ_ES_Ues_lev_gal
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_KZ_ES_Ues_lev_mul
import Theorems.hex_74.hex_37.Thm_GlobalTheory_KZ_ES_Ues_lev_pow
import Theorems.hex_da.hex_b7.Thm_GlobalTheory_KZ_ES_Ues_lev_sl
import Theorems.hex_a7.hex_97.Thm_GlobalTheory_KZ_ES_Ues_toGQ_mul
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_KZ_ES_Ues_val_mul_sub_one
import Theorems.hex_d9.hex_52.Thm_GlobalTheory_KZ_ES_exists_dom_gauss
import Theorems.hex_3a.hex_8e.Thm_GlobalTheory_KZ_ES_lev_heckeProd
import Theorems.hex_8d.hex_a3.Thm_GlobalTheory_KZ_KmapA_un_map
import Theorems.hex_79.hex_59.Thm_GlobalTheory_KZ_Tower_overY_comap_sl_gal
import Theorems.hex_98.hex_01.Thm_GlobalTheory_KZ_UnClosure_un_closure
import Theorems.hex_96.hex_ac.Thm_GlobalTheory_T_isPow_of_gauss_valuation_congr_one_almost_all_primes
import Theorems.hex_19.hex_35.Thm_GlobalTheory_T_kronecker_congruence_modularFunctionTower_level
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory.KZ.ES.Ues
theorem solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l M₀ : ℕ), l.Prime → 0 < M₀ → l ∣ M₀ → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω), FrobV V q s → ∀ (n k : ℕ) (f : X.Kˣ), f ∈ X.Un (l ^ n) → Lev X (M₀ * l ^ k) f → ∀ γ : SL(2, ℤ), DiagMod (M₀ * l ^ k) q γ → ∃ g : X.Kˣ, Nq X (M₀ * l ^ k) q f * X.sl (toGQ ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K) = X.gal s (f : X.K) * (X.gal s.symm (X.sl (ofSL γ) (f : X.K))) ^ q * (g : X.K) ^ (l ^ n) := by
  intro Ω _ _ _ ε X hhol l M₀ hl hM₀ hlM
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨S₁, hS₁⟩ := GlobalTheory.T.kronecker_congruence_modularFunctionTower_level ε X hhol l M₀ hl hM₀
  obtain ⟨S₂, hS₂⟩ := GlobalTheory.T.isPow_of_gauss_valuation_congr_one_almost_all_primes ε X hhol l M₀ hl hM₀ hlM
  refine ⟨S₁ ∪ S₂ ∪ M₀.primeFactors, ?_⟩
  intro q hq hqS V s hFrob n k f hf hlev γ hγ
  simp only [Finset.mem_union, not_or] at hqS
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hqS
  have hqM₀ : Nat.Coprime q M₀ :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => hq3 (Nat.mem_primeFactors.2 ⟨hq, h, hM₀.ne'⟩)
  have hqM : Nat.Coprime q (M₀ * l ^ k) :=
    Nat.Coprime.mul_right hqM₀ (Nat.Coprime.pow_right k (Nat.Coprime.coprime_dvd_right hlM hqM₀))
  have hM : 0 < M₀ * l ^ k := Nat.mul_pos hM₀ (pow_pos hl.pos k)
  obtain ⟨W, hDom, hGauss⟩ := GlobalTheory.KZ.ES.exists_dom_gauss ε X V
  have hY := Tower.overY_comap_sl_gal ε X ε.injective hhol
  obtain ⟨hU1, hUmul, hUinv, -, -, hUpow, -⟩ := UnClosure.un_closure ε X ε.injective hhol (l ^ n)
  have hsl : ∀ (g : GQ) (u : X.Kˣ), u ∈ X.Un (l ^ n) → ∃ v ∈ X.Un (l ^ n), (v : X.K) = X.sl g u := fun g u hu =>
    ⟨_, KmapA.un_map X (X.sl g).toRingEquiv (fun W hW => (hY W hW).1 g) _ u hu, rfl⟩
  have hgal : ∀ (t : Ω ≃ₐ[ℚ] Ω) (u : X.Kˣ), u ∈ X.Un (l ^ n) → ∃ v ∈ X.Un (l ^ n), (v : X.K) = X.gal t u :=
    fun t u hu => ⟨_, KmapA.un_map X (X.gal t) (fun W hW => (hY W hW).2 t) _ u hu, rfl⟩
  obtain ⟨f', hf', ef'⟩ := hsl (ofSL γ) f hf
  have hlev' : Lev X (M₀ * l ^ k) (f' : X.K) := ef' ▸ lev_sl hlev γ
  obtain ⟨c₁, hc₁⟩ := (hS₁ q hq hq1 V s hFrob W hDom k f f.ne_zero hlev).1
  obtain ⟨c₂, hc₂⟩ := (hS₁ q hq hq1 V s hFrob W hDom k f' f'.ne_zero hlev').2
  have hc₁0 : c₁ ≠ 0 := by rintro rfl; simp at hc₁
  have hc₂0 : c₂ ≠ 0 := by rintro rfl; simp at hc₂
  have hc : algebraMap Ω X.K (c₁ * c₂) ≠ 0 := (_root_.map_ne_zero _).2 (mul_ne_zero hc₁0 hc₂0)
  have hsplit : X.sl (toGQ ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) (f : X.K) =
      X.sl (toGQ !![(q : ℤ), 0; 0, 1]) (f' : X.K) := by
    rw [toGQ_mul _ _ (by rw [γ.det_coe]; exact one_pos) (by simp [Matrix.det_fin_two, hq.pos]), Betti.toGQ_sl,
      X.sl_mul, ef']
  have hnlev := GlobalTheory.KZ.ES.lev_heckeProd ε X _ q f γ hM hq hqM hlev hγ
  obtain ⟨N, hN, eN⟩ : ∃ v ∈ X.Un (l ^ n), (v : X.K) = Nq X (M₀ * l ^ k) q f := by
    unfold Nq
    refine Finset.prod_induction _ (fun x => ∃ v ∈ X.Un (l ^ n), (v : X.K) = x) ?_ ⟨1, hU1, rfl⟩
      (fun j _ => hsl _ f hf)
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, hUmul a b ha hb, rfl⟩
  obtain ⟨T, hT, eT⟩ := hsl (toGQ !![(q : ℤ), 0; 0, 1]) f' hf'
  obtain ⟨A, hA, eA⟩ := hgal s f hf
  obtain ⟨B, hB, eB⟩ := hgal s.symm f' hf'
  have hAl : Lev X (M₀ * l ^ k) (A : X.K) := eA ▸ lev_gal hM hlev s
  have hBl : Lev X (M₀ * l ^ k) (B : X.K) := eB ▸ lev_gal hM hlev' s.symm
  rw [hsplit, ← eN, ← eT] at hnlev
  rw [hsplit, ← eN, ← eT, ← ef', ← eA, ← eB]
  rw [← eN, ← eA] at hc₁
  rw [← eT, ← eB] at hc₂
  have eU : ((Units.mk0 _ hc * (N * T) * (A * B ^ q)⁻¹ : X.Kˣ) : X.K) =
      algebraMap Ω X.K (c₁ * c₂) * (N * T) / (A * B ^ q) := by
    simp [div_eq_mul_inv]
  obtain ⟨g, hg⟩ := hS₂ q hq hq2 V hFrob.1 W hGauss n k (Units.mk0 _ hc * (N * T) * (A * B ^ q)⁻¹)
    (hUmul _ _ (hUmul _ _ (const_mem_un X _ hc) (hUmul _ _ hN hT)) (hUinv _ (hUmul _ _ hA (hUpow q _ hB))))
    (by rw [eU]; exact lev_div (lev_mul (lev_const X _ _) hnlev) (lev_mul hAl (lev_pow hBl q)))
    (by
      rw [eU]
      convert val_mul_sub_one W hc₁ hc₂ using 3
      rw [map_mul]; ring)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (c₁ * c₂)⁻¹ (pow_pos hl.pos n)
  have hb0 : algebraMap Ω X.K b ≠ 0 := by
    refine (_root_.map_ne_zero _).2 ?_
    rintro rfl
    rw [zero_pow (pow_pos hl.pos n).ne'] at hb
    exact inv_ne_zero (mul_ne_zero hc₁0 hc₂0) hb.symm
  refine ⟨Units.mk0 _ hb0 * g, ?_⟩
  have hg' := congrArg (fun u : X.Kˣ => (u : X.K)) hg
  simp only [eU, Units.val_pow_eq_pow_val] at hg'
  rw [Units.val_mul, Units.val_mk0, mul_pow, ← map_pow, hb, ← hg', map_inv₀]
  have hA0 := A.ne_zero
  have hB0 := B.ne_zero
  field_simp

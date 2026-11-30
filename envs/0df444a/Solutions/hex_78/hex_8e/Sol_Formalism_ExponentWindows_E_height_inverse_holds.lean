-- Prove2me | solution 1 for Formalism.ExponentWindows.E.height_inverse_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:33.661873+00:00
-- url     : https://prove2.me/submissions/dee83944-f76c-433c-8d10-9527cda2b88e

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_6b.hex_d0.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_fr_exists
import Theorems.hex_b2.hex_ba.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_fr_sub
import Theorems.hex_6e.hex_1c.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_uniq_tw
import Theorems.hex_55.hex_ff.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_semilinearMatrixLattice_gamma
import Theorems.hex_69.hex_50.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_semilinearMatrixLattice_regular
import Theorems.hex_a2.hex_30.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hhA_le
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm
import Theorems.hex_ab.hex_29.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___lc_dca7a85df204


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
namespace Formalism.ExponentWindows.E
theorem _root_.solution : HinvOf := by
  intro O _ B u₁ n _ M V _ _ L i r e hℓ hE h9 he m₀
  have heN : ∀ k, e k ∈ L.N i := fun k => by
    rw [← he]; exact Submodule.subset_span ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨0, 0, fun _ => 0, fun _ => 0, fun _ _ => 0, e, fun t ht => by omega, fun k => ?_, ?_⟩
    · refine ⟨heN k, by simp, ?_⟩
      exact mem_sm.2 ⟨_, sm_le _ _ (h9 i _ (heN k)), by simp⟩
    · exact mem_sm.2 ⟨e m₀, heN m₀, by simp⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩

  have hG : ∀ m, ∃ g : Fin r → PowerSeries O,
      L.γ i (e m) = e m + (X : PowerSeries O) • ∑ l, g l • e l := by
    intro m
    obtain ⟨x, hx, hxe⟩ := mem_sm.1 (h9 i _ (heN m))
    rw [← he] at hx
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    exact ⟨g, by rw [hg, hxe]; abel⟩
  choose G₁ hG₁ using hG
  set Gm : Matrix (Fin r) (Fin r) (PowerSeries O) := 1 + (X : PowerSeries O) • Matrix.of G₁ with hGm
  have hdet : IsUnit Gm.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : (constantCoeff (R := O)).mapMatrix Gm = 1 := by
      rw [hGm, map_add, map_one]
      ext a b
      simp
    have h2 := RingHom.map_det (constantCoeff (R := O)) Gm
    rw [h1, Matrix.det_one] at h2
    rw [h2]
    exact isUnit_one
  set Gi := Gm⁻¹ with hGi
  have hm1 : Gm * Gi = 1 := Matrix.mul_nonsing_inv _ hdet
  have hm2 : Gi * Gm = 1 := Matrix.nonsing_inv_mul _ hdet
  have hGiQ : Gi = 1 - (X : PowerSeries O) • (Gi * Matrix.of G₁) := by
    have : Gi * Gm = Gi + (X : PowerSeries O) • (Gi * Matrix.of G₁) := by
      rw [hGm, mul_add, mul_one, Matrix.mul_smul]
    rw [hm2] at this
    rw [this]
    abel
  have hXγ : X ∣ B.γ X := by
    obtain ⟨a, ha⟩ := hE.1
    exact ⟨_, ha⟩
  have h9' := semilinearMatrixLattice_regular (B := B) hXγ n hGiQ
  set K := hhA B.ℓ k with hK

  have hY : ∀ k₀ : Fin r, ∃ dY : ℕ → Fin r → PowerSeries O, ∃ τ : Fin r → PowerSeries O,
      ∀ m, B.γ (fr B k (bv O k₀) dY m) = fr B k (bv O k₀) dY m +
        X * ∑ l, G₁ m l * fr B k (bv O k₀) dY l + X ^ (k + 1) * τ m := by
    intro k₀
    obtain ⟨dY, -, hd⟩ := fr_exists (semilinearMatrixLattice B n Gi) hE h9' i (e := bv O k₀) Submodule.mem_top k
    obtain ⟨τ, -, hτ⟩ := mem_sm.1 hd
    set Y := fr B k (bv O k₀) dY with hYdef
    rw [semilinearMatrixLattice_gamma] at hτ
    refine ⟨dY, Gm.mulVec τ, fun m => ?_⟩
    have h1 : Gm.mulVec ((X : PowerSeries O) ^ (k + 1) • τ) = (fun m => B.γ (Y m)) - Gm.mulVec Y := by
      rw [hτ, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hm1, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at h1
    have h2 := congrFun h1 m
    have h3 : Gm.mulVec Y m = Y m + X * ∑ l, G₁ m l * Y l := by
      rw [hGm, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp [Matrix.mulVec, dotProduct]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2
    rw [h3] at h2
    linear_combination -h2
  choose dY τ hYτ using hY
  set Y : Fin r → Fin r → PowerSeries O := fun k₀ => fr B k (bv O k₀) (dY k₀) with hYdef

  have hD : ∀ k₀ : Fin r, ∃ dD : ℕ → V, (∀ t, dD t ∈ L.N i) ∧
      L.γ i (fr B k (e k₀) dD) - fr B k (e k₀) dD ∈ sm (X ^ (k + 1)) (L.N i) :=
    fun k₀ => fr_exists L hE h9 i (heN k₀) k
  choose dD hdD hγD using hD
  set D : Fin r → V := fun k₀ => fr B k (e k₀) (dD k₀) with hDdef
  have hDX : ∀ k₀, D k₀ - B.lc ^ K • e k₀ ∈ sm X (L.N i) := fun k₀ => fr_sub k (e k₀) (hdD k₀)
  have hDN : ∀ k₀, D k₀ ∈ L.N i := fun k₀ => by
    have := (L.N i).add_mem (sm_le _ _ (hDX k₀)) ((L.N i).smul_mem (B.lc ^ K) (heN k₀))
    simpa using this
  have hYX : ∀ k₀ m, ∃ t, Y k₀ m = B.lc ^ K * bv O k₀ m + X * t := by
    intro k₀ m
    obtain ⟨t, -, ht⟩ := mem_sm.1 (fr_sub (B := B) k (bv O k₀) (d := dY k₀)
      (S := ⊤) (fun _ => Submodule.mem_top))
    refine ⟨t m, ?_⟩
    have := congrFun ht m
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
    change fr B k (bv O k₀) (dY k₀) m = _
    linear_combination -this
  set nn : Fin r → V := fun m => ∑ k₀, Y k₀ m • D k₀ with hnn
  set δ : Fin r → V := fun m => B.lc ^ (K + K) • e m - nn m with hδ
  have hδ1 : ∀ m, δ m ∈ sm X (L.N i) := by
    intro m
    choose t ht using fun k₀ => hYX k₀ m
    have : δ m = -(B.lc ^ K • (D m - B.lc ^ K • e m)) -
        (X : PowerSeries O) • ∑ k₀, t k₀ • D k₀ := by
      simp only [hδ, hnn, ht, add_smul, Finset.sum_add_distrib, bv, mul_ite, mul_one, mul_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.smul_sum,
        smul_smul, pow_add, smul_sub]
      abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ (hDX m)))
      (smul_mem_sm _ (Submodule.sum_mem _ fun k₀ _ => Submodule.smul_mem _ _ (hDN k₀)))
  have hδ2 : ∀ m, L.γ i (δ m) - (δ m + (X : PowerSeries O) • ∑ l, G₁ m l • δ l) ∈
      sm (X ^ (k + 1)) (L.N i) := by
    intro m
    have hρ : ∀ k₀, ∃ ρ ∈ L.N i, L.γ i (D k₀) = D k₀ + (X : PowerSeries O) ^ (k + 1) • ρ := by
      intro k₀
      obtain ⟨ρ, hρ, hρe⟩ := mem_sm.1 (hγD k₀)
      exact ⟨ρ, hρ, by rw [hρe]; abel⟩
    choose ρ hρN hρe using hρ
    have hn : L.γ i (nn m) = nn m + (X : PowerSeries O) • ∑ l, G₁ m l • nn l +
        (X : PowerSeries O) ^ (k + 1) • ∑ k₀, (τ k₀ m • D k₀ + B.γ (Y k₀ m) • ρ k₀) := by
      have hsw : ∑ l, G₁ m l • nn l = ∑ k₀, (∑ l, G₁ m l * Y k₀ l) • D k₀ := by
        simp only [hnn, Finset.smul_sum, Finset.sum_smul, smul_smul]
        exact Finset.sum_comm
      rw [hsw, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, map_sum]
      refine Finset.sum_congr rfl fun k₀ _ => ?_
      have := hYτ k₀ m
      change B.γ (Y k₀ m) = Y k₀ m + X * ∑ l, G₁ m l * Y k₀ l + X ^ (k + 1) * τ k₀ m at this
      have h5 : B.γ (Y k₀ m) • D k₀ = Y k₀ m • D k₀ +
          (X : PowerSeries O) • (∑ l, G₁ m l * Y k₀ l) • D k₀ +
          (X : PowerSeries O) ^ (k + 1) • τ k₀ m • D k₀ := by
        rw [this, add_smul, add_smul, mul_smul, mul_smul]
      rw [L.γ_semi, hρe, smul_add, h5, smul_add, smul_comm (B.γ (Y k₀ m))]
      abel
    have he' : L.γ i (B.lc ^ (K + K) • e m) = B.lc ^ (K + K) • e m +
        (X : PowerSeries O) • ∑ l, G₁ m l • B.lc ^ (K + K) • e l := by
      rw [γ_lc, hG₁, smul_add, smul_comm _ X, Finset.smul_sum]
      have hc : ∀ l, G₁ m l • B.lc ^ (K + K) • e l = B.lc ^ (K + K) • G₁ m l • e l :=
        fun l => smul_comm _ _ _
      simp only [hc]
    have : L.γ i (δ m) - (δ m + (X : PowerSeries O) • ∑ l, G₁ m l • δ l) =
        (X : PowerSeries O) ^ (k + 1) • (-∑ k₀, (τ k₀ m • D k₀ + B.γ (Y k₀ m) • ρ k₀)) := by
      simp only [hδ]
      rw [map_sub, hn, he']
      simp only [smul_sub, Finset.sum_sub_distrib, smul_neg]
      abel
    rw [this]
    refine smul_mem_sm _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun k₀ _ => ?_))
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hDN k₀)) (Submodule.smul_mem _ _ (hρN k₀))
  obtain ⟨K', hK'⟩ := uniq_tw L hE h9 i G₁ (k + 1) δ hδ1 hδ2
  refine ⟨K, K + K', hhA B.ℓ, fun t => K - hhA B.ℓ t,
    fun t k₀ => if t = 0 then bv O k₀ m₀ else dY k₀ t m₀, fun k₀ => B.lc ^ K' • D k₀, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, hhA_le _ hℓ t⟩
    have : hhA B.ℓ t ≤ K := by
      have hmono : Monotone (hhA B.ℓ) := monotone_nat_of_le_succ fun a => by
        rw [hhA]; omega
      exact hmono (by omega)
    change hhA B.ℓ t + (K - hhA B.ℓ t) = K
    omega
  · intro k₀
    refine ⟨Submodule.smul_mem _ _ (hDN k₀), ?_, ?_⟩
    · have : B.lc ^ K' • D k₀ - B.lc ^ (K + K') • e k₀ = B.lc ^ K' • (D k₀ - B.lc ^ K • e k₀) := by
        rw [smul_sub, smul_smul, ← pow_add, add_comm K' K]
      rw [this]
      exact Submodule.smul_mem _ _ (hDX k₀)
    · rw [γ_lc, ← smul_sub]
      exact Submodule.smul_mem _ _ (hγD k₀)
  · have hYe : ∀ k₀, ∑ t ∈ Finset.range (k + 1), B.lc ^ (K - hhA B.ℓ t) * X ^ t *
        (if t = 0 then bv O k₀ m₀ else dY k₀ t m₀) = Y k₀ m₀ := by
      intro k₀
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [hYdef, fr, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      · simp [hhA, hK]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have := (Finset.mem_Ico.1 ht).1
        rw [if_neg (by omega)]
    simp only [hYe]
    have : B.lc ^ (K + (K + K')) • e m₀ - ∑ k₀, Y k₀ m₀ • B.lc ^ K' • D k₀ = B.lc ^ K' • δ m₀ := by
      simp only [hδ, hnn, smul_sub, Finset.smul_sum, smul_smul, ← pow_add]
      congr 1
      · congr 2
        omega
      · refine Finset.sum_congr rfl fun k₀ _ => ?_
        rw [mul_comm]
    rw [this]
    exact hK' m₀
end Formalism.ExponentWindows.E

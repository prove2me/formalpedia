-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.finsum_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:53:00.926151+00:00
-- url     : https://prove2.me/submissions/09440999-bc9b-4bc4-a920-f23e091ff9a3

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_2f.hex_fd.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_mul_of_mem_integralGL
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_5f.hex_24.Thm_GroundTheory_Automorphic_Spherical_exists_gMat
import Theorems.hex_b0.hex_7f.Thm_GroundTheory_Automorphic_Spherical_gMat_injective
import Theorems.hex_99.hex_73.Thm_GroundTheory_Automorphic_Spherical_gMat_mem_minusculeSet
import Theorems.hex_1f.hex_9d.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_gMat
import Theorems.hex_59.hex_99.Thm_GroundTheory_Automorphic_Spherical_mul_mem_minusculeSet
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (Φ : GL (Fin n) F → W)
    (hΦ : ∀ g, ∀ k ∈ integralGL F n, Φ (g * k) = Φ g) (r : ℕ) :
    ∑ᶠ c : GL (Fin n) F ⧸ integralGL F n,
        (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • Φ c.out =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ c : Pairs S → 𝓀[F], Φ (gMat S c) := by
  classical
  let D : Finset (Σ S : Finset (Fin n), Pairs S → 𝓀[F]) :=
    ((Finset.univ : Finset (Fin n)).powersetCard r).sigma fun _ => Finset.univ
  let e : (Σ S : Finset (Fin n), Pairs S → 𝓀[F]) → GL (Fin n) F ⧸ integralGL F n :=
    fun x => ((gMat x.1 x.2 : GL (Fin n) F) : GL (Fin n) F ⧸ integralGL F n)
  have hinj : Set.InjOn e D := by
    rintro ⟨S, c⟩ _ ⟨S', c'⟩ _ h
    have hq : ((gMat S c : GL (Fin n) F) : GL (Fin n) F ⧸ integralGL F n) = (gMat S' c' : GL (Fin n) F) := h
    rw [QuotientGroup.eq] at hq
    have hS : S = S' := by
      have h1 := GroundTheory.Automorphic.Iwasawa.iwasawaExponent_mul_of_mem_integralGL F n (gMat S c) hq
      rw [mul_inv_cancel_left, GroundTheory.Automorphic.Spherical.iwasawaExponent_gMat,
        GroundTheory.Automorphic.Spherical.iwasawaExponent_gMat] at h1
      ext i
      have h2 := congrFun h1 i
      simp only [lamS] at h2
      split_ifs at h2 <;> simp_all
    subst hS
    have hc : c = c' := GroundTheory.Automorphic.Spherical.gMat_injective S h
    subst hc
    rfl
  have hsupp : (Function.support fun q : GL (Fin n) F ⧸ integralGL F n =>
      (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) q.out • Φ q.out) ⊆ (D.image e : Set _) := by
    intro q hq
    rw [Function.mem_support] at hq
    have hmem : q.out ∈ minusculeSet F n r := by
      by_contra hn
      apply hq
      rw [Set.indicator_of_notMem hn, zero_smul]
    obtain ⟨S, hS, c, hc⟩ := GroundTheory.Automorphic.Spherical.exists_gMat hmem
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨S, c⟩, ?_, ?_⟩)
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩
    · show ((gMat S c : GL (Fin n) F) : GL (Fin n) F ⧸ integralGL F n) = q
      rw [hc, QuotientGroup.out_eq']
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image hinj, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro c _
  have hSc : S.card = r := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (integralGL F n) (gMat S c)
  have hmem : gMat S c * (k : GL (Fin n) F) ∈ minusculeSet F n r := by
    have := GroundTheory.Automorphic.Spherical.mul_mem_minusculeSet
      (GroundTheory.Automorphic.Spherical.gMat_mem_minusculeSet S c) (one_mem (integralGL F n)) k.2
    rwa [one_mul, hSc] at this
  show (minusculeSet F n r).indicator (fun _ => (1 : ℂ))
      (((gMat S c : GL (Fin n) F) : GL (Fin n) F ⧸ integralGL F n).out) •
      Φ (((gMat S c : GL (Fin n) F) : GL (Fin n) F ⧸ integralGL F n).out) = Φ (gMat S c)
  rw [hk, Set.indicator_of_mem hmem, one_smul, hΦ _ _ k.2]
end GlobalTheory.CompanionTheory.SatakeStable

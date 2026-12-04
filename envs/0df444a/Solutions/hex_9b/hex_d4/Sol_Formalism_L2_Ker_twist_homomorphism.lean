-- Prove2me | solution 1 for Formalism.L2.Ker.twist_homomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:58.628055+00:00
-- url     : https://prove2.me/submissions/71c5f177-0389-455e-b243-e4fd0f4d4cea

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_2f.hex_5a.Thm_Formalism_L2_Ker_mem_of_forall_locP
import Theorems.hex_29.hex_b8.Thm_Formalism_L2_Ker_loc_of_scal
import Theorems.hex_5f.hex_e5.Thm_Formalism_L2_Ker_exists_mult
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution : TwHom := by
  intro E _ _ _ a b AA0 N N' c e hN hc
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc.ne'
  apply le_antisymm
  · intro z hz
    rw [mem_twO] at hz
    apply mem_of_forall_locP
    intro Q
    obtain ⟨s, hs, hsz⟩ := hz Q
    obtain ⟨t, ht, hmul⟩ := exists_mult c hc e Q
    have hcl : perO AA0 N N' ≤ (perO AA0 N (twist₂ N' c e)).comap
        (((algebraMap (𝓞 E) E t * (c : E) ^ e Q) • (LinearMap.id : HomE E a b →ₗ[E] HomE E a b)).restrictScalars (𝓞 E)) := by
      apply Submodule.span_le.2
      rintro _ ⟨r, hr, x, hx, rfl⟩
      show (algebraMap (𝓞 E) E t * (c : E) ^ e Q) • (r • x) ∈ perO AA0 N (twist₂ N' c e)
      rw [smul_comm]
      refine Submodule.subset_span ⟨r, hr, _, ?_, rfl⟩
      intro y hy
      show (algebraMap (𝓞 E) E t * (c : E) ^ e Q) • x y ∈ twist₂ N' c e
      rw [mem_twO]
      intro Q'
      obtain ⟨v, ρ, hv, hρ⟩ := hmul Q'
      rw [smul_smul]
      exact loc_of_scal N' Q' hv hρ (hx y hy)
    have h1 := hcl hsz
    refine ⟨t * s, Q.asIdeal.primeCompl.mul_mem ht hs, ?_⟩
    have h2 : (t * s) • z = (algebraMap (𝓞 E) E t * (c : E) ^ e Q) • (s • (((c : E) ^ e Q)⁻¹ • z)) := by
      rw [← IsScalarTower.algebraMap_smul E (t * s), ← IsScalarTower.algebraMap_smul E s, smul_smul, smul_smul, map_mul]
      congr 1
      have : (c : E) ^ e Q ≠ 0 := zpow_ne_zero _ hcE
      field_simp
    rw [h2]; exact h1
  · apply Submodule.span_le.2
    rintro _ ⟨r, hr, x, hx, rfl⟩
    show r • x ∈ twist₂ (perO AA0 N N') c e
    rw [mem_twO]
    intro Q
    obtain ⟨G, hG⟩ := hN
    have hex : ∀ g ∈ G, ∃ s : 𝓞 E, s ∈ Q.asIdeal.primeCompl ∧ s • (((c : E) ^ e Q)⁻¹ • x g) ∈ N' := by
      intro g hg
      have h1 : x g ∈ twist₂ N' c e := hx g (by rw [← hG]; exact Submodule.subset_span hg)
      exact (mem_twO _ _ _ _).1 h1 Q
    choose! sg hsg hsg' using hex
    refine ⟨∏ g ∈ G, sg g, Submonoid.prod_mem _ hsg, ?_⟩
    have hx' : (∏ g ∈ G, sg g) • (((c : E) ^ e Q)⁻¹ • x) ∈ homO N N' := by
      have hle : N ≤ N'.comap (((∏ g ∈ G, sg g) • (((c : E) ^ e Q)⁻¹ • x)).restrictScalars (𝓞 E)) := by
        rw [← hG]
        apply Submodule.span_le.2
        intro g hg
        show (∏ g ∈ G, sg g) • (((c : E) ^ e Q)⁻¹ • x g) ∈ N'
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem sg hg
        rw [hq, mul_comm, mul_smul]
        exact N'.smul_mem q (hsg' g hg)
      exact fun y hy => hle hy
    have e1 : (∏ g ∈ G, sg g) • (((c : E) ^ e Q)⁻¹ • (r • x)) = r • ((∏ g ∈ G, sg g) • (((c : E) ^ e Q)⁻¹ • x)) := by
      rw [smul_comm _ r x, smul_comm _ r]
    rw [e1]
    exact Submodule.subset_span ⟨r, hr, _, hx', rfl⟩
end Formalism.L2.Ker

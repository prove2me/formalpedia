-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ExtOfEmb.isEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:54:34.256799+00:00
-- url     : https://prove2.me/submissions/8b404c23-9095-47d5-9046-c27caf34d23f

import Mathlib
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_0b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtension
import Theorems.hex_ea.hex_1a.Thm_GlobalTheory_TrueGeo_ExtOfEmb_normAbv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ExtOfEmb
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.ExtOfEmb
theorem _root_.solution (φ : F →+* ℂ_[p]) :
    (NumberField.HeightOneSpectrum.adicAbv F (place φ)).IsEquiv (normAbv φ) := by
  set v := place φ
  have hb := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  show (v.adicAbv hb).IsEquiv (normAbv φ)
  have hφ : ∀ x : 𝓞 F, ‖φ (x : F)‖ ≤ 1 ∧ (‖φ (x : F)‖ < 1 ↔ x ∈ v.asIdeal) :=
    fun x => ⟨norm_int_le φ x, Iff.rfl⟩
  have hd : ∀ d : 𝓞 F, d ∉ v.asIdeal → ‖φ (algebraMap (𝓞 F) F d)‖ = 1 := fun d hd =>
    le_antisymm (hφ d).1 (not_lt.1 fun h => hd ((hφ d).2.1 h))
  have hl : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal := natCast_mem_smallIdeal φ
  have hl0 : algebraMap (𝓞 F) F ((p : ℕ) : 𝓞 F) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine AbsoluteValue.isEquiv_of_lt_one_imp ?_ ?_
  · exact ⟨algebraMap (𝓞 F) F ((p : ℕ) : 𝓞 F), hl0, ((v.adicAbv_coe_lt_one_iff (K := F) hb _).2 hl).ne⟩
  · intro x hx
    obtain ⟨n, d, h | h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (R := 𝓞 F) (K := F) v x
    · have hdv : (d : 𝓞 F) ∉ v.asIdeal := d.2
      have hAd := (v.adicAbv_coe_eq_one_iff (K := F) hb (d : 𝓞 F)).2 hdv
      have hAn : v.adicAbv hb (algebraMap (𝓞 F) F n) < 1 := by
        rw [← h, map_mul, hAd, mul_one]; exact hx
      have hn : n ∈ v.asIdeal := (v.adicAbv_coe_lt_one_iff (K := F) hb n).1 hAn
      have h1 : ‖φ (algebraMap (𝓞 F) F n)‖ < 1 := (hφ n).2.2 hn
      have h2 := hd d hdv
      rw [normAbv_apply]
      have h3 : ‖φ x‖ * ‖φ (algebraMap (𝓞 F) F d)‖ = ‖φ (algebraMap (𝓞 F) F n)‖ := by
        rw [← norm_mul, ← map_mul, h]
      rw [h2, mul_one] at h3
      rw [h3]; exact h1
    · exfalso
      have hAd := (v.adicAbv_coe_eq_one_iff (K := F) hb (d : 𝓞 F)).2 d.2
      have hAn := v.adicAbv_coe_le_one (K := F) hb n
      have h4 : v.adicAbv hb x * v.adicAbv hb (algebraMap (𝓞 F) F n) = 1 := by
        rw [← map_mul, h, hAd]
      have h5 := mul_lt_one_of_nonneg_of_lt_one_left (AbsoluteValue.nonneg _ _) hx hAn
      linarith
end GlobalTheory.TrueGeo.ExtOfEmb

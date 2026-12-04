-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.expFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:14.183479+00:00
-- url     : https://prove2.me/submissions/4b3fba86-c8f4-4594-80fd-daedd8dd398f

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Definitions.hex_68.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterion
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Theorems.hex_8a.hex_88.Thm_PositivityTheory_Rg_Rs_PExpFin_kl_span
import Theorems.hex_c2.hex_5c.Thm_PositivityTheory_Rg_Rs_PExpFin_kl_eigen
import Theorems.hex_f7.hex_f5.Thm_PositivityTheory_Rg_Rs_PExpFin_exists_kl
import Theorems.hex_00.hex_d8.Thm_PositivityTheory_Rg_Rs_PExpFin_kl_all
import Theorems.hex_26.hex_55.Thm_PositivityTheory_Rg_Rs_PExpFin_exp_pair_inj
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PExpFin
namespace PositivityTheory.Rg.Rs
theorem _root_.solution (hD : Dict) (hT : FinTr) : ExpFin := by
  intro E _ _ _ N V hV r hr hrN
  obtain ⟨φ₀, hφ₀, h0⟩ := (Submodule.ne_bot_iff _).1 hV.ne_bot
  obtain ⟨-, -, -, hDct⟩ := hD E N
  let _ : MeasurableSpace (BlockIx N r → Ad E) := borel _
  have _ : BorelSpace (BlockIx N r → Ad E) := ⟨rfl⟩
  obtain ⟨μ, 𝓕, hμ, h𝓕, -⟩ := (hDct φ₀ (hV.aut φ₀ hφ₀) r hr hrN).1
  have _ := hμ
  have hpoly : ∀ s : ℝ, ∃ p : ℂ[X], p.Monic ∧ ∀ φ ∈ V, Kl r s p (PositivityTheory.Affgl.CT.ct μ 𝓕 φ.1) := by
    intro s
    obtain ⟨p, hp, hk⟩ := exists_kl r s _
      (hT E N φ₀ (hV.aut φ₀ hφ₀) r hr hrN (PositivityTheory.Affgl.CT.ct μ 𝓕 φ₀.1) ⟨μ, 𝓕, hμ, h𝓕, rfl⟩)
    exact ⟨p, hp, kl_all μ 𝓕 h𝓕 hV hφ₀ h0 hk⟩
  obtain ⟨p₁, hp₁, hk₁⟩ := hpoly 1
  obtain ⟨p₂, hp₂, hk₂⟩ := hpoly √2
  let f : ℂ → ℂ × ℂ := fun c => (Complex.exp (c * ((1 : ℝ) : ℂ)), Complex.exp (c * ((√2 : ℝ) : ℂ)))
  have hfin : ({z | p₁.IsRoot z} ×ˢ {z | p₂.IsRoot z} : Set (ℂ × ℂ)).Finite :=
    (Polynomial.finite_setOfPred_isRoot hp₁.ne_zero).prod (Polynomial.finite_setOfPred_isRoot hp₂.ne_zero)
  refine (hfin.preimage (f := f) fun c _ c' _ e =>
    exp_pair_inj (congrArg Prod.fst e) (congrArg Prod.snd e)).subset ?_
  rintro c ⟨φ, hφ, F₀, hCT, F, hFspan, hF0, hFe⟩
  obtain ⟨-, huniq⟩ := hDct φ (hV.aut φ hφ) r hr hrN
  obtain ⟨c₁, -, e₁⟩ := huniq F₀ hCT
  obtain ⟨c₂, hc₂, e₂⟩ := huniq _ ⟨μ, 𝓕, hμ, h𝓕, rfl⟩
  have eF₀ : F₀ = (c₁ / c₂) • PositivityTheory.Affgl.CT.ct μ 𝓕 φ.1 := by
    funext g
    rw [e₁, Pi.smul_apply, e₂, smul_eq_mul]
    field_simp
  have hk : ∀ s p, Kl r s p (PositivityTheory.Affgl.CT.ct μ 𝓕 φ.1) → p.IsRoot (Complex.exp (c * s)) := by
    intro s p h
    refine kl_eigen (kl_span ?_ hFspan) hF0 hFe
    rw [eF₀]
    exact (klSub r s p).smul_mem _ h
  exact ⟨hk 1 p₁ (hk₁ φ hφ), hk √2 p₂ (hk₂ φ hφ)⟩
end PositivityTheory.Rg.Rs

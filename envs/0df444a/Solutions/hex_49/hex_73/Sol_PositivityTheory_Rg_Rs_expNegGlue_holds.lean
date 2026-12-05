-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.expNegGlue_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:05.391972+00:00
-- url     : https://prove2.me/submissions/a92745f7-92bc-496a-bbd5-cecbde8c2ff4

import Definitions.hex_a1.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
import Definitions.hex_59.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_ExpNegGlueHolds
import Theorems.hex_19.hex_13.Thm_GlobalTheory_CompanionTheory_ConstTerm_continuous_of_isOpen_stab
import Theorems.hex_fc.hex_e9.Thm_GlobalTheory_CompanionTheory_LeftInv_isLeftInvariant_of_isAutForm
import Theorems.hex_fa.hex_34.Thm_GroundTheory_Automorphic_AutomorphicForm_measurableSet_unipFundamentalDomain
import Theorems.hex_0f.hex_6f.Thm_GroundTheory_Automorphic_AutomorphicForm_unipMeasure_unipFundamentalDomain
import Theorems.hex_24.hex_a4.Thm_GroundTheory_Global_isCompact_closure_fundamentalSetInfinite
import Theorems.hex_30.hex_bc.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_aT_comm
import Theorems.hex_d3.hex_fd.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_dec_add
import Theorems.hex_8b.hex_70.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_dec_smul
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_dec_translate
import Theorems.hex_16.hex_b6.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_dec_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
section Ring
variable {n r : ℕ} {R : Type*} [CommRing R]
end Ring
end AutomorphicForm
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
end AutomorphicForm
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
end AutomorphicForm
end
end GroundTheory.Automorphic
end
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
namespace GroundTheory.Global
section Topology
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
end Topology
end GroundTheory.Global
end
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
namespace GroundTheory.Global
section Topology
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
end Topology
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
variable (K : Type*) [Field K] [NumberField K]
end GroundTheory.Global
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}
end AutomorphicForm
end
end GroundTheory.Automorphic
end
section
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
namespace PositivityTheory.Rg.Rs.JExpNegGlue
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
theorem continuous_ctn {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ} (r : ℕ)
    {φ : GA E N → ℂ} (hφ : Continuous φ) : Continuous (An.ctn (K := E) (n := N) r φ) := by
  haveI : SecondCountableTopology (GA E N) := inferInstance
  haveI : FirstCountableTopology (GA E N) := inferInstance
  obtain ⟨C, hC, hDC⟩ := exists_isCompact_superset_unipFundamentalDomain (K := E) (n := N) (r := r)
  haveI : IsFiniteMeasure ((unipMeasure E N r).restrict (unipFundamentalDomain E N r)) :=
    isFiniteMeasure_restrict.2 (by rw [unipMeasure_unipFundamentalDomain]; exact ENNReal.one_ne_top)
  have hf : Continuous (Function.uncurry fun (g : GA E N) (X : UPos N r → AdeleRing (𝓞 E) E) =>
      φ (unipGL X * g)) :=
    hφ.comp ((continuous_unipGL.comp continuous_snd).mul continuous_fst)
  have h := continuous_parametric_integral_of_continuous
    (μ := (unipMeasure E N r).restrict (unipFundamentalDomain E N r)) hf hC
  have e : ∀ g : GA E N, constantTerm r φ g = ∫ X in C, φ (unipGL X * g)
      ∂((unipMeasure E N r).restrict (unipFundamentalDomain E N r)) := by
    intro g
    rw [Measure.restrict_restrict' measurableSet_unipFundamentalDomain, Set.inter_eq_right.2 hDC]
    rfl
  unfold An.ctn
  exact continuous_const.mul (h.congr fun g => (e g).symm)
end PositivityTheory.Rg.Rs.JExpNegGlue
end
end
section
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
namespace PositivityTheory.Rg.Rs.JExpNegGlue
theorem main : ExpNegGlue := by
  intro hDict hL2 E _ _ _ N φ hA hSq r hr0 hrN c hc
  obtain ⟨haR, hsplit, hlat, hct⟩ := hDict E N
  have hctn := (hct φ hA r hr0 hrN).2
  obtain ⟨F₀, hF₀, F, hFspan, hF0, hFeq⟩ := hc
  obtain ⟨c₀, -, hF₀eq⟩ := hctn F₀ hF₀
  subst hF₀eq
  have hφc : Continuous φ.1 := GlobalTheory.CompanionTheory.ConstTerm.continuous_of_isOpen_stab φ hA.level
  obtain ⟨hcen, μ, 𝓕, hHaar, hFD, hfin⟩ := hSq
  haveI := hHaar
  have hleft : ∀ γ ∈ An.lat E N, ∀ g, φ.1 (γ * g) = φ.1 g := by
    let S : Subgroup (GA E N) :=
      { carrier := {γ | ∀ g, φ.1 (γ * g) = φ.1 g}
        mul_mem' := fun {x y} hx hy g => by
          simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [mul_assoc, hx, hy]
        one_mem' := fun g => by simp
        inv_mem' := fun {x} hx g => by
          simp only [Set.mem_setOf_eq] at hx ⊢
          calc φ.1 (x⁻¹ * g) = φ.1 (x * (x⁻¹ * g)) := (hx _).symm
            _ = φ.1 g := by rw [mul_inv_cancel_left] }
    have hS : An.lat E N ≤ S := by
      refine sup_le ?_ ?_
      · rintro _ ⟨γ, rfl⟩ g
        exact GlobalTheory.CompanionTheory.LeftInv.isLeftInvariant_of_isAutForm E N φ hA γ g
      · rw [Subgroup.zpowers_le]
        intro g
        have := hcen 1 g
        rwa [hsplit 1] at this
    exact fun γ hγ => hS hγ
  set ρ := An.rho E N r with hρ
  set a : ℝ → GA E N := aT E N r with ha
  have hcomm : ∀ s t, a s * a t = a t * a s := aT_comm E N r
  have hdec_ctn : Dec μ ρ a (An.ctn r φ.1) := by
    refine ⟨continuous_ctn r hφc, fun Q hQ => ?_⟩
    have h := hL2 E N r hr0 hrN μ φ.1 𝓕 hφc hleft (hlat ▸ hFD) hfin Q hQ
    simp only [ha, haR]
    exact h
  have hdecF : Dec μ ρ a F := by
    refine Submodule.span_induction (p := fun H _ => Dec μ ρ a H) ?_ (dec_zero μ ρ a)
      (fun x y _ _ hx hy => dec_add μ ρ a hx hy) (fun b x _ hx => dec_smul μ ρ a b hx) hFspan
    rintro _ ⟨s, rfl⟩
    convert dec_smul μ ρ a c₀ (dec_translate μ ρ a hcomm s hdec_ctn) using 1
    funext g
    simp only [Pi.smul_apply, smul_eq_mul]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, F g₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF0 (funext h)
  obtain ⟨Q, hQc, hQn⟩ := exists_compact_mem_nhds g₀
  have hFc := hdecF.1
  set I := ∫ g in Q, ‖F g‖ ^ 2 ∂μ with hI
  have hIpos : 0 < I := by
    have hint : IntegrableOn (fun g => ‖F g‖ ^ 2) Q μ := (hFc.norm.pow 2).continuousOn.integrableOn_compact hQc
    rw [hI, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun g => by show (0 : ℝ) ≤ ‖F g‖ ^ 2; positivity) hint]
    have hopen : IsOpen (Function.support (fun g => ‖F g‖ ^ 2) ∩ interior Q) :=
      (hFc.norm.pow 2).isOpen_support.inter isOpen_interior
    have hne : (Function.support (fun g => ‖F g‖ ^ 2) ∩ interior Q).Nonempty :=
      ⟨g₀, by simp [Function.mem_support, hg₀], mem_interior_iff_mem_nhds.2 hQn⟩
    exact lt_of_lt_of_le (hopen.measure_pos μ hne)
      (measure_mono (Set.inter_subset_inter_right _ interior_subset))
  have hval : ∀ t : ℝ, Real.exp (-(2 * ρ * t)) * ∫ g in Q, ‖F (a t * g)‖ ^ 2 ∂μ =
      Real.exp (2 * (c.re - ρ) * t) * I := by
    intro t
    have hre : (c * (t : ℂ)).re = c.re * t := by simp
    have hpt : ∀ g, ‖F (a t * g)‖ ^ 2 = Real.exp (c.re * t) ^ 2 * ‖F g‖ ^ 2 := by
      intro g
      rw [hFeq, norm_mul, Complex.norm_exp, mul_pow, hre]
    simp_rw [hpt]
    rw [integral_const_mul, ← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hlim := hdecF.2 Q hQc
  rw [tendsto_congr hval] at hlim
  have hlt : c.re < ρ := by
    by_contra hge
    push_neg at hge
    have hev : ∀ᶠ t in atTop, I ≤ Real.exp (2 * (c.re - ρ) * t) * I := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h1 : 1 ≤ Real.exp (2 * (c.re - ρ) * t) :=
        Real.one_le_exp (by nlinarith [mul_nonneg (sub_nonneg.2 hge) ht])
      nlinarith
    have := ge_of_tendsto hlim hev
    linarith
  have hd : (0 : ℝ) < Module.finrank ℚ E := Nat.cast_pos.2 Module.finrank_pos
  rw [hρ, An.rho] at hlt
  unfold pE
  have : c.re / (Module.finrank ℚ E : ℝ) < (r : ℝ) * ((N : ℝ) - r) / 2 := by
    rw [div_lt_iff₀ hd]; linarith
  linarith
end PositivityTheory.Rg.Rs.JExpNegGlue
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
theorem solution : PositivityTheory.Rg.Rs.ExpNegGlue := by
  exact PositivityTheory.Rg.Rs.JExpNegGlue.main

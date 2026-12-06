-- Prove2me | solution 1 for GlobalTheory.LocZeta.hasSum_localZeta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:53:13.128949+00:00
-- url     : https://prove2.me/submissions/96cce57e-49f2-4560-b940-60f5298384d2

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedZetaSumGLCosetsStatement
import Definitions.hex_fb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumUnramifiedZetaSumUnitaryInertStatement
import Definitions.hex_0a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumQuotientTransportStatement
import Definitions.hex_57.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalZetaKernelGLRightInvariantIntegralStatement
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedQuadraticCharSignSplitEqOneInertEqNegStatement
import Definitions.hex_60.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjLocalTwistedLFactorRatioSplitEqZetaSumStatement
import Definitions.hex_c5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjLocalTwistedLFactorRatioInertEqZetaSumStatement
import Definitions.hex_67.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisableStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitarySatakeTransformStarParameterEqOfUnitarisaStatement
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_9f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerProductFormula
import Definitions.hex_8f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumLocalSphericalZetaUnramified
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_AdelicU_SelfDual_isSelfDualAt_frameLat
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_04.hex_69.Thm_GlobalTheory_LFun_ConjPlace_eq_map_inv_of_isParamVec
import Theorems.hex_d7.hex_10.Thm_GlobalTheory_LFun_InertChart_absNorm_eq
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_3c.hex_fc.Thm_GlobalTheory_LFun_ResEta_val_mul_val
import Theorems.hex_23.hex_ff.Thm_GlobalTheory_LFun_ResEta_val_of_isInertAt
import Theorems.hex_5a.hex_0d.Thm_GlobalTheory_LFun_SplitChart_exists_conj_place
import Theorems.hex_2f.hex_f9.Thm_GlobalTheory_LFun_bcParam_eq_of_satU_eq
import Theorems.hex_0e.hex_4c.Thm_GlobalTheory_LFun_norm_val
import Theorems.hex_d7.hex_08.Thm_GlobalTheory_LFun_resEta_iff
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_98.hex_4e.Thm_GlobalTheory_LocZeta_hasSum_quot_of_equiv
import Theorems.hex_0f.hex_b0.Thm_GlobalTheory_LocZeta_kerGL_conj
import Theorems.hex_22.hex_57.Thm_GlobalTheory_LocZeta_kerGL_mul_right
import Theorems.hex_06.hex_be.Thm_GlobalTheory_LocZeta_kerU_conj
import Theorems.hex_58.hex_a3.Thm_GlobalTheory_LocZeta_kerU_mul_right
import Theorems.hex_bf.hex_a6.Thm_GlobalTheory_LocZeta_quadSign_eq
import Theorems.hex_84.hex_b0.Thm_GlobalTheory_LocZeta_value_inert
import Theorems.hex_c2.hex_00.Thm_GlobalTheory_LocZeta_value_split
import Theorems.hex_e0.hex_f4.Thm_GlobalTheory_Mem_VolExists_isHermND
import Theorems.hex_5d.hex_5a.Thm_GlobalTheory_T_hasSum_unramifiedZetaSum_unitary_inert
import Theorems.hex_c6.hex_13.Thm_GlobalTheory_T_satakeParameterGL_star_eq_inv_of_unitarisable
import Theorems.hex_fb.hex_40.Thm_GlobalTheory_T_unitarySatakeTransform_star_parameter_eq_of_unitarisable
import Theorems.hex_5d.hex_a7.Thm_GlobalTheory_T_unramified_zeta_sum_GL_cosets
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
namespace InertChart
end InertChart
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
end Product
end GlobalTheory.LFun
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocZeta
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.UnramifiedDoublingGL → ∀ (D : D7) (V : HSp D), V.rank = D.R.r → ∀ (χ : (AE D)ˣ →* Circle), Formalism.L2.Theta.ResEta D χ D.R.nV → ∀ (v : HeightOneSpectrum (𝓞 D.host.F)), (∀ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) = v → UnrAt χ w) → ∀ φ : Gv V v → ℂ, IsLocKer V D.R.nV (val χ) v φ → ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ (Gv V v) X), IsUnitarisable ρ → ∀ (x : X) (B : Fam D.host.E), (∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (h : w.under (𝓞 D.host.F) = v), IsParamVec D.sp.cm.sig V.gram (frameLat V) h ρ x (B w) ∧ ∀ β ∈ B w, ‖(β : ℂ)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (((D.R.r : ℝ) - 1) / 2)) → ∀ ℓ : X →ₗ[ℂ] ℂ, (∃ C : ℝ, ∀ g, ‖ℓ (ρ g x)‖ ≤ C) → HasSum (fun a : Gv V v ⧸ Kv V v => φ a.out * starRingEnd ℂ (ℓ (ρ a.out x))) (LvTw B (val χ) v ((1 + (D.R.t : ℂ)) / 2) / (dLoc D v : ℂ) * starRingEnd ℂ (ℓ x)) := by
  intro hG D V hr χ hχ v hU φ hφ X _ _ ρ hρu x B hB ℓ hℓ
  classical
  have hc := isCMExt_host D
  have h2 : Module.finrank D.host.F D.host.E = 2 := hc.2.2.1
  have hχ' := (resEta_iff χ _).1 hχ
  have hJ := GlobalTheory.Mem.VolExists.isHermND D.sp.cm V
  have hd := SelfDual.isSelfDualAt_frameLat D V v
  have hrt : V.rank ≤ D.R.t := by
    have := D.R.rank_add_five_le
    rw [hr]
    unfold Ranks.r
    omega
  have hnV : D.R.nV = V.rank + D.R.t := by rw [hr]; rfl
  obtain ⟨w, h⟩ : ∃ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) = v := by
    have := v.isMaximal
    obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 D.host.E) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext hl.over.symm⟩
  obtain ⟨C, hC⟩ := hℓ
  have hfix : ∀ k ∈ Kv V v, ρ k x = x := GlobalTheory.LGrp.mem_fixed.1 (hB w h).1.mem_fixed
  have hnz : ‖(((star (val χ w) : ℂˣ)) : ℂ)‖ = 1 := by
    rw [Units.coe_star]
    simpa using norm_val χ w
  suffices H : HasSum (fun a : Gv V v ⧸ Kv V v => starRingEnd ℂ (φ a.out) * ℓ (ρ a.out x))
      (starRingEnd ℂ (LvTw B (val χ) v ((1 + (D.R.t : ℂ)) / 2) / (dLoc D v : ℂ)) * ℓ x) by
    have := H.map (starRingEnd ℂ) Complex.continuous_conj
    simpa [Function.comp_def] using this
  rcases (hB w h).1 with ⟨hv, e, he, hsat⟩ | ⟨hw, c, ϖ, e, α, hUI, he, hsat, hBw⟩
  · obtain ⟨w', hne, hall, hN, hN', -⟩ := SplitChart.exists_conj_place hc h hv
    have h' : w'.under (𝓞 D.host.F) = v := (hall w').2 (Or.inr rfl)
    have hB' : B w' = (B w).map (·⁻¹) :=
      ConjPlace.eq_map_inv_of_isParamVec hc hJ hd hne (hB w h).1 (hB w' h').1
    have hm : val χ w * val χ w' = 1 := ResEta.val_mul_val h2 hχ' hne h h' (hU w h) (hU w' h')
    have hs : (B w).map star = (B w).map (·⁻¹) :=
      GlobalTheory.T.satakeParameterGL_star_eq_inv_of_unitarisable _ w _ _ _ x (B w) (hρu.imp fun _ hb => ⟨hb.1, hb.2.1, fun g => hb.2.2 (e.symm g)⟩) hsat
    have hk := kerGL_conj ((hφ w h).1 hv e he)
    rw [hnV] at hk
    have hbd : ∀ β ∈ B w, ‖(β : ℂ)‖ ≤ (qV D.host.E w : ℝ) ^ (((V.rank : ℝ) - 1) / 2) ∧
        ‖((β⁻¹ : ℂˣ) : ℂ)‖ ≤ (qV D.host.E w : ℝ) ^ (((V.rank : ℝ) - 1) / 2) := by
      intro β hβ
      rw [hr]
      refine ⟨(hB w h).2 β hβ, ?_⟩
      have := (hB w' h').2 β⁻¹ (hB' ▸ Multiset.mem_map_of_mem _ hβ)
      have e2 : (qV D.host.E w : ℝ) = ((Ideal.absNorm w'.asIdeal : ℕ) : ℝ) := by
        rw [hN', ← hN]; rfl
      rw [e2]
      exact this
    have hsum := GlobalTheory.T.unramified_zeta_sum_GL_cosets hG D.host.E w V.rank D.R.t hrt (star (val χ w)) _ hnz hk X
      (ρ.comp e.symm.toMonoidHom) x (B w) hsat hbd ℓ ⟨C, fun g => hC _⟩
    rw [value_split D B (val χ) v w w' hne hall hN hN' hB' hs hm (norm_val χ w) ((quadSign_eq D v).1 w w' hne hall),
      ← hr]
    refine hasSum_quot_of_equiv e he.2 (f := fun g => starRingEnd ℂ (φ g) * ℓ (ρ g x)) ?_ hsum
    intro g k hk'
    have e1 : φ (g * k) = φ g := by
      have := kerGL_mul_right ((hφ w h).1 hv e he) (e g) (e k) ((he.2 k).1 hk')
      simpa using this
    show starRingEnd ℂ (φ (g * k)) * ℓ (ρ (g * k) x) = starRingEnd ℂ (φ g) * ℓ (ρ g x)
    rw [e1, map_mul, Module.End.mul_apply, hfix k hk']
  · have hall := InertChart.under_eq_iff hw
    have hNw := InertChart.absNorm_eq h2 hw
    have hval : val χ w = (-1) ^ D.R.nV := ResEta.val_of_isInertAt h2 hχ' hw (hU w h)
    have hk := kerU_conj ((hφ w h).2 hw c ϖ e hUI he)
    rw [hnV] at hk
    have hstarB : (B w).map star = B w := by
      rw [hBw]
      have := bcParam_eq_of_satU_eq (α := fun i => star (α i)) hUI
        (GlobalTheory.T.unitarySatakeTransform_star_parameter_eq_of_unitarisable _ ϖ c _ _ hUI _ _ x α (hρu.imp fun _ hb => ⟨hb.1, hb.2.1, fun g => hb.2.2 (e.symm g)⟩) hsat)
      conv_rhs => rw [← this]
      simp [bcParam, star_inv, Function.comp_def]
    have htb : GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.TrivialBound (qV D.host.F v) V.rank α := by
      have hq : ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) = (qV D.host.F v : ℝ) ^ 2 := by
        rw [hNw]; push_cast; rfl
      have hQ : (0 : ℝ) < (qV D.host.F v : ℝ) ^ 2 := by
        have := one_lt_absNorm v
        have : (0 : ℝ) < (qV D.host.F v : ℝ) := by
          show (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
          exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)
        positivity
      intro i
      have h1 := (hB w h).2 (α i) (by rw [hBw]; simp [bcParam])
      have h3 := (hB w h).2 (α i)⁻¹ (by rw [hBw]; simp [bcParam])
      rw [hq, ← hr] at h1 h3
      refine ⟨?_, h1⟩
      rw [Real.rpow_neg hQ.le]
      rw [Units.val_inv_eq_inv_val, norm_inv] at h3
      exact inv_le_of_inv_le₀ (norm_pos_iff.2 (α i).ne_zero) h3
    have hsum := GlobalTheory.T.hasSum_unramifiedZetaSum_unitary_inert _ ϖ c (qV D.host.F v) V.rank D.R.t hUI hrt (star (val χ w)) _ hnz hk X
      (ρ.comp e.symm.toMonoidHom) x α hsat htb ℓ ⟨C, fun g => hC _⟩
    rw [value_inert D B (val χ) v w hall hNw hstarB (by rw [hval]; push_cast; rfl) ((quadSign_eq D v).2 w hall), hBw, ← hr]
    refine hasSum_quot_of_equiv e he.2.2 (f := fun g => starRingEnd ℂ (φ g) * ℓ (ρ g x)) ?_ hsum
    intro g k hk'
    have e1 : φ (g * k) = φ g := by
      have := kerU_mul_right hUI ((hφ w h).2 hw c ϖ e hUI he) (e g) (e k) ((he.2.2 k).1 hk')
      simpa using this
    show starRingEnd ℂ (φ (g * k)) * ℓ (ρ (g * k) x) = starRingEnd ℂ (φ g) * ℓ (ρ g x)
    rw [e1, map_mul, Module.End.mul_apply, hfix k hk']

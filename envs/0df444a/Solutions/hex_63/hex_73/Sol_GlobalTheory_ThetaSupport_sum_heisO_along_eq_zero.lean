-- Prove2me | solution 1 for GlobalTheory.ThetaSupport.sum_heisO_along_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:00:17.016822+00:00
-- url     : https://prove2.me/submissions/9120ecb5-10c8-4b51-aaa3-4aeb7e30d17e

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Theorems.hex_27.hex_36.Thm_GlobalTheory_FinTranslate_finite_translate
import Theorems.hex_30.hex_86.Thm_GlobalTheory_FiniteFock_pureTensorO_one
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_FiniteFock_pureTensorO_smul
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_aa.hex_c4.Thm_GlobalTheory_SplitChart_exists_chart
import Theorems.hex_da.hex_f0.Thm_GlobalTheory_ThetaSupport_exists_eigen
import Theorems.hex_f7.hex_f9.Thm_GlobalTheory_ThetaSupport_exists_mem_Pg
import Theorems.hex_98.hex_e7.Thm_GlobalTheory_ThetaSupport_mt_mul_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
variable {π : AE D →+* Fv D.host.F v} {PP : Pl D.host.E}
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.models_inf → R.thP_ωP → R.thP_vP → R.thP_pt_theta → ∀ i t P h g ξ, IsoVec (Wc D i) ξ → ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → Fin (Vc D i).rank → AE D, ∑ k, heisO R.ψ (Vc D i) (Wc D i) (along (Vc D i) (Wc D i) ξ (a k)) (R.ωP i t (h, g) (R.ptP i t P)) = 0 := by
  intro D G _ _ Pl0 T A Ks _ _ _ R hL hθ hω hv hth i t P h g ξ hξ
  obtain ⟨PP, hPP⟩ := exists_mem_Pg hL
  let c : Fin (Wc D i).rank → AE D := Formalism.L2.Theta.mt (Wc D i) g⁻¹ *ᵥ fun a => incA D (ξ a)
  have hc : Formalism.L2.Theta.mt (Wc D i) g *ᵥ c = fun a => incA D (ξ a) := by
    rw [Matrix.mulVec_mulVec, mt_mul_inv, Matrix.one_mulVec]
  obtain ⟨l, ζ, n, hn, hζ, hζn, hl⟩ := exists_eigen
    (GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hL.βV i))
    (GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hL.βW i))
    ((D.sp.W_rank _ (Nat.le_add_left _ _) i.2).trans_le (r_le_V i)) hPP (hv i t) c fun e he => by
      by_contra hn
      push Not at hn
      obtain ⟨v, π, hπ⟩ := GlobalTheory.SplitChart.exists_chart e he
      refine hξ.1 (funext fun a => ?_)
      refine (map_eq_zero (π.comp (incA D))).1 ?_
      rw [RingHom.comp_apply, ← congrFun hc a, RingHom.map_mulVec]
      have : π ∘ c = 0 := funext fun b => (hπ.2.1 _).2 (hn b)
      rw [this, Matrix.mulVec_zero]
      rfl
  refine ⟨n, hn, fun k => ((k : ℕ) • l) ᵥ* Formalism.L2.Theta.mt (Vc D i) h⁻¹, ?_⟩
  have hf : IsThetaFunO R.ψ (Vc D i) (Wc D i) (R.vP i t) := by
    have := hth i t 1
    rwa [RealDat.ptP, GlobalTheory.FiniteFock.pureTensorO_one] at this
  have key : ∀ k : ℕ, heisO R.ψ (Vc D i) (Wc D i) (along (Vc D i) (Wc D i) ξ ((k • l) ᵥ* Formalism.L2.Theta.mt (Vc D i) h⁻¹))
      (R.ωP i t (h, g) (R.ptP i t P)) = ζ ^ k • R.ωP i t (h, g) (R.ptP i t P) := fun k => by
    have h1 : along (Vc D i) (Wc D i) ξ ((k • l) ᵥ* Formalism.L2.Theta.mt (Vc D i) h⁻¹) =
        actO (Vc D i) (Wc D i) h g (vecMulVec c (k • l)) := by
      rw [actO, Matrix.mul_vecMulVec, hc, Matrix.vecMulVec_mul, along]
    rw [h1, ← (hω i t).om_heis h g _ _ (hth i t P), ← map_smul]
    refine congrArg _ ?_
    rw [RealDat.ptP, ← ((GlobalTheory.FinTranslate.finite_translate D R.ψ R.θ _ _ (hω i t).std hθ _ hf).2 _ (hl k).1).2, (hl k).2,
      GlobalTheory.FiniteFock.pureTensorO_smul]
  simp only [key]
  rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k), geom_sum_eq hζ, hζn, sub_self, zero_div, zero_smul]

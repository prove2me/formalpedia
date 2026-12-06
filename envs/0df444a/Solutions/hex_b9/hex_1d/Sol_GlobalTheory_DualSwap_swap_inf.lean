-- Prove2me | solution 1 for GlobalTheory.DualSwap.swap_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:46.314932+00:00
-- url     : https://prove2.me/submissions/414fd01b-aabf-4334-88c7-5e3c07dfc52a

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTargetStatement
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_DualSwap_trF_trF
import Theorems.hex_a7.hex_d3.Thm_GlobalTheory_DualSwap_trF_heis
import Theorems.hex_e7.hex_aa.Thm_P2M_GlobalTheory_DualSwap_trF_heis__e541a9313c3f
import Theorems.hex_52.hex_f2.Thm_GlobalTheory_DualSwap_theta_trF
import Theorems.hex_54.hex_05.Thm_GlobalTheory_DualSwap_actO_tr
import Theorems.hex_e1.hex_0d.Thm_GlobalTheory_DualSwap_swapOm_apply
import Theorems.hex_da.hex_41.Thm_GlobalTheory_DualSwap_swap_unitary
import Theorems.hex_f4.hex_84.Thm_GlobalTheory_DualSwap_cartan_tr
import Theorems.hex_10.hex_da.Thm_GlobalTheory_DualSwap_detPlus_tr
import Theorems.hex_3c.hex_06.Thm_GlobalTheory_DualSwap_dRho_tr
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_91.hex_3f.Thm_GlobalTheory_DualSwap_dualG_mem_GfC
import Theorems.hex_38.hex_80.Thm_GlobalTheory_DualSwap_dualG_mem_GinfC
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
namespace GlobalTheory.DualSwap
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (h : IsInfWeil ψ θ S T om) :
    IsInfWeil ψ θ (dualSp T ΛT hT) (dualSp S ΛS hS) (swapOm S T ΛS ΛT hS hT om) where
  toIsUnitaryOnTheta := swap_unitary ψ S T ΛS ΛT hS hT h.toIsUnitaryOnTheta
  triv g hg k hk f hf := by
    rw [swapOm_apply, h.triv _ (dualG_mem_GfC S ΛS hS hk) _ (dualG_mem_GfC T ΛT hT hg) _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_trF]
  Heisenberg₂ g hg k hk w f hf := by
    rw [swapOm_apply, swapOm_apply, trF_heis, h.Heisenberg₂ _ (dualG_mem_GinfC S ΛS hS hk) _ (dualG_mem_GinfC T ΛT hT hg) _ _
      (theta_trF ψ S T ΛS ΛT hS hT hf), trF_heis' ψ S T ΛS ΛT hS hT, actO_tr, Matrix.transpose_transpose]
  vac sT sS hsT hsS g hg k hk cg ck f hf hv := by
    have gS : ∀ τ, (gramAt D (dualSp S ΛS hS) τ)ᵀ * gramAt D S τ = 1 := fun τ => by
      rw [gramAt, gramAt, ← Matrix.transpose_map, ← Matrix.map_mul, gram_dual_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have gT : ∀ τ, (gramAt D (dualSp T ΛT hT) τ)ᵀ * gramAt D T τ = 1 := fun τ => by
      rw [gramAt, gramAt, ← Matrix.transpose_map, ← Matrix.map_mul, gram_dual_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have comm : ∀ (V : HSp D) (τ : D.what₂.Tau) (s : Matrix (Fin V.rank) (Fin V.rank) ℂ) (a : GA D V),
        s * compAt θ τ (Formalism.L2.Theta.mt V a) = compAt θ τ (Formalism.L2.Theta.mt V a) * s →
        sᵀ * (compAt θ τ (Formalism.L2.Theta.mt V a⁻¹))ᵀ = (compAt θ τ (Formalism.L2.Theta.mt V a⁻¹))ᵀ * sᵀ := by
      intro V τ s a ha
      let u : GL (Fin V.rank) ℂ := Formalism.UG.bc ((θ τ).comp (infPart D)) (matHom V a)
      have hc : Commute s (u : Matrix (Fin V.rank) (Fin V.rank) ℂ) := ha
      have hc' : s * ((u⁻¹ : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = _ := hc.units_inv_right
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
      exact congrArg Matrix.transpose hc'.symm
    have := h.vac (fun τ => (sS τ)ᵀ) (fun τ => (sT τ)ᵀ) (fun τ => cartan_tr (gS τ) (hsS τ))
      (fun τ => cartan_tr (gT τ) (hsT τ)) _ (dualG_mem_GinfC S ΛS hS hk) _ (dualG_mem_GinfC T ΛT hT hg)
      (fun τ => comm (dualSp S ΛS hS) τ (sS τ) k (ck τ)) (fun τ => comm (dualSp T ΛT hT) τ (sT τ) g (cg τ))
      _ (theta_trF ψ S T ΛS ΛT hS hT hf) (fun τ z => by
        have h1 := congrArg trF (hv τ zᵀ)
        have h2 : (cplxO (sS τ)ᵀ (sT τ)ᵀ z)ᵀ = cplxO (sT τ) (sS τ) zᵀ := by
          rw [cplxO, cplxO, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [annih, map_add, map_smul, map_zero] at h1
        rw [annih, dRho_tr ψ S T ΛS ΛT hS hT hθ, dRho_tr ψ S T ΛS ΛT hS hT hθ, h2]
        exact h1)
    rw [swapOm_apply, this, map_smul, trF_trF]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => detPlus_tr (sT τ) _ (sS τ) _
end GlobalTheory.DualSwap

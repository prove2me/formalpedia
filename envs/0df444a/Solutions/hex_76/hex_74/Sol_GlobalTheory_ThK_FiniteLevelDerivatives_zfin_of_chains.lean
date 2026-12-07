-- Prove2me | solution 1 for GlobalTheory.ThK.FiniteLevelDerivatives.zfin_of_chains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:16:21.321972+00:00
-- url     : https://prove2.me/submissions/9a8cc205-5179-40cf-91f2-83535faf2dc3

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_a3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivativeStatement
import Definitions.hex_8b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineFactorAsProductLinesStatement
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProductOfRealLinesStatement
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Theorems.hex_82.hex_ce.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_dop_eq_sum
import Theorems.hex_38.hex_e0.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_dop_add
import Theorems.hex_36.hex_b3.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_dop_smul
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_d4.hex_77.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_span_commutant
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_39.Thm_GlobalTheory_T_central_operator_commutes_line_derivative
import Theorems.hex_dc.hex_1e.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_foldr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FiniteLevelDerivatives
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.FiniteLevelDerivatives
theorem _root_.solution (A : Submodule ℂ (GAd σ J → ℂ)) (hsm : ∀ ψ ∈ A, IsSm σ J ψ)
    (hder : ∀ γ, IsRealLine σ J γ → ∀ ψ ∈ A, lineDer γ ψ ∈ A) (K : Set (GAd σ J)) (hK : ∀ k ∈ K, k ∈ infPts σ J)
    (hKA : ∀ k ∈ K, ∀ ψ ∈ A, (fun x => ψ (x * k)) ∈ A) (hr : Module.rank ℂ A ≤ Cardinal.aleph0)
    (hL : ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ (GAd σ J → ℂ)), StrictMono N →
      (∀ i, N i ≤ A ∧ (∀ γ, IsRealLine σ J γ → ∀ ψ ∈ N i, lineDer γ ψ ∈ N i) ∧
        ∀ k ∈ K, ∀ ψ ∈ N i, (fun x => ψ (x * k)) ∈ N i) → m ≤ L)
    {ψ : GAd σ J → ℂ} (hψ : ψ ∈ A) :
    FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z ψ}) := by
  let D : ∀ γ, IsRealLine σ J γ → Module.End ℂ A := fun γ hγ =>
    { toFun := fun u => ⟨lineDer γ u.1, hder γ hγ _ u.2⟩
      map_add' := fun u v => Subtype.ext (lineDer_add (hsm _ u.2) (hsm _ v.2) hγ)
      map_smul' := fun c u => Subtype.ext (lineDer_smul c u.1 γ) }
  let R : ∀ k ∈ K, Module.End ℂ A := fun k hk =>
    { toFun := fun u => ⟨fun x => u.1 (x * k), hKA k hk _ u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S : Set (Module.End ℂ A) := {s | ∃ γ hγ, s = D γ hγ} ∪ {s | ∃ k hk, s = R k hk}
  have hfold : ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) → ∀ u ∈ A, l.foldr lineDer u ∈ A := fun l hl u hu => by
    induction l with
    | nil => exact hu
    | cons γ l ih => exact hder γ (hl γ List.mem_cons_self) _ (ih fun γ' h => hl γ' (List.mem_cons_of_mem _ h))
  have hfin := GlobalTheory.FiniteLengthCommutant.finiteDimensional_span_commutant A S hr (by
    obtain ⟨L, hL⟩ := hL
    refine ⟨L, fun m N hN hS => hL m (fun i => (N i).map A.subtype)
      ((Submodule.map_strictMono_of_injective A.injective_subtype).comp hN) fun i => ⟨Submodule.map_subtype_le _ _, ?_, ?_⟩⟩
    · rintro γ hγ _ ⟨u, hu, rfl⟩
      exact ⟨_, hS i _ (Or.inl ⟨γ, hγ, rfl⟩) u hu, rfl⟩
    · rintro k hk _ ⟨u, hu, rfl⟩
      exact ⟨_, hS i _ (Or.inr ⟨k, hk, rfl⟩) u hu, rfl⟩) ⟨ψ, hψ⟩
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ
    {w : A | ∃ T : Module.End ℂ A, (∀ s ∈ S, s * T = T * s) ∧ T ⟨ψ, hψ⟩ = w}).map A.subtype) (Submodule.span_le.2 ?_)
  rintro _ ⟨z, hz, rfl⟩
  let T : Module.End ℂ A :=
    { toFun := fun u => ⟨dop z u.1, by
        rw [dop_eq_sum]
        exact A.sum_mem fun l hl => A.smul_mem _ (hfold l (hz.1 l hl) _ u.2)⟩
      map_add' := fun u v => Subtype.ext (dop_add hz.1 (hsm _ u.2) (hsm _ v.2))
      map_smul' := fun c u => Subtype.ext (dop_smul z c u.1) }
  refine ⟨T ⟨ψ, hψ⟩, Submodule.subset_span ⟨T, ?_, rfl⟩, rfl⟩
  rintro _ (⟨γ, hγ, rfl⟩ | ⟨k, hk, rfl⟩)
  · exact LinearMap.ext fun u => Subtype.ext (GlobalTheory.T.central_operator_commutes_line_derivative F E σ n J z hz u.1 (hsm _ u.2) γ hγ)
  · exact LinearMap.ext fun u => Subtype.ext (funext fun g => (hz.2 u.1 (hsm _ u.2) k (hK k hk) g).symm)
end GlobalTheory.ThK.FiniteLevelDerivatives

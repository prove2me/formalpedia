-- Prove2me | solution 1 for PositivityTheory.ThKW.latRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:21.639359+00:00
-- url     : https://prove2.me/submissions/93992ae6-0144-4c8d-a4b7-320277eaedf7

import Definitions.hex_da.hex_d3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepC
import Definitions.hex_bd.hex_ca.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepB
import Definitions.hex_94.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanHeisenbergTranslatesOfLatticeVacuaEqTopStatement
import Definitions.hex_1e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationOfLatticeVacuaStatement
import Definitions.hex_cc.hex_13.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRep
import Theorems.hex_d9.hex_7d.Thm_PositivityTheory_ThKW_LatC_symplOHF_two
import Theorems.hex_83.hex_18.Thm_PositivityTheory_ThKW_LatC_smooth_theta
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_0e.hex_9e.Thm_Formalism_QuantumDeterminants_GBasic_sig_sig
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_1e.hex_1f.Thm_GlobalTheory_FinLatF_isHeis_opFF
import Theorems.hex_8f.hex_e8.Thm_GlobalTheory_FinWeilO_smooth_theta
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_6b.hex_05.Thm_GlobalTheory_FinWeil_IsHeis_nsmul_left
import Theorems.hex_4b.hex_33.Thm_GlobalTheory_FinWeil_IsHeis_nsmul_right
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_PlaceIdem_sig_sig
import Theorems.hex_89.hex_63.Thm_GlobalTheory_T_exists_weil_representation_of_lattice_vacua
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_T_span_heisenberg_translates_of_lattice_vacua_eq_top
import Theorems.hex_60.hex_05.Thm_P2M_PositivityTheory_ThKW_LatC_near__92103d9222ff
import Theorems.hex_19.hex_99.Thm_PositivityTheory_ThKW_LatA_gamFF_rhoFF
import Theorems.hex_1a.hex_36.Thm_PositivityTheory_ThKW_LatA_sig_sig
import Theorems.hex_f5.hex_60.Thm_PositivityTheory_ThKW_LatC_continuous_act_right
import Theorems.hex_bb.hex_e2.Thm_PositivityTheory_ThKW_LatC_idx_ne_zero
import Theorems.hex_1c.hex_48.Thm_PositivityTheory_ThKW_LatC_lat_sd
import Theorems.hex_e3.hex_7c.Thm_PositivityTheory_ThKW_LatC_near
import Theorems.hex_c1.hex_3c.Thm_PositivityTheory_ThKW_exists_good_norm_character
import Theorems.hex_16.hex_d3.Thm_PositivityTheory_ThKW_exists_integral_trace_one
import Theorems.hex_e2.hex_c8.Thm_PositivityTheory_ThKW_lat_den
import Theorems.hex_6a.hex_e9.Thm_PositivityTheory_ThKW_lat_fin
import Theorems.hex_bc.hex_b6.Thm_PositivityTheory_ThKW_lattice_index_prime_to_inert
import Theorems.hex_7e.hex_c1.Thm_PositivityTheory_ThKW_lattice_stable_under_idempotents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ} {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)}
namespace PositivityTheory.ThKW
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
      ∀ Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E), GoodLat Λ → RatSD σ JS JT ξ₀ Λ →
      ∀ hc : HeisClosedF σ JS JT ξ₀ B.ψ, ∃ (w : 𝓞 E) (lam : ℕ →* ℂ)
        (Om : GAF σ JS × GAF σ JT →* Module.End ℂ (GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ B.ψ)),
        IsLatRepF σ JS JT ξ₀ B.ψ hc Λ w lam Om := by
  intro F E _ _ _ _ _ σ B hB nS nT JS JT hS hT ξ₀ _ hξ Λ hg hsd hc
  have hσ := LatA.sig_sig hB
  obtain ⟨w, hw⟩ := exists_integral_trace_one σ B hB
  obtain ⟨lam, hlam, hsq⟩ := exists_good_norm_character σ B hB
  have H := isHeis_opFF hσ hS hT hξ hc hw
  have hA := LatC.lat_sd hσ hB.std hg hsd
  have hspan := GlobalTheory.T.span_heisenberg_translates_of_lattice_vacua_eq_top H _ hA (LatC.smooth_theta hg H hA)
  have hidx : ∀ p, idx (latF F E nS nT Λ) ((latF F E nS nT Λ).map (rhoFF σ JS JT p)) ≠ 0 := fun p => by
    refine LatC.idx_ne_zero hg _ (AddMonoidHom.mk' (actOF σ JS JT p.1 p.2) (actOF_add _ _))
      (LatC.continuous_act_right p.1 p.2) (fun l hl => actOF_mem_finSubF _ _ (lat_fin hl)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  obtain ⟨Om, h1, h2⟩ := GlobalTheory.T.exists_weil_representation_of_lattice_vacua H lam hlam _ hA hspan (rhoFF σ JS JT) (LatA.gamFF_rhoFF hS) hidx
  refine ⟨w, lam, Om, hw, hA, hspan, hidx, h1, fun p => (h2 p).1, fun p => (h2 p).2, hlam, hsq, fun x => ?_,
    LatC.near hg, LatC.near' hg, lattice_stable_under_idempotents σ B hB Λ, lattice_index_prime_to_inert σ B hB JS JT Λ hidx⟩
  obtain ⟨M, hM, hx⟩ := lat_den hg (x : WOF F E nS nT) x.fin
  refine ⟨2 * M, by omega, fun l hl => ?_⟩
  have h3 : gamFF σ JS JT ξ₀ B.ψ x (M • l) = 1 := by
    rw [H.nsmul_right, ← H.nsmul_left]
    exact H.iso hA hx hl
  rw [mul_smul, LatC.symplOHF_two]
  exact h3
end PositivityTheory.ThKW

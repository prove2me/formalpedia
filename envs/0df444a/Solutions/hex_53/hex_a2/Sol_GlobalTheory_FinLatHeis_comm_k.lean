-- Prove2me | solution 1 for GlobalTheory.FinLatHeis.comm_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:43:58.034032+00:00
-- url     : https://prove2.me/submissions/494f7389-7ef3-4775-86c1-abc0a88824a7

import Definitions.hex_7d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerRepNormalizesHeisenbergFinite
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_bb.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_IsLatRepFHeisK
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_1e.hex_1f.Thm_GlobalTheory_FinLatF_isHeis_opFF
import Theorems.hex_6c.hex_ae.Thm_GlobalTheory_FinWeilO_normOp_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
noncomputable section
open GlobalTheory GlobalTheory.FinLatHeis
open GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
variable {hc : HeisClosedF σ JS JT ξ₀ ψ} {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {w : 𝓞 E}
  {lam : ℕ →* ℂ} {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ)}
namespace GlobalTheory.FinLatHeis
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hS : IsHermND σ JS) (hT : IsHermND σ JT) (hξ : σ ξ₀ = -ξ₀)
    (hR : _root_.UpperTheory.TP.W.IsLatRepL σ JS JT ξ₀ ψ hc Λ w lam Om)
    (L : GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ →ₗ[ℂ] GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ)
    (hL : ∀ x v, L (opFF hc w x v) = opFF hc w x (L v))
    (p : GAF σ JS × GAF σ JT) (f : GlobalTheory.WeilPartsF.thetaSubF σ JS JT ξ₀ ψ) : Om p (L f) = L (Om p f) := by
  have H := isHeis_opFF hσ hS hT hξ hc hR.hw
  have : Om p ∘ₗ L = L ∘ₗ Om p := by
    refine LinearMap.ext_on hR.span ?_
    rintro _ ⟨x, e, he, rfl⟩
    have he' : Fixes (opFF hc w) (latF F E nS nT Λ) (L e) := fun a ha => by rw [← hL, he a ha]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hR.op, hR.op, hL, hR.vac p e he, hR.vac p _ he',
      GlobalTheory.FinWeilO.normOp_comm H lam (hR.sd' p) (hR.fin p) L hL he]
  exact LinearMap.congr_fun this f
end GlobalTheory.FinLatHeis

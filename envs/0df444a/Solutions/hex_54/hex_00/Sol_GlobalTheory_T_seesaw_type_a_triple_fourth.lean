-- Prove2me | solution 1 for GlobalTheory.T.seesaw_type_a_triple_fourth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:59:32.440346+00:00
-- url     : https://prove2.me/submissions/a05c4289-1ab1-49fb-abeb-8f85e4473f87

import Mathlib
import Definitions.hex_ea.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleFourth
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_f7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleFourthStatement
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_69.hex_9c.Thm_GlobalTheory_ArchEigen_exists_param_eigen
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (hKP : GlobalTheory.ThK.KP) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W)
    (hCfg : CfgA B G G₁ H H') (hT : IsTriple B G X om om') (hT₁ : IsTriple B G₁ X om₁ om₁')
    (e : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a')) (he : IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e)
    (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
    (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ)
    (hei : ei ≠ 0) (hev : ∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _)
    (hpure : ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v))
    (K : Subgroup (UA σ G.V.J)) (hK : IsStab B K) (f₀ : SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
    ∃ (m : ℕ) (Λ₁ Λ₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin (b + 2) × Fin (b + 2 + a') → mixedEmbedding.mixedSpace F))
      (π : KAt K (evI F) × idelesAt E (evI F) → EuclideanSpace ℝ (Fin m)) (W' : Set (EuclideanSpace ℝ (Fin m))),
      Continuous π ∧ IsOpen W' ∧ π (1, 1) ∈ W' ∧ (∀ S, IsCompact S → S ⊆ W' → IsCompact (π ⁻¹' S)) ∧
      (∀ p, π p = π (1, 1) → mat p.1.1⁻¹ *ᵥ ((p.2.1 : AE F E) • incV F H.x) = incV F H.x) ∧
      ∀ (p : KAt K (evI F) × idelesAt E (evI F)) (y : Fin b × Fin (b + a') → mixedEmbedding.mixedSpace F),
        ∃ ℓ : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] ℂ,
          (∀ g, ℓ g = ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' p.2.1))) (locOpInf (om (p.1.1, 1)) g)) y) ∧
          ∀ (s : EuclideanSpace ℝ (Fin m)) (g : SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
            ⇑g = GlobalTheory.ArchUniq.schrF (GlobalTheory.ArchUniq.trP F (Fin (b + 2) × Fin (b + 2 + a'))) (Λ₁ s, Λ₂ s) ⇑f₀ →
            ℓ g = Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ s (π p) : ℝ) : ℂ)) * ℓ f₀ := by
  first | exact @GlobalTheory.ArchEigen.exists_param_eigen | exact GlobalTheory.ArchEigen.exists_param_eigen | (intros; apply GlobalTheory.ArchEigen.exists_param_eigen <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.TruncFix.fix_off_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:18:34.899735+00:00
-- url     : https://prove2.me/submissions/50f80e51-d441-4468-adfd-11ca6b03216b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_ad.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesInvariantStatement
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesSphericalStatement
import Definitions.hex_bc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedIdempotentTendstoStatement
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOneStatement
import Definitions.hex_8f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabilizerInertSphereStatement
import Definitions.hex_66.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStable
import Theorems.hex_c0.hex_9b.Thm_GlobalTheory_TruncFix_truncU_mem_KAt
import Theorems.hex_2c.hex_c9.Thm_GlobalTheory_TruncFix_fix_one
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_13.hex_5c.Thm_GlobalTheory_T_exists_lattice_vectors_form_one
import Theorems.hex_3d.hex_5b.Thm_GlobalTheory_T_lattice_stabilizer_inert_sphere
import Theorems.hex_2c.hex_a3.Thm_GlobalTheory_T_unramified_places_invariant
import Theorems.hex_ec.hex_f0.Thm_GlobalTheory_T_unramified_places_spherical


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
noncomputable section
open GlobalTheory GlobalTheory.TruncFix
namespace GlobalTheory.TruncFix
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∃ S₀ : Finset (Pl F), ∀ (S T : Finset (Pl F)) (k : UA σ G.W.J), S₀ ⊆ S → T ⊆ S →
      (∀ u : AF F, At (evI F) u → u • (mat k - 1) = 0) →
      (∀ w ∈ S, ∀ u : AF F, At (evFin F w) u → u • (mat k - 1) = 0) →
      (∀ w, w ∉ S → ∀ γ, (γ * Matrix.transpose (mat k) ∈ latAtV G.V G.W w ↔ γ ∈ latAtV G.V G.W w)) →
      (∀ w, w ∉ S → ∀ γ, (γ * Matrix.transpose (mat k) ∈ latAtV G.V' G.W w ↔ γ ∈ latAtV G.V' G.W w)) →
      (∀ (f : SInf F (Fin a × Fin (a + a'))) (φ : ∀ w : Pl F, (Fin a × Fin (a + a') → Fv F w) → ℂ),
        (∀ w, φ w ∈ SB (Fin a × Fin (a + a') → Fv F w)) → (∀ w ∉ T, φ w = G.M.vac w) →
        om (1, k) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) ∧
      (∀ (f : SInf F (Fin a' × Fin (a + a'))) (φ : ∀ w : Pl F, (Fin a' × Fin (a + a') → Fv F w) → ℂ),
        (∀ w, φ w ∈ SB (Fin a' × Fin (a + a') → Fv F w)) → (∀ w ∉ T, φ w = G.M'.vac w) →
        om' (1, k) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT
  classical
  obtain ⟨S₁, h₁⟩ := GlobalTheory.T.unramified_places_invariant hKP.base F E σ B a a' G X om om' hT
  obtain ⟨S₂, h₂⟩ := GlobalTheory.T.unramified_places_spherical hKP.base F E σ B a a' G X om om' hT
  obtain ⟨m, x, y, hxy, hsum⟩ := GlobalTheory.T.exists_lattice_vectors_form_one F E σ B a G.V _ _ hT.geo.hV (by have := hT.geo.lt; omega)
  refine ⟨S₁ ∪ S₂, fun S T k hS hTS hinf hSk hlat _ => ?_⟩
  have hK : ∀ v, v ∉ S → truncU {v} k ∈ GlobalTheory.InertSph.KAt σ G.W v := fun v hv =>
    truncU_mem_KAt G.W v k (GlobalTheory.T.lattice_stabilizer_inert_sphere F E σ B a (a + a') G.V G.W _ _ hT.geo.hV m x y hxy hsum v k (hlat v hv))
  refine ⟨fun f φ hSB hvac => ?_, fun f φ hSB hvac => ?_⟩
  · exact fix_one G.M B.ψ hT.geo.hM om hT.weil.2.2 S T k hTS hinf hSk
      (fun v hv => h₁ v (fun h => hv (hS (Finset.mem_union_left _ h))) _ (hK v hv)) f φ hSB hvac
  · exact fix_one G.M' B.ψ hT.geo.hM' om' hT.weil'.2.2 S T k hTS hinf hSk
      (fun v hv => h₂ v (fun h => hv (hS (Finset.mem_union_right _ h))) _ (hK v hv)) f φ hSB hvac
end GlobalTheory.TruncFix

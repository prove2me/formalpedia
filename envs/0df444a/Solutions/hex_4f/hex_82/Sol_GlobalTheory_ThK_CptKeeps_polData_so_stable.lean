-- Prove2me | solution 1 for GlobalTheory.ThK.CptKeeps.polData_so_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:35:33.621802+00:00
-- url     : https://prove2.me/submissions/5b5060cd-a088-41c1-b2fb-2ea50c6dbda3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryEquivStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_f6.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLatticeVectorIdentity
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_ThK_CptKeeps_isPair_smaller
import Theorems.hex_e9.hex_5b.Thm_GlobalTheory_ThK_CptKeeps_acts_pure
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_72.hex_dc.Thm_GlobalTheory_T_polynomial_datum_action_of_pair
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_T_weil_representation_unitary_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory.ThK.CptKeeps
namespace GlobalTheory.ThK.CptKeeps
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ k ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ G.V' B.emb, ∀ Φ ∈ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), om' (k, 1) Φ ∈ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hm k hk Φ hΦ
  have hP := isPair_smaller hm.triple
  have h1 : (1 : UA σ G.W.J) ∈ UAt σ G.W (evI F) := by
    intro u _
    show u • (mat (1 : UA σ G.W.J) - 1) = 0
    have : mat (1 : UA σ G.W.J) = 1 := rfl
    rw [this, sub_self, smul_zero]
  obtain ⟨T, hT1, -⟩ := GlobalTheory.T.weil_representation_unitary_equiv hKP F E σ B a' (a + a') G.V' G.W G.M' X.α (X.α / X.β) om'
    G.q (a' - G.q) (a + a' - (G.p + G.q)) (G.p + G.q) hP.base hP.herm hP.skew hP.good hP.weil k hk.1 1 h1
  obtain ⟨D, hDmem, hD⟩ := (GlobalTheory.T.polynomial_datum_action_of_pair hKP.base F E σ B a' (a + a') G.V' G.W G.M' X.α (X.α / X.β) om'
    G.q (a' - G.q) (a + a' - (G.p + G.q)) (G.p + G.q) hP).2.1 k hk
  have hTpol : ∀ f ∈ G.M'.Pol B.ψ B.emb, T f ∈ G.M'.Pol B.ψ B.emb := fun f hf => by
    rw [(hD f hf (T f)).1 (hT1 f)]; exact hDmem f hf
  have hpure := fun f φ hSB hvac => acts_pure hP.good (Op := om' (k, 1)) (T := T) hT1 f φ hSB hvac
  refine ⟨?_, ?_⟩
  · have hle : PolData B G.M' ≤ (PolData B G.M').comap (om' (k, 1)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨f, hf, φ, hSB, hvac, rfl⟩
      show om' (k, 1) (pure f φ) ∈ PolData B G.M'
      rw [hpure f φ hSB hvac]
      exact Submodule.subset_span ⟨T f, hTpol f hf, φ, hSB, hvac, rfl⟩
    exact hle hΦ.1
  · have hle : G.M'.So B.ψ B.τ₁ ≤ (G.M'.So B.ψ B.τ₁).comap (om' (k, 1)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨f, φ, hSB, hvac, h₁, rfl⟩
      show om' (k, 1) (pure f φ) ∈ G.M'.So B.ψ B.τ₁
      rw [hpure f φ hSB hvac]
      exact Submodule.subset_span ⟨T f, φ, hSB, hvac, h₁, rfl⟩
    exact hle hΦ.2
end GlobalTheory.ThK.CptKeeps

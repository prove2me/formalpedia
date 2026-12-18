-- Prove2me | solution 1 for GlobalTheory.T.nonzero_theta_pure_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:16:44.963155+00:00
-- url     : https://prove2.me/submissions/914b8fe1-6ebe-42d5-98d1-bb613dcb79ad

import Mathlib
import Definitions.hex_49.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensor
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_01.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensorStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_17.hex_35.Thm_GlobalTheory_ThK_PureNonzero_exists_pure_ne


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
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → (∃ Φ ∈ PolData B G.M, G.M.I om Φ ≠ 0) →
    ∃ f ∈ G.M.Pol B.ψ B.emb, ∃ φ : ∀ v : Pl F, (Fin a × Fin (a + a') → Fv F v) → ℂ,
      (∀ v, φ v ∈ SB _) ∧ (∀ᶠ v in cofinite, φ v = G.M.vac v) ∧ ∃ h, G.M.I om (pure f φ) h ≠ 0 := by
  first | exact @GlobalTheory.ThK.PureNonzero.exists_pure_ne | exact GlobalTheory.ThK.PureNonzero.exists_pure_ne | (intros; apply GlobalTheory.ThK.PureNonzero.exists_pure_ne <;> assumption)
end _root_.GlobalTheory.T

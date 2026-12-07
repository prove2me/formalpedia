-- Prove2me | solution 1 for GlobalTheory.T.seesaw_type_a_local_part_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:46:31.019557+00:00
-- url     : https://prove2.me/submissions/2e06e5fb-9edc-4f73-ae76-ac8aeeaaaf70

import Mathlib
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartHypothesis
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_01.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartHypothesisStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_43.hex_df.Thm_GlobalTheory_VanishLocInvA_inv_local
import Theorems.hex_51.hex_a2.Thm_GlobalTheory_VanishLocInv_inv_local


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
open GlobalTheory.Doubling (absE)
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {b a' : ℕ}
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')),
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, GlobalTheory.ThK.LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (u : Matrix (Fin (b + 2)) (Fin (b + 2 + a')) (AE F E)), u ∈ isoA H H' → At (evFin F v) u →
    ∀ φ ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → Fv F v),
      ev v (schr (GlobalTheory.LatVac.psiAt B.ψ v) (GlobalTheory.LatVac.locCo G.M.co v u) φ) = ev v φ := by
  first | exact @GlobalTheory.VanishLocInvA.inv_local | exact GlobalTheory.VanishLocInvA.inv_local | (intros; apply GlobalTheory.VanishLocInvA.inv_local <;> assumption)
end _root_.GlobalTheory.T

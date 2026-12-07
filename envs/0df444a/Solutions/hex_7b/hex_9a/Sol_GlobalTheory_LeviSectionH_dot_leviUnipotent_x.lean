-- Prove2me | solution 1 for GlobalTheory.LeviSectionH.dot_leviUnipotent_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:37.267077+00:00
-- url     : https://prove2.me/submissions/b1e2474f-b171-4581-b661-dcf34fafef72

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosed
import Theorems.hex_20.hex_6e.Thm_GlobalTheory_LeviSectionH_mat_leviU_mulVec_incV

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.LeviSectionH
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {x y : Fin n → E} (hσ : ∀ e, σ (σ e) = e) (hJ : ∀ i j, σ (J j i) = J i j)
  (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
include hσ hJ hxx hyy hxy
namespace GlobalTheory.LeviSectionH
theorem _root_.solution (t : (AE F E)ˣ) :
    (mat (leviU x y hσ hJ hxx hyy hxy t) *ᵥ incV F x) ⬝ᵥ (incM F J *ᵥ cv (cA σ).toRingHom (incV F y)) = t := by
  obtain ⟨_, _, _, h3, _⟩ := rels hσ hJ hxx hyy hxy
  rw [mat_leviU_mulVec_incV, smul_dotProduct, h3, smul_eq_mul, mul_one]
end GlobalTheory.LeviSectionH

-- Prove2me | solution 1 for GlobalTheory.T.cone_midset_isotropic_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:35.965779+00:00
-- url     : https://prove2.me/submissions/ef5b0a71-7d04-4a5c-866a-351496e251bc

import Mathlib
import Definitions.hex_e9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMidsetIsotropicVector
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMidsetIsotropicVectorStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ea.hex_b0.Thm_GlobalTheory_ConeSmallMidJB_IsoMid_exists_isotropic_of_mid
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
open GlobalTheory.ConeSmallMidJB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ X om om', IsTriple B G X om om' →
    ∀ T : Set (UA σ G.W.J), T ⊆ ratU σ G.W.J → ∀ t ∈ GlobalTheory.ConeSmallSer.midSet H'.x T, ∃ z : Fin (a + b) → E, z ≠ 0 ∧ form σ G₁.W.J z z = 0 := by
  first | exact @GlobalTheory.ConeSmallMidJB.IsoMid.exists_isotropic_of_mid | exact GlobalTheory.ConeSmallMidJB.IsoMid.exists_isotropic_of_mid | (intros; apply GlobalTheory.ConeSmallMidJB.IsoMid.exists_isotropic_of_mid <;> assumption)
end _root_.GlobalTheory.T

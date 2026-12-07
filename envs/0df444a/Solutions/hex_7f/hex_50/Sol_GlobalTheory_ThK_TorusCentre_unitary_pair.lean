-- Prove2me | solution 1 for GlobalTheory.ThK.TorusCentre.unitary_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:54:32.761675+00:00
-- url     : https://prove2.me/submissions/9b10025c-decd-4c25-b3f4-dad52ee6f14d

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_98.hex_24.Thm_GlobalTheory_ThK_TorusCentre_mulVec_dot
import Theorems.hex_1a.hex_28.Thm_GlobalTheory_ThK_TorusCentre_map_mulVec_fun
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ} {J : Matrix (Fin d) (Fin d) E}
namespace GlobalTheory.ThK.TorusCentre
theorem _root_.solution (g : UA σ J) (a b : Fin d → AE F E) :
    (mat g *ᵥ a) ⬝ᵥ incM F J *ᵥ (fun i => (cA σ).toRingHom ((mat g *ᵥ b) i)) =
      a ⬝ᵥ incM F J *ᵥ (fun i => (cA σ).toRingHom (b i)) := by
  have hg : (mat g)ᵀ * incM F J * (mat g).map (cA σ).toRingHom = incM F J := g.2
  rw [map_mulVec_fun, mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]
end GlobalTheory.ThK.TorusCentre

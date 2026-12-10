-- Prove2me | solution 1 for Formalism.L2.Col.th_fLoc_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:37.007863+00:00
-- url     : https://prove2.me/submissions/79599f80-b446-4ff0-bdd4-c05be8780884

import Definitions.hex_89.hex_ba.Def_Formalism_LocalToGlobal_Columns_JointLevelFrameZero
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_ab.hex_48.Thm_Formalism_L2_Col_rll_cp_mul
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_f2.hex_a6.Thm_Formalism_L2_Col_rll_fLoc_eq_zero
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.Col
theorem _root_.solution (h : BasePi ST π) (a : Formalism.BasicNotions.intV E v)
    (ha : (a : E ⊗[F] v.adicCompletion F) = inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E π)) (m : fMod hc n ST v) :
    a • m = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ m
  show a • fLoc hc n ST v x = 0
  rw [← map_smul, rll_fLoc_eq_zero, rll_baseKer_eq n h, rll_mem_loc_dLat n v _ (div_ne_zero h.star_ne_zero h.coe_ne_zero)]
  have hx : x.1 ∈ Formalism.L2.Herm.locL v (rll_dLat n (star (algebraMap (𝓞 E) E π))) := by
    rw [← rll_dualV_eq hc n v h]; exact x.2
  rw [rll_mem_loc_dLat n v _ h.star_ne_zero] at hx
  refine ⟨fun i hi => mul_mem a.2 (hx.1 i hi), ?_⟩
  show inclE (F := F) (v.adicCompletion F) (star (algebraMap (𝓞 E) E π) / algebraMap (𝓞 E) E π) *
    ((a : E ⊗[F] v.adicCompletion F) * x.1 (lastIdx n)) ∈ Formalism.BasicNotions.intV E v
  rw [ha, rll_cp_mul v h]
  exact hx.2
end Formalism.L2.Col

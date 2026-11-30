-- Prove2me | solution 1 for Formalism.L2.Col.vl_inv_mem_intW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:13:54.494135+00:00
-- url     : https://prove2.me/submissions/872901be-0bd2-4630-9f51-d5ff950afbb8

import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Theorems.hex_52.hex_02.Thm_Formalism_L2_Col_vl_mem_intW_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_ea.Thm_Formalism_L2_DIV_lc_ne_zero_of_notMem
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
include hval
namespace Formalism.L2.Col
theorem _root_.solution (w : Pl.Pl) {t : 𝓞 K} (ht : t ∉ (pw w).asIdeal) : (algebraMap (𝓞 K) K t)⁻¹ ∈ intW Pl w := by
  rw [vl_mem_intW_iff Pl pw hval]
  refine ⟨t, ht, ?_⟩
  have h0 : algebraMap (𝓞 K) K t ≠ 0 := by
    intro h
    exact lc_ne_zero_of_notMem (pw w) ht (by exact_mod_cast (FaithfulSMul.algebraMap_injective (𝓞 K) K) (h.trans (map_zero _).symm))
  rw [Algebra.smul_def, mul_inv_cancel₀ h0]
  exact Submodule.mem_one.2 ⟨1, map_one _⟩
end Formalism.L2.Col

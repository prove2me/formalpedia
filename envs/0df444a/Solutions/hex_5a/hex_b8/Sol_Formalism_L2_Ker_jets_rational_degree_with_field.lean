-- Prove2me | solution 1 for Formalism.L2.Ker.jets_rational_degree_with_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:57:47.528582+00:00
-- url     : https://prove2.me/submissions/9a1ff494-ef9b-4429-b7a3-01d1b3bce9fd

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_66.hex_0a.Thm_Formalism_L2_Ker_withK_thInd
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
namespace Formalism.L2.Ker
theorem _root_.solution : JetsRatDegWithK := by
  intro X A M _ _ hM a b Sall D dg hle N N' c x hr m hm
  have hz : (A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd Sall N N' c x) m ∈ A.jetFieldDeg a b Sall D dg :=
    IntermediateField.subset_adjoin ℚ _ ⟨N, N', c, x, m, hr, hm, rfl⟩
  refine ⟨⟨_, hle hz⟩, ?_⟩
  exact congrArg (fun G => (A.chiF a b N N')⁻¹ * jetC A.cD G m) (withK_thInd A M hM Sall N N' c x).symm
end Formalism.L2.Ker

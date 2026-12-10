-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TwP.extM_mulVec_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:52.669953+00:00
-- url     : https://prove2.me/submissions/aec295ad-f0fa-4ad9-be8b-348ec755663f

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d5.hex_5d.Thm_GlobalTheory_Mem_Col2_TilX_extM_mulVec_iC
import Theorems.hex_4e.hex_f5.Thm_GlobalTheory_Mem_Col2_TilX_extM_mulVec_iL
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwP
open GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable {A : Type} [CommRing A] {N n : ℕ} (hN : N = n + 1)
namespace GlobalTheory.Mem.Col2.TwP
theorem _root_.solution (g : Matrix (Fin n) (Fin n) A) (z : Fin N → A) (hz : ∀ b, b ≠ Br.iL hN → z b = 0) :
    extM hN g *ᵥ z = z := by
  funext b
  by_cases e : b = Br.iL hN
  · subst e
    rw [extM_mulVec_iL]
  · have hb : b.1 < n := by
      have h3 := b.2
      have h4 : b.1 ≠ n := fun h => e (Fin.ext h)
      omega
    have e2 : b = Br.iC hN ⟨b.1, hb⟩ := Fin.ext rfl
    rw [e2, extM_mulVec_iC]
    have : iniH hN z = 0 := by
      funext i
      refine hz _ fun h => ?_
      have := congrArg Fin.val h
      exact absurd this (Nat.ne_of_lt i.2)
    rw [this, Matrix.mulVec_zero]
    exact (hz _ (by rw [← e2]; exact e)).symm
end GlobalTheory.Mem.Col2.TwP

-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TwP.eq_extM_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:48.330492+00:00
-- url     : https://prove2.me/submissions/b8999edf-49de-4d2d-9eaa-4fff66eab133

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_d5.hex_5d.Thm_GlobalTheory_Mem_Col2_TilX_extM_mulVec_iC
import Theorems.hex_4e.hex_f5.Thm_GlobalTheory_Mem_Col2_TilX_extM_mulVec_iL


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
theorem _root_.solution (g : Matrix (Fin n) (Fin n) A) (G : Matrix (Fin N) (Fin N) A)
    (h1 : ∀ x, iniH hN (G *ᵥ x) = g *ᵥ iniH hN x) (h2 : ∀ x, (G *ᵥ x) (Br.iL hN) = x (Br.iL hN)) : G = extM hN g := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  funext b
  by_cases e : b = Br.iL hN
  · subst e
    rw [h2, extM_mulVec_iL]
  · have hb : b.1 < n := by
      have h3 := b.2
      have h4 : b.1 ≠ n := fun h => e (Fin.ext h)
      omega
    have e2 : b = Br.iC hN ⟨b.1, hb⟩ := Fin.ext rfl
    rw [e2, extM_mulVec_iC]
    exact congrFun (h1 _) _
end GlobalTheory.Mem.Col2.TwP

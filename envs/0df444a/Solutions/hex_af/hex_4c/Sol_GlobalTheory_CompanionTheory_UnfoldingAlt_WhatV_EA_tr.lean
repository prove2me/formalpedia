-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV.EA_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:56.168101+00:00
-- url     : https://prove2.me/submissions/0fe4398c-6c9a-4c29-a036-6c17d264a2f1

import Mathlib
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInvStatement
import Definitions.hex_b5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
import Definitions.hex_5b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompatStatement
import Definitions.hex_f4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecayStatement
import Definitions.hex_e2.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
import Definitions.hex_78.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvPropertiesStatement
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_04.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSpaceTransposeInverse
import Theorems.hex_11.hex_09.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_WhatV_tr_eq_fun
import Theorems.hex_5d.hex_30.Thm_GlobalTheory_T_lie_action_comp_transposeInv
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV
theorem _root_.solution (W : G3 → ℂ) (hW : IsArchSmooth W) (h : IsArchSmooth (tr W)) (i j : Fin 3) :
    ((EA i j ⟨tr W, h⟩ : archSmooth ℚ 3) : G3 → ℂ) =
      tr (-((EA j i ⟨W, hW⟩ : archSmooth ℚ 3) : G3 → ℂ)) := by
  have e := tr_eq_fun W
  have h' : IsArchSmooth (fun g : G3 => W ((w3 * ti (dia dl3)) * ti g)) := e ▸ h
  have key := GlobalTheory.T.lie_action_comp_transposeInv ⟨W, hW⟩ (w3 * ti (dia dl3)) i j h'
  have hs : (⟨tr W, h⟩ : archSmooth ℚ 3) =
      ⟨fun g : G3 => W ((w3 * ti (dia dl3)) * ti g), h'⟩ := Subtype.ext e
  rw [hs]
  refine key.trans ?_
  rw [tr_eq_fun]
  rfl
end GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV

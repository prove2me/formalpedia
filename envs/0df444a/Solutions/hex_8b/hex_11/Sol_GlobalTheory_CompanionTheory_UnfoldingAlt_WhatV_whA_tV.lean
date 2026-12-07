-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV.whA_tV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:08.982633+00:00
-- url     : https://prove2.me/submissions/e0d6820b-c2b7-488c-aa22-ffa6b9f7528c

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
import Theorems.hex_af.hex_4c.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_WhatV_EA_tr
import Theorems.hex_71.hex_09.Thm_GlobalTheory_T_archSmooth_comp_transposeInv
import Theorems.hex_8e.hex_ae.Thm_GlobalTheory_T_open_subgroup_transposeInv_compat
import Theorems.hex_8d.hex_85.Thm_GlobalTheory_T_whittaker_GL3_adelic_decay
import Theorems.hex_61.hex_4f.Thm_GlobalTheory_T_whittaker_transform_properties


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
theorem _root_.solution : ∀ V : Submodule ℂ (G3 → ℂ), WhA V → WhA (tV V) := by
  intro V hV
  have mem : ∀ {W : G3 → ℂ}, W ∈ V → tr W ∈ tV V := fun hW =>
    Submodule.mem_map_of_mem (f := trL) hW
  have arch : ∀ F ∈ tV V, IsArchSmooth F := by
    rintro _ ⟨W, hW, rfl⟩
    change IsArchSmooth (tr W)
    rw [tr_eq_fun]
    exact GlobalTheory.T.archSmooth_comp_transposeInv W (hV.arch W hW) _
  refine ⟨?_, ?_, ?_, arch, ?_, ?_, ?_⟩
  · rintro _ ⟨W, hW, rfl⟩ h
    have e : (fun g => trL W (g * h)) = tr (fun x => W (x * ti h)) :=
      funext fun g => GlobalTheory.T.whittaker_transform_properties.2.1 W h g
    rw [e]
    exact mem (hV.stable W hW (ti h))
  · rintro _ ⟨W, hW, rfl⟩
    exact GlobalTheory.T.whittaker_transform_properties.2.2.2.1 W (hV.psi W hW)
  · rintro _ ⟨W, hW, rfl⟩
    exact GlobalTheory.T.whittaker_transform_properties.2.2.2.2 W (hV.cen W hW)
  · rintro _ ⟨W, hW, rfl⟩
    obtain ⟨U₀, hU₀⟩ := hV.level W hW
    obtain ⟨U₁, hU₁⟩ := GlobalTheory.T.open_subgroup_transposeInv_compat U₀
    refine ⟨U₁, fun g u hu => ?_⟩
    obtain ⟨u', hu', hti⟩ := hU₁ u hu
    change tr W (g * finEmb ℚ 3 u) = tr W g
    rw [GlobalTheory.T.whittaker_transform_properties.1 W, GlobalTheory.T.whittaker_transform_properties.1 W, hti, ← mul_assoc]
    exact hU₀ _ u' hu'
  · rintro _ ⟨W, hW, rfl⟩ i j
    have h : IsArchSmooth (tr W) := arch _ (mem hW)
    change ((EA i j ⟨tr W, h⟩ : archSmooth ℚ 3) : G3 → ℂ) ∈ tV V
    rw [EA_tr W (hV.arch W hW) h i j]
    exact mem (V.neg_mem (hV.lie W hW j i))
  · rintro _ ⟨W, hW, rfl⟩
    exact GlobalTheory.T.whittaker_GL3_adelic_decay W (hV.cen W hW) (hV.gauge W hW)
end GlobalTheory.CompanionTheory.UnfoldingAlt.WhatV

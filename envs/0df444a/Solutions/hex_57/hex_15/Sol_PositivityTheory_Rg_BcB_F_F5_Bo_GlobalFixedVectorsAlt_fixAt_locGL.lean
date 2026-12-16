-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt.fixAt_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:33.947669+00:00
-- url     : https://prove2.me/submissions/1a5033b4-e38e-4c40-bebb-b30018677bbe

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_50.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EventuallySatV
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsIrreducibleIff
import Definitions.hex_09.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_GlobFix
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_72.hex_2c.Thm_GlobalTheory_CuspRep_LocSph_comm_locGL
import Theorems.hex_50.hex_57.Thm_GlobalTheory_CuspRep_LocUniq_comm_locGL
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CuspRep.LocEx
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo
open PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt
theorem _root_.solution {Kf : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin N) (w.adicCompletion E))}
    {u w : HeightOneSpectrum (𝓞 E)} (h : u ≠ w) {χ : Sm E N} (hχ : FixAt Kf u χ)
    (g : GL (Fin N) (w.adicCompletion E)) : FixAt Kf u (finRep E N (locGL E N w g) χ) := by
  intro k hk
  rw [← Module.End.mul_apply, ← map_mul,
    LocSph.comm_locGL w (locGL E N u k) (pLoc_locGL_of_ne (Ne.symm h) k) g, map_mul, Module.End.mul_apply,
    hχ k hk]
end PositivityTheory.Rg.BcB.F.F5.Bo.GlobalFixedVectorsAlt

-- Prove2me | solution 1 for GlobalTheory.TwLat.Unimod.c_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:31:46.583244+00:00
-- url     : https://prove2.me/submissions/46d1b5d7-321a-4811-b8e5-7d51dd66c38c

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat
open Formalism.UG
open GlobalTheory.TwLat.Unimod
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K)
namespace GlobalTheory.TwLat.Unimod
theorem _root_.solution {x : K.E} (hx : x ∈ (algebraMap K.O K.E).range) : K.c x ∈ (algebraMap K.O K.E).range := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, hz⟩ := K.c_int y
  exact ⟨z, hz.symm⟩
end GlobalTheory.TwLat.Unimod

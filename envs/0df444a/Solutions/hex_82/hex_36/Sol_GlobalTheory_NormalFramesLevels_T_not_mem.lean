-- Prove2me | solution 1 for GlobalTheory.NormalFramesLevels.T_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:51.027579+00:00
-- url     : https://prove2.me/submissions/c26c6127-6357-4cf4-b566-c1bbccea244c

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Theorems.hex_30.hex_5c.Thm_Formalism_BasicNotions_D7_T_mod_g
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_b4.hex_f9.Thm_Formalism_L2_Host_PiBar_overP
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}
namespace GlobalTheory.NormalFramesLevels
theorem _root_.solution (P : Formalism.L2.Host.PiBar D.host) {l : Fin 2} {PP : Pl D.host.E} (h : P.Div l PP) :
    ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal := by
  intro hTm
  have hg : ((D.host.g l : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := P.overP h
  have hmod : D.sp.T % D.host.g l = 1 := by
    rw [D.sp_T]
    exact D.T_mod_g D.u₀ l
  have hdiv := Nat.div_add_mod D.sp.T (D.host.g l)
  rw [hmod] at hdiv
  have hE : ((D.sp.T : ℕ) : 𝓞 D.host.E) =
      ((D.host.g l : ℕ) : 𝓞 D.host.E) * ((D.sp.T / D.host.g l : ℕ) : 𝓞 D.host.E) + 1 := by
    exact_mod_cast hdiv.symm
  rw [hE] at hTm
  have h1 : (1 : 𝓞 D.host.E) ∈ PP.asIdeal :=
    (Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ hg)).mp hTm
  exact PP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
end GlobalTheory.NormalFramesLevels

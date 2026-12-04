-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tcAt_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:17:10.089057+00:00
-- url     : https://prove2.me/submissions/134596e0-b63a-409b-8391-d3f0300d3f2a

import Mathlib
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Theorems.hex_8b.hex_3e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_co_coE_symm
import Theorems.hex_2b.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ZBasis_basis_coe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
open Classical
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (Z : ZBasis ((D.fm u).lam 0)) (v : InfinitePlace D.what₂.LL) (i : Z.J0) (c c'' : (D.mem u).C.cls 0) :
    tcAt CV v c'' ((coE CV hTV).symm (Pi.single c (Z.basis D.what₂.LL i))) =
      if c'' = c then ((rhoK ((D.fm u).lam 0) (invFr CV v c) (Z.basis ℂ i) : VV ℂ ((D.fm u).lam 0)) : Pol ℂ D.what₂.Tau (D.R.N 0))
      else 0 := by
  unfold tcAt
  rw [co_coE_symm]
  by_cases h : c'' = c
  · subst h
    rw [if_pos rfl, Pi.single_eq_same, Z.basis_coe, MvPolynomial.map_map,
      show v.embedding.comp (Int.castRingHom D.what₂.LL) = Int.castRingHom ℂ from Subsingleton.elim _ _, ← Z.basis_coe ℂ i]
    rfl
  · rw [if_neg h, Pi.single_eq_of_ne h, Submodule.coe_zero, map_zero, map_zero]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality

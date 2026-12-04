-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.framesStep_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:48:16.748827+00:00
-- url     : https://prove2.me/submissions/2b208a42-574a-4f6f-9c63-264c5bad8cd9

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Theorems.hex_3b.hex_83.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isLattice_between
import Theorems.hex_bc.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_M_ne_zero
import Theorems.hex_8f.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_framesStep_of_gen
import Theorems.hex_54.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_genMod
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : FullTied D) (u : D.what₂.Word) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) :
    FramesStep D u i := by
  refine framesStep_of_gen X u i h1 hm (genMod _ (M_ne_zero D u) _ ?_)
  set lev := X.base.lev u i h1 hm
  have hLb : Submodule.IsLattice D.host.E lev.Lb := ⟨Module.Finite.iff_fg.1 lev.Lb_fin, lev.Lb_span⟩
  exact Module.Finite.iff_fg.2
    (isLattice_between lev.Lb _ hLb lev.Lb_int _ (D.mem u).A.T_prime.ne_zero lev.Lb_dual).fg
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality

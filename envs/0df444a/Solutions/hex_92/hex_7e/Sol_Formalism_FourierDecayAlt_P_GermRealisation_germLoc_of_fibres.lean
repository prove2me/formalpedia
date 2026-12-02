-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRealisation.germLoc_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:10:03.132435+00:00
-- url     : https://prove2.me/submissions/c41f694b-2759-483c-b05a-16868f0155bc

import Definitions.hex_5c.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfRealised
import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Theorems.hex_e1.hex_94.Thm_Formalism_FourierDecayAlt_P_GermRealisation_germLoc_of_realised


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRealisation
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
attribute [instance] FibreGerm.nag FibreGerm.ips FibreGerm.cs
namespace Formalism.FourierDecayAlt.P.GermRealisation
theorem _root_.solution {S : C.HidaSetting E Wp Wq} {v : Fin S.f} (hI : JC.ThmPIntPlace S v fun i => KB.dlB S i 1)
    (hg1 : 0 < S.G.g1) (hg2 : 0 < S.G.g2) (hF : GermFibres S v) (hC : GermCont S v) : KB.GermLoc S v := by
  apply germLoc_of_realised _ hC
  intro ε hε b s hb hs hbs a ha Y hY
  obtain ⟨R⟩ := hF ε hε b s hb hs hbs a ha Y hY
  exact ⟨R.toGermReal hI hg1 hg2 hε hb hs hbs ha hY⟩
end Formalism.FourierDecayAlt.P.GermRealisation

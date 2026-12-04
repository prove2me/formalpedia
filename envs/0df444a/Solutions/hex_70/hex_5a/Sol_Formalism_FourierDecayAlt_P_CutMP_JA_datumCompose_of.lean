-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.datumCompose_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:12:54.927776+00:00
-- url     : https://prove2.me/submissions/fd9b7e46-6b52-48a3-90c6-ba170ec07c41

import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Theorems.hex_b4.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumCoef_pos
import Theorems.hex_af.hex_33.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumCoef_adj
import Theorems.hex_46.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumCoef_eqv
import Theorems.hex_d3.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_datumCoef_ckOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
open Formalism.QuantumDeterminants
open scoped ComplexConjugate Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (h : DatumBd) : DatumCompose := by
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T v Bg a a' ι Φ Φa hBg hD hΦ
  refine ⟨datumCoef S T v Φ a a' ι, datumCoef S T v Φa a a' ι, datumCoef_adj S T v a a' ι Φ Φa hΦ,
    datumCoef_ckOn S T v a a' ι hD Φ hΦ.1, datumCoef_ckOn S T v a a' ι hD Φa hΦ.2.1,
    datumCoef_eqv S T v a a' ι hD Φ (fun h hh h' hh' a0 a0' ι0 X => (hΦ.2.2.2 h hh h' hh' a0 a0' ι0 X).1),
    datumCoef_eqv S T v a a' ι hD Φa (fun h hh h' hh' a0 a0' ι0 X => (hΦ.2.2.2 h hh h' hh' a0 a0' ι0 X).2),
    h E Wp Wq S T v Bg a a' ι Φ hBg hD hΦ.1, h E Wp Wq S T v Bg a a' ι Φa hBg hD hΦ.2.1,
    fun g hg => datumCoef_pos S T v a a' ι Φ hg⟩
end Formalism.FourierDecayAlt.P.CutMP.JA

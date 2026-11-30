-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.stmt_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:51:46.600311+00:00
-- url     : https://prove2.me/submissions/0aa3ab79-b7e4-4e6a-9d7f-132eb7fee1ac

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_ee.hex_92.Thm_Formalism_MainNotions_StandardLattice_levelStatement_eventually
import Theorems.hex_19.hex_84.Thm_Formalism_MainNotions_StandardLattice_formalDegreeBound_of_general
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_StandardLattice_weylLawStatement_eventually
import Theorems.hex_21.hex_74.Thm_Formalism_MainNotions_StandardLattice_stmt2All_of
import Theorems.hex_cb.hex_26.Thm_Formalism_MainNotions_StandardLattice_massStatement_of_volume
import Theorems.hex_3d.hex_c9.Thm_Formalism_MainNotions_StandardLattice_levelStatement_reduction
import Theorems.hex_b9.hex_b6.Thm_Formalism_MainNotions_StandardLattice_stmt_of_items


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (eps C0 C3 : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) (hC3 : 0 ≤ C3) :
    ∃ C x0 : ℝ, ∀ (D : D7) (Lv : LevelData D) (sc : Scale), sc.eps = eps → x0 ≤ sc.x →
      Conclusion1 D → (Conclusion1 D → SiegelMassRatioCM) → (Conclusion1 D → VolTie D → Conclusion2 D ∧ DefiniteVolumeEqMass D) → TheoremThreeCompactDual D C3 →
      Conclusion4p D Lv → (VolumeMass D → adm17 D Lv → ClassNumberFormula₂ D Lv) → LandherrSmall D →
      Stmt D Lv sc C3 C0 C := by
  obtain ⟨C, hC⟩ := weylLawStatement_eventually eps C0 C3 h1 h2 hC3
  obtain ⟨x0, hx0⟩ := levelStatement_eventually eps C3 C0 h1
  exact ⟨C, x0, fun D Lv sc he hx o1 o2 o3 o4 o5 o6 o7 =>
    stmt_of_items D Lv sc C3 C0 C o1 (stmt2All_of D o2) (massStatement_of_volume D o3) o4 (formalDegreeBound_of_general D C3)
      (levelStatement_reduction D Lv C3 o5 o6 o7) (hx0 D Lv sc he hx) (hC D sc he)⟩
end Formalism.MainNotions.StandardLattice

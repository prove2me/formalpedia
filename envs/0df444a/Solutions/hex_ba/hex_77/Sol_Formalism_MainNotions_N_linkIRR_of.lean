-- Prove2me | solution 1 for Formalism.MainNotions.N.linkIRR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:05.040335+00:00
-- url     : https://prove2.me/submissions/11cb53bf-c4e0-458d-998d-2e2339ca597c

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_c5.hex_17.Thm_Formalism_MainNotions_N_parX
import Theorems.hex_08.hex_11.Thm_Formalism_MainNotions_N_parO
import Theorems.hex_65.hex_d6.Thm_Formalism_MainNotions_N_all_rows_count_pos
import Theorems.hex_6a.hex_cf.Thm_Formalism_MainNotions_N_delpNonnegF_of
import Theorems.hex_e5.hex_1c.Thm_Formalism_MainNotions_N_linkIRR_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (A : ∀ x (i : Fm.Ix x), Formalism.MainNotions.ArithmeticCylinders.AllRows (Fm.D x i))
    (hS : Formalism.MainNotions.ArithmeticCylinders.KudlaFamilyStatement Fm A) (n₀ : ℕ) (Alev C₃ c₃ cb CL x₂ : ℝ) (hc : 0 < c₃)
    (hA : ∀ x ≥ x₂, ∀ i : Fm.Ix x, Formalism.MainNotions.ArithmeticCylinders.Adm2 (Fm.D x i) (A x i) n₀ Alev C₃ c₃ cb CL) :
    LinkIRR Fm := by
  have hP := hS.2 n₀ Alev C₃ c₃ cb CL x₂ hc hA (parO Fm)
  have hD : DallPosF Fm :=
    ⟨x₂, fun x hx i => all_rows_count_pos _ (A x i) n₀ Alev C₃ c₃ cb CL hc (hA x hx i)⟩
  exact (linkIRR_iff Fm).mpr ⟨delpNonnegF_of Fm hD, hP.2 (parX Fm)⟩
end Formalism.MainNotions.N

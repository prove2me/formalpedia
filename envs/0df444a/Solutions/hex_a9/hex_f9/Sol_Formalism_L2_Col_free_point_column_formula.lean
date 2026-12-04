-- Prove2me | solution 1 for Formalism.L2.Col.free_point_column_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:44.076707+00:00
-- url     : https://prove2.me/submissions/c11a4b67-6be1-460e-91ad-8aca52cbede1

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_99.hex_d2.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_fillMatrix_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (y : HomE E n' n) (t : Loc.FC n' (c + 1) n c → E) (l : Fin (n + c)) (s : Fin (n' + (c + 1))) :
    Loc.xx1 y t (Pi.single s 1) l =
      if hf : Loc.IsFree n' n c l.1 s.1 then t ⟨(l, s), hf⟩ else PI.UnfoldEquiv.UnitaryGroupMassFormula.base y l s :=
  PI.UnfoldEquiv.UnitaryGroupMassFormula.fillMatrix_single y t l s
end Formalism.L2.Col

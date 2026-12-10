-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.colKInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:39.331698+00:00
-- url     : https://prove2.me/submissions/0d481678-bf61-49a1-968b-0409c0e12920

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_2d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_Kcol_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {O : Type} [CommRing O] [IsDomain O] {N n : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
theorem _root_.solution (ka : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (J : Finset (Fin n)) :
    Kcol (KK O) ka c N J ∈ IntPol O (Fin N × Fin n) :=
  ⟨Kcol O ka c N J, Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_Kcol_map (algebraMap O (KK O)) ka c N J⟩
end Formalism.MainNotions.ColumnSystems.Pf.ColF

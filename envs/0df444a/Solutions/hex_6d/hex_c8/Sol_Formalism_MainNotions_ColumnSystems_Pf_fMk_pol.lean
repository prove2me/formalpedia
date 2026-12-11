-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.fMk_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T20:59:52.422293+00:00
-- url     : https://prove2.me/submissions/dc1ff143-8b39-4257-be72-2ac102b7b31b

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_25.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_pow
import Theorems.hex_1a.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_pow
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_SoftOK_pow
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow
import Theorems.hex_57.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_kS_pol
import Theorems.hex_75.hex_ed.Thm_Formalism_MainNotions_ColumnSystems_Pf_kW_pol
import Theorems.hex_9b.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc_pol
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_Pol_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (C0 CE1 CE2 : ℝ) (a : IM X) :
    fMk O C0 CE1 CE2 X a ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dgMk C0 CE1 CE2 X a) := by
  rcases a with x | x | x | c
  · exact mem_Pol_iff.2 fun l => by
      have h := (mem_Pol_iff.1 (kS_pol (O := O) x.1 x.2) l).pow ((X.seg C0 CE1 CE2 x.1).P X.p x.2)
      rw [smul_eq_mul] at h
      exact h
  · exact kW_pol x.1 x.2.1 _
  · exact kS_pol x.1 x.2
  · exact loc_pol _
end Formalism.MainNotions.ColumnSystems.Pf

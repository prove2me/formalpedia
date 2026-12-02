-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_abelian__holSub_SS_208100f4f966
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:07:39.351164+00:00
-- url     : https://prove2.me/submissions/b6a9ba37-8326-45e7-a556-e7e3aff942ad

import Definitions.hex_fc.hex_c9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_D6P4Statement
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.abelian₂
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace Formalism.L2.Pj.abelian₂
theorem _root_.solution (h5 : SiegelSpaceAlgebra (E := E)) {Comp : Type} (X : Comp → Data E r) (la : ∀ c, Wt (X c).Ψ r)
    {P : FDSec X} (hP : P ∈ holSub X la) : ∀ c, P c ∈ (X c).SS (la c) := by
  intro c
  unfold holSub at hP
  unfold SiegelSpaceAlgebra at h5
  have hs := (h5 r (X c) (la c) (la c) 0).1
  induction hP using Submodule.span_induction with
  | mem Q hQ =>
    unfold IsHolCusp at hQ
    exact hQ c
  | zero => exact hs.1
  | add Q R _ _ hQ hR => exact hs.2.1 _ hQ _ hR
  | smul a Q _ hQ => exact hs.2.2 a _ hQ
end Formalism.L2.Pj.abelian₂

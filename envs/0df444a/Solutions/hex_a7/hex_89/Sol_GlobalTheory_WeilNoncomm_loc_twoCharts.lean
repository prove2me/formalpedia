-- Prove2me | solution 1 for GlobalTheory.WeilNoncomm.loc_twoCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T14:48:30.163871+00:00
-- url     : https://prove2.me/submissions/3833df85-b874-4f1e-bc10-8a13e4db593f

import Mathlib
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_ac.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotWeilIsGrpPullbackNoncomm
import Theorems.hex_c7.hex_57.Thm_GlobalTheory_WeilNoncomm_gm_sgn
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.WeilNoncomm
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1
variable {S : Scheme.{0}} (G : Over S) [GrpObj G]
namespace GlobalTheory.WeilNoncomm
theorem _root_.solution {T : Over S} (z : T.left) (θ : ThetaGrp G (twoCharts G.left) 1 T) (a : T ⟶ G) :
    loc G z θ a false true = -loc G z θ a false false := by
  have k₄ := gen_trans θ.isGen (lift (𝟙 T) a).left z (j := ![false, true]) (j' := ![false, false])
    (Set.mem_iInter.2 fun _ => trivial) (Set.mem_iInter.2 fun _ => trivial)
  refine k₄.trans (Eq.trans (congrArg (· * loc G z θ a false false) ?_) (neg_one_mul _))
  rw [trF, Fin.prod_univ_two]
  refine (congrArg₂ (fun a b => a ^ (1 : ℤ) * b ^ (-1 : ℤ)) (gm_sgn _ z (⊤ ⊓ ⊤) ⟨trivial, trivial⟩ false)
      (gm_sgn _ z (⊤ ⊓ ⊤) ⟨trivial, trivial⟩ true)).trans ?_
  simp [sgn]
end GlobalTheory.WeilNoncomm

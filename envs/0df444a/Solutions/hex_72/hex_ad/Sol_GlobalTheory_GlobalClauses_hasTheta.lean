-- Prove2me | solution 1 for GlobalTheory.GlobalClauses.hasTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:39:06.319066+00:00
-- url     : https://prove2.me/submissions/6abffbcb-fe12-4ddf-abbe-ecb327673090

import Mathlib
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_ac.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteSeparableCompositum
import Definitions.hex_bc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushforwardPolarisationBundleInvertibleOnModel
import Definitions.hex_94.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFibrewiseThetaOfOpenImmersionCover
import Definitions.hex_06.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibrewiseNonvanishingOfInvertiblePushforward
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_16.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaOfStalk
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_GlobalClauses_exists_local_point
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_GlobalClauses_exists_theta_of_stalk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_24.hex_64.Thm_GlobalTheory_ArcData_exists_sab
import Theorems.hex_12.hex_8b.Thm_GlobalTheory_FullPoint_exists_sab
import Theorems.hex_f0.hex_a7.Thm_GlobalTheory_ThetaLocal_thetaNZ_of_pushInvertible
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GlobalClauses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {s : Sys Xo} {l : Level H} {c : Coeff l}
  {hg : ∀ p : ℕ, p.Prime → l.GoodAt p} {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)}
namespace GlobalTheory.GlobalClauses
theorem _root_.solution (h : IsGlob s.Y hg Y) : HasTheta Y.t.G Y.t.PP.L := by
  intro x
  obtain ⟨t, ⟨m⟩⟩ := exists_sab (S' := Sp (Y.X.presheaf.stalk x)) (Y.X.fromSpecStalk x) Y.t
  obtain ⟨p, W, hp, hW, ξ', ⟨n⟩⟩ := exists_local_point h _ t m
  exact exists_theta_of_stalk Y.t.semi Y.t.PP.isLB x m.cart.1 t.PP.isLB (m.lin.imp fun _ h => h.1)
    (ThetaLocal.thetaNZ_of_pushInvertible E H _ _ ((s.clauses p W hp hW).1.1 ⟨l, c, hg p hp⟩).2.2.1 _ ξ' t n)
end GlobalTheory.GlobalClauses

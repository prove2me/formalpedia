-- Prove2me | solution 1 for GlobalTheory.FiniteLiftNu.exists_isos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:05:51.523478+00:00
-- url     : https://prove2.me/submissions/ecc2e0cb-a88c-43fa-958c-9848c388734e

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricLiftActsRootOfUnityOnExpansions
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_3b.hex_8f.Thm_GlobalTheory_IsoValConst_exists_iso_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FiniteLiftNu
open IsLocalRing ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange
namespace GlobalTheory.FiniteLiftNu
theorem _root_.solution {X' XG XK XA : Scheme.{0}} {L' : LB X'} {LG : LB XG} {LA : LB XA}
    (h' : L'.IsLB) (hG : LG.IsLB) (hA : LA.IsLB) {m : X' ⟶ XG} {w : LB.Iso L' (LG.pull m)} (gw' : w.IsGen)
    {π : XK ⟶ XG} {a : XK ⟶ XA} {a' : XA ⟶ XK} (ha' : a' ≫ a = 𝟙 _) (ha : a ≫ a' = 𝟙 _) {g : XA ⟶ X'}
    (hg : g ≫ m = a' ≫ π) (ext : LBIso (LA.pull a) (LG.pull π)) :
    ∃ (W : LB.Iso (LA.pull a) (LG.pull π)) (ω : LB.Iso LA (L'.pull g)), W.IsGen ∧ ω.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ XK) (z : Z) j' jG jA, g (a (r z)) ∈ L'.U j' →
        m (g (a (r z))) ∈ LG.U jG → a (r z) ∈ LA.U jA →
        BoxExpansion.pw W r z jA jG = Geo.Tor.gw w ((r ≫ a) ≫ g) z jG j' * Geo.Tor.gw ω (r ≫ a) z j' jA := by
  obtain ⟨ω₂, hω₂⟩ : LBIso LA (LG.pull (g ≫ m)) :=
    LBIso.chartPull (chartPullSec LA a a' ha')
      (chartPullSame LG (fun _ : PUnit => g ≫ m) (fun _ => π) (fun _ => 1) a' fun _ => hg) ext
  obtain rfl : π = a ≫ g ≫ m := by rw [hg, ← Category.assoc, ha, Category.id_comp]
  obtain ⟨W, hW, vW⟩ := IsoValConst.exists_iso_pull hω₂ a
  rw [isGen_iff] at gw' hω₂
  obtain ⟨ω, T⟩ := Geo.Tor.exists_cancel hG w ω₂ gw' hω₂ h' hA
  refine ⟨W, ω, hW, (isGen_iff _).2 (T.pgen_cancel hG gw' hω₂), fun Z r z j' jG jA k' kG kA => ?_⟩
  have e : BoxExpansion.pw W r z jA jG = Geo.Tor.gw ω₂ (r ≫ a) z jG jA := vW Z r z jG jA kG kA
  rw [e, T Z (r ≫ a) z jG j' jA kG k' kA]
end GlobalTheory.FiniteLiftNu

-- Prove2me | solution 1 for GlobalTheory.PolFormNabla.cupSquare_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:19:42.672002+00:00
-- url     : https://prove2.me/submissions/24f77188-5fac-44d0-a47a-21e1e43ce36a

import Mathlib
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntLatGEqCanLatOfSurjective
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Definitions.hex_06.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompOfIsFilLift
import Definitions.hex_27.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystal
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_72.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPolFormIsNabla
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const
import Theorems.hex_c6.hex_8f.Thm_GlobalTheory_ArcConst_exists_const
import Theorems.hex_56.hex_68.Thm_GlobalTheory_CMSpreadCompare_exists_const
import Theorems.hex_4c.hex_ef.Thm_GlobalTheory_DeRham_exists_const
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_DualOpen_Milnor_of_isPullback
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_FrameLift_exists_const
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_12.hex_14.Thm_GlobalTheory_KeyConst_exists_const
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_53.hex_3f.Thm_GlobalTheory_Published_AbelianDualCrystal_cupSquare_crys
import Theorems.hex_64.hex_ec.Thm_GlobalTheory_QkPairing_exists_const
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_QuotCoord_exists_const
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_24.hex_05.Thm_GlobalTheory_RigidLinearisation_exists_const
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_SS_OrdTwist_exists_const
import Theorems.hex_15.hex_93.Thm_GlobalTheory_SemiRigid_exists_const
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_WeightGen_exists_const
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_66.hex_75.Thm_GlobalTheory_abelianDeRham
import Theorems.hex_dd.hex_83.Thm_GlobalTheory_abelianDualCrystal
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS GlobalTheory.LogDR GlobalTheory.CanExtM
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolFormNabla
namespace GlobalTheory.PolFormNabla
theorem _root_.solution {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {g : ℕ} (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) : GlobalTheory.AbDual.CupSquare (epsDP R) (GlobalTheory.DeRham.epsRed R) A := by
  obtain ⟨C, _, φ, j, hφ, hic, -⟩ := exists_const A
  have hC := PolPull.isAbelianScheme_of_isGrpPullback hA hφ
  have gC := (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback hφ.1 hg
  have su : Function.Surjective (TrivSqZeroExt.fstHom R R R).toRingHom := fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
  exact GlobalTheory.Published.AbelianDualCrystal.cupSquare_crys GlobalTheory.abelianDeRham.1 GlobalTheory.abelianDualCrystal.2
    (isDPNilpotent_squareZero _) su rfl hC gC hic.1 (liftMor (epsDP R) hic)
end GlobalTheory.PolFormNabla

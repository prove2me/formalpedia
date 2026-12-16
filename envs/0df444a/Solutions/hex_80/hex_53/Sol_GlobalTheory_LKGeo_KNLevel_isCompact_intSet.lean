-- Prove2me | solution 1 for GlobalTheory.LKGeo.KNLevel.isCompact_intSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:10:04.825023+00:00
-- url     : https://prove2.me/submissions/be5ed806-753d-449e-aa0b-75dd6498352a

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Theorems.hex_be.hex_f4.Thm_GlobalTheory_LKGeo_KNLevel_continuous_matL
import Theorems.hex_51.hex_33.Thm_GlobalTheory_LKGeo_KNLevel_exists_leftInv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_cc.hex_89.Thm_GlobalTheory_LKTrip_LevelExists_isCompact_intAfP
import Theorems.hex_c9.hex_bf.Thm_GlobalTheory_LKTrip_LevelExists_isOpen_intAfP
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open scoped RestrictedProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ] {G : HTGroup p}
attribute [local instance] GlobalTheory.LKGeo.KNLevel.instTopT
attribute [local instance] GlobalTheory.LKGeo.KNLevel.instModTopT
attribute [local instance] GlobalTheory.LKGeo.KNLevel.instTopRingT
namespace GlobalTheory.LKGeo.KNLevel
theorem _root_.solution (b : Module.Basis κ ℤ D.La) (L : Link D G) :
    IsCompact {y : AfP p ⊗[ℚ] G.C | ∀ i j, IsIntAf (matL b L y i j)} := by
  obtain ⟨lam, hlam, hl⟩ := exists_leftInv b L
  set box : Set (Matrix κ κ (AfP p)) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => (LevelExists.intAfP p : Set (AfP p)) with hbox
  have hset : {y : AfP p ⊗[ℚ] G.C | ∀ i j, IsIntAf (matL b L y i j)} = matL b L ⁻¹' box := by
    ext y
    constructor
    · intro h i _ j _; exact h i j
    · intro h i j; exact h i trivial j trivial
  have hOcl : IsClosed (LevelExists.intAfP p : Set (AfP p)) :=
    AddSubgroup.isClosed_of_isOpen (LevelExists.intAfP p).toAddSubgroup (LevelExists.isOpen_intAfP p)
  have hboxcl : IsClosed box := isClosed_set_pi fun _ _ => isClosed_set_pi fun _ _ => hOcl
  have hboxc : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => LevelExists.isCompact_intAfP p
  rw [hset]
  refine (hboxc.image hlam).of_isClosed_subset (hboxcl.preimage (continuous_matL b L)) ?_
  intro y hy
  exact ⟨matL b L y, hy, hl y⟩
end GlobalTheory.LKGeo.KNLevel

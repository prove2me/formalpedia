-- Prove2me | solution 1 for GlobalTheory.Mum.LabelRigid.eq_of_pairing
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:34:22.209048+00:00
-- url     : https://prove2.me/submissions/cb2cba70-4cc7-42d7-b2f7-f04e262f0546

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabTors
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_a9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureRationalThetaPointSubfield
import Definitions.hex_e3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesAndEndDeterminedTorsion
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelingsEqOfThetaPointPairingsOrderN
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.LabelRigid
open GlobalTheory.LevelOfPairing
variable {G U : Type} [Group G] [CommGroup U] {W : G → G → U → Prop} {M : ℕ}
theorem _root_.solution (cm : ∀ a b : G, Commute a b)
    (hu : ∀ x y : G, x ^ M = 1 → y ^ M = 1 → ∃! c, W x y c)
    (hm : ∀ x x' y c c', W x y c → W x' y c' → W (x * x') y (c * c'))
    (hn : ∀ x : G, x ^ M = 1 → (∀ y, y ^ M = 1 → W x y 1) → x = 1) {a b : G} (ha : a ^ M = 1) (hb : b ^ M = 1)
    (h : ∀ y, y ^ M = 1 → ∃ c, W a y c ∧ W b y c) : a = b := by
  have h1 : ∀ y, y ^ M = 1 → W 1 y 1 := by
    intro y hy
    obtain ⟨d, hd⟩ := (hu 1 y (_root_.one_pow M) hy).exists
    have h2 := hm _ _ _ _ _ hd hd
    rw [_root_.one_mul] at h2
    have e : d * d = d := (hu 1 y (_root_.one_pow M) hy).unique h2 hd
    have hd1 : d = 1 := by simpa using e
    rwa [hd1] at hd
  have hb' : b⁻¹ ^ M = 1 := by rw [inv_pow, hb, inv_one]
  have hab : (a * b⁻¹) ^ M = 1 := by rw [(cm a b⁻¹).mul_pow, ha, hb', _root_.one_mul]
  have key := hn (a * b⁻¹) hab (fun y hy => by
    obtain ⟨c, hac, hbc⟩ := h y hy
    obtain ⟨c', hc'⟩ := (hu b⁻¹ y hb' hy).exists
    have h2 := hm _ _ _ _ _ hbc hc'
    rw [_root_.mul_inv_cancel] at h2
    have hcc : c * c' = 1 := (hu 1 y (_root_.one_pow M) hy).unique h2 (h1 y hy)
    have h3 := hm _ _ _ _ _ hac hc'
    rwa [hcc] at h3)
  exact mul_inv_eq_one.mp key

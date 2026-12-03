-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:16:35.113747+00:00
-- url     : https://prove2.me/submissions/9cc8855b-13de-4c93-83c6-e8cbc2c4f83c

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_f2.hex_87.Thm_GlobalTheory_ThetaUnit_secIsMul_iff
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_53.hex_fe.Thm_GlobalTheory_IndivisibleSection_exists_generator
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_1b.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_not_isUnit
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ThetaUnit
theorem _root_.solution (hS : SecBaseChangeSt) [IsNoetherianRing R] (D : DegPre R) (th : SecBMod D 1 0)
    (hth : ∃ x, D.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus th) (s : SecBMod D 1 0) : ∃ b : R, s = b • th := by
  obtain ⟨g, hg⟩ : ∃ g : SecBMod D 1 0, ∀ s, ∃! a : R, SecIsMul D.P.A.hom a s g := exists_generator D hS
  obtain ⟨a, ha, -⟩ := hg th
  obtain ⟨b, hb, -⟩ := hg s
  obtain ⟨x, hx, hn⟩ := hth
  obtain ⟨J, hJ⟩ := exists_good' D.P.isLB x
  have hu := isUnit_sval th (𝟙 _) x hn hJ
  rw [sval_of_secIsMul ha _ x hJ, Category.id_comp] at hu
  obtain ⟨u, rfl⟩ : IsUnit a := by
    by_contra h
    exact cst_not_isUnit D.P.A.hom x hx h (isUnit_of_mul_isUnit_left hu)
  refine ⟨b * u⁻¹.val, ?_⟩
  rw [(secIsMul_iff _ _ _ _).1 ha, smul_smul, Units.inv_mul_cancel_right]
  exact (secIsMul_iff _ _ _ _).1 hb
end GlobalTheory.ThetaUnit

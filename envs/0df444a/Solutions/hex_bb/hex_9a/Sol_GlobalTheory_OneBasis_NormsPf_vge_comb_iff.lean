-- Prove2me | solution 1 for GlobalTheory.OneBasis.NormsPf.vge_comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:03.030479+00:00
-- url     : https://prove2.me/submissions/4664d3e6-d820-4860-9a49-b5e3efcf7435

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChange
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormsOfAdapted
import Theorems.hex_b0.hex_37.Thm_GlobalTheory_OneBasis_NormsPf_sum_smul_f
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_OneBasis_NormsPf_component_basis
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.NormsPf
open GlobalTheory.ZH
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)}
  {k : ℕ}
namespace GlobalTheory.OneBasis.NormsPf
theorem _root_.solution (hT : TwistBaseChangeStatement) (hϖ : Irreducible ϖ) (hv : ValOver ϖ F v) (hk : 1 ≤ k)
    {α : D.toPre.X} {I : Type} [Fintype I] {β : I → D.toPre.SecB k α} (hβ : IsBasisB D.toPre β)
    (s : I → Fam D.toPre F k)
    (hs : ∀ i, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) ((s i).s α)
      (D.toPre.famφB α) (DegPre.famε k) (β i) (DegPre.prB D.toPre F).left 1) (a : I → F) (q : ℚ) :
    VGe D F v k α ((∑ i, a i • s i).s α) q ↔ ∀ i, (q : WithTop ℚ) ≤ v (a i) := by
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := GlobalTheory.TermSize.exists_comb hϖ hv hβ s hs h
    rw [(component_basis hT hk hβ s hs _).unique rfl e]
    exact hb
  · intro h
    let e := (Fintype.equivFin I).symm
    refine ⟨_, fun i => a (e i), fun i => β (e i), fun i => (s (e i)).s α, fun i => hs _, fun i => h _, fun j => ?_⟩
    rw [sum_smul_f]
    exact (Equiv.sum_comp e _).symm
end GlobalTheory.OneBasis.NormsPf

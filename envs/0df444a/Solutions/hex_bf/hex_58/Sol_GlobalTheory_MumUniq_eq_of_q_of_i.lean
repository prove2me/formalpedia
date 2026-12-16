-- Prove2me | solution 1 for GlobalTheory.MumUniq.eq_of_q_of_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:27:49.520488+00:00
-- url     : https://prove2.me/submissions/93e08512-64d7-4b6c-93d0-0b1d205b2910

import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_84.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqToUnitCompOfConstOnFibres
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_NeTopOfAdmissibleBase
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_29.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceOfSmoothFieldOfConnectedSpace
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_89.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecStalkCompEqOfAgreeOnClosedThickeningsStatement
import Definitions.hex_00.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceOfSmoothOfGeometricallyConnectedStatement
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianEndomorphismUniqueOverDegenerationDat
import Theorems.hex_94.hex_01.Thm_GlobalTheory_MumUniq_isAbelianScheme_thick
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_AdditionGraph_isMonHom_mul
import Theorems.hex_f6.hex_58.Thm_GlobalTheory_Balanced_isMonHom_mul
import Theorems.hex_85.hex_b4.Thm_GlobalTheory_CoordToExt_isAbelianScheme_thick
import Theorems.hex_36.hex_e6.Thm_GlobalTheory_EndTorus_isMonHom_of_mono
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_55.hex_d6.Thm_GlobalTheory_FlatQuotient_comp_eq_of_kills_kernel
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_c4.hex_13.Thm_GlobalTheory_eq_toUnit_comp_of_const_on_fibres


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
open GlobalTheory GlobalTheory.MumUniq
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.MumUniq
theorem _root_.solution (g : GtCoord I D e G) (b₁ b₂ : thickObj R I e G ⟶ thickObj R I e G)
    [IsMonHom b₁] [IsMonHom b₂] (aB : thickObj R I e D.P.A ⟶ thickObj R I e D.P.A)
    (h₁ : b₁ ≫ g.q = g.q ≫ aB) (h₂ : b₂ ≫ g.q = g.q ≫ aB) (hi : g.i ≫ b₁ = g.i ≫ b₂) :
    b₁ = b₂ := by
  have := g.q_hom
  have := g.i_hom
  have := g.q_flat
  have := g.q_surj
  have := g.q_affine
  have hk := g.isKernel
  have : Mono g.i := by
    have : Mono (η[thickObj R I e D.P.A]) := ⟨fun _ _ _ => toUnit_unique _ _⟩
    exact (MorphismProperty.monomorphisms _).of_isPullback hk.flip (.infer_property _)
  have hc : IsMonHom (b₁ / b₂) := by
    rw [div_eq_mul_inv]; exact GlobalTheory.Serre.isMonHom_mul _ _
  have hcq : (b₁ / b₂) ≫ g.q = toUnit _ ≫ η[thickObj R I e D.P.A] := by
    rw [GrpObj.div_comp, h₁, h₂, div_self', Hom.one_def]
  let τ := hk.lift (b₁ / b₂) (toUnit _) hcq
  have hτ : τ ≫ g.i = b₁ / b₂ := hk.lift_fst _ _ _
  have : IsMonHom (τ ≫ g.i) := hτ ▸ hc
  have : IsMonHom τ := GlobalTheory.EndTorus.isMonHom_of_mono τ g.i
  have hiτ : g.i ≫ τ = toUnit _ ≫ η := by
    rw [← cancel_mono g.i, Category.assoc, hτ, GrpObj.comp_div, hi, div_self', Category.assoc,
      IsMonHom.one_hom, Hom.one_def]
  obtain ⟨a₀, ha₀⟩ := GlobalTheory.eq_toUnit_comp_of_const_on_fibres _ _ _ (isAbelianScheme_thick D e) g.q
    g.q_flat g.q_surj inferInstance D.X τ
    (fun Z x y hxy => GlobalTheory.FlatQuotient.comp_eq_of_kills_kernel g.q g.i τ hk hiτ x y hxy)
  have hτ1 : τ = toUnit _ ≫ η := by
    have h := IsMonHom.one_hom τ
    rw [ha₀, ← Category.assoc, toUnit_unique (η ≫ toUnit _) (𝟙 _), Category.id_comp] at h
    rw [ha₀, h]
  have : b₁ / b₂ = 1 := by rw [← hτ, hτ1, Category.assoc, IsMonHom.one_hom, Hom.one_def]
  exact div_eq_one.1 this
end GlobalTheory.MumUniq

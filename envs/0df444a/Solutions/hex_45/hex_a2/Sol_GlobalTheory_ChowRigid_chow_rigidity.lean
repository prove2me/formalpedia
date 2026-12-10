-- Prove2me | solution 1 for GlobalTheory.ChowRigid.chow_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:18:39.190169+00:00
-- url     : https://prove2.me/submissions/25c84f60-ec19-4a3e-9d75-4e5a7617a12c

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_d3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAV
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointFactorIntegralSubalgebraStatement
import Definitions.hex_ae.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomOverAlgebraicClosure
import Theorems.hex_22.hex_f6.Thm_GlobalTheory_ChowRigid_compare
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_13.hex_2b.Thm_GlobalTheory_Ex_ThetaDescent_nonempty_algHom
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_FirstSlot_compare
import Theorems.hex_9b.hex_55.Thm_GlobalTheory_HomDescent_exists_fg_isMonHom
import Theorems.hex_c3.hex_6c.Thm_GlobalTheory_HomDescent_exists_specialise
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_LevelTheta_Above_compare
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_SecondPosition_compare
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ChowRigid
open GlobalTheory.Spread
namespace GlobalTheory.ChowRigid
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (A A' : Over (Sp K)) [GrpObj A] [GrpObj A'], IsAbelianScheme A → IsAbelianScheme A' → ∀ f : (Over.pullback (spMap (algebraMap K Ω))).obj A ⟶ (Over.pullback (spMap (algebraMap K Ω))).obj A', IsMonHom f → ∃ g : (Over.pullback (spMap (algebraMap K (algebraicClosure K Ω)))).obj A ⟶ (Over.pullback (spMap (algebraMap K (algebraicClosure K Ω)))).obj A', IsMonHom g ∧ GlobalTheory.Spread.bcMap A.hom (algebraicClosure K Ω).val ≫ g.left ≫ pullback.fst _ _ = f.left ≫ pullback.fst _ _ := by
  intro K Ω _ _ _ _ _ A A' _ _ hA hA' f hf
  have := hA.proper; have := hA.smooth; have := hA'.proper; have := hA'.smooth
  have := hf
  obtain ⟨R, gR, ⟨s, hs⟩, hgR, hR⟩ := GlobalTheory.HomDescent.exists_fg_isMonHom f
  have := hgR
  haveI : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  let S : Subalgebra (algebraicClosure K Ω) Ω := Algebra.adjoin (algebraicClosure K Ω) (s : Set Ω)
  haveI : Algebra.FiniteType (algebraicClosure K Ω) S := ⟨(Subalgebra.fg_top S).mpr ⟨s, rfl⟩⟩
  obtain ⟨ρ₀⟩ := GlobalTheory.Ex.ThetaDescent.nonempty_algHom (algebraicClosure K Ω) S
  have hRS : ∀ r ∈ R, r ∈ S := fun r hr => by
    have h1 : Algebra.adjoin K (s : Set Ω) ≤
        (Algebra.adjoin (algebraicClosure K Ω) (s : Set Ω)).restrictScalars K :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [← hs] at hr
    exact h1 hr
  let inc : R →ₐ[K] S :=
    { toFun := fun r => ⟨r, hRS r r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let i : algebraicClosure K Ω →ₐ[K] S := IsScalarTower.toAlgHom K (algebraicClosure K Ω) S
  let j : S →ₐ[K] Ω := S.val.restrictScalars K
  let ρ : S →ₐ[K] algebraicClosure K Ω := ρ₀.restrictScalars K
  obtain ⟨gS, hgS, hgSe⟩ := GlobalTheory.HomDescent.exists_specialise gR inc
  have := hgS
  obtain ⟨g, hg, hge⟩ := GlobalTheory.HomDescent.exists_specialise gS ρ
  have := hg
  refine ⟨g, hg, ?_⟩
  rw [compare K Ω S i j ρ Subtype.val_injective (fun _ => rfl) (fun x => ρ₀.commutes x) A A' hA hA' gS g hge,
    hgSe, ← hR, bcMap_comp_of_eq_assoc A.hom inc j R.val fun _ => rfl]
end GlobalTheory.ChowRigid

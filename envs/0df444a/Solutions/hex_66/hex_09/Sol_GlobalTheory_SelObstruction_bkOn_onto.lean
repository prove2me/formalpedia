-- Prove2me | solution 1 for GlobalTheory.SelObstruction.bkOn_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:28:35.349591+00:00
-- url     : https://prove2.me/submissions/58082a55-445f-4039-b419-3cf107045480

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_13.Thm_GlobalTheory_LocalSaturation_smul_mem_Z1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
open IsLocalRing
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ]
  [IsLocalHom (algebraMap (X.O0 i) Λ)] (κ : GE N →* Λˣ)
namespace GlobalTheory.SelObstruction
theorem _root_.solution (htriv : TrivAbove κ (X.l i)) {B B'' : Type} [AddCommGroup B] [Module Λ B] [TopologicalSpace B]
    [DiscreteTopology B] [AddCommGroup B''] [Module Λ B''] [TopologicalSpace B''] [DiscreteTopology B'']
    (hB : Tors Λ B) (f : B →ₗ[Λ] B'') (hf : Function.Surjective f) (v : PlE D.host) :
    bkOn bkP i (Tgl i s) κ B'' v ≤ (bkOn bkP i (Tgl i s) κ B v).map (h1MapSubgroup (Tgl i s) κ (DecV N v) f) := by
  unfold bkOn
  split_ifs with hv
  · have hκ : ∀ g ∈ DecV N v, κ g = 1 := htriv v hv _ (N.plOm.2 v)
    refine Submodule.span_le.2 ?_
    rintro x ⟨w, c, y, b, hc, hcy, hw, rfl⟩
    obtain ⟨b, rfl⟩ := hf b
    have hy : y ∈ GlobalTheory.LocalSaturation.intCrys (bkP.br i v hv) (D.loc (X.l i)) (Tgl i s) := by
      change GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles.IsCrysCocycle _ _ _ _
      unfold GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles.IsCrysCocycle
      convert hc using 1
      funext g j
      rw [← hcy, MulEquiv.apply_symm_apply]
    refine ⟨Submodule.Quotient.mk ⟨_, GlobalTheory.LocalSaturation.smul_mem_Z1 _ _ _ κ B (X.twistBaseCoefficientRing_isAdic i) hB hκ hy b⟩,
      Submodule.subset_span ⟨_, c, y, b, hc, hcy, fun _ _ => rfl, rfl⟩, ?_⟩
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => funext fun a => ?_))
    exact (map_smul f _ _).trans (hw g a).symm
  · exact bot_le
end GlobalTheory.SelObstruction

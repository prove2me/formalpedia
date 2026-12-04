-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.coord_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:46.709841+00:00
-- url     : https://prove2.me/submissions/84de5f46-b004-43ed-8c0b-a321f9e443fc

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
  {P : Type} [Group P] [Finite P] {c : OnConst}
variable {O : OnObj ((R.toCx F).data F.cr false) P c}
  {w : ∀ j, (Fin (O.nZ j) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL)} {inc : P →* G}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution (j : Fin D.R.m) (v : HeightOneSpectrum (𝓞 D.what₂.LL))
    (y : (Fin (O.nX v j) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (OntoChain.srcDim F j (R.mu v)) → D.what₂.LL))
    (hMt : ∀ x, x ∈ O.Mt v j ↔ y x ∈ srcLat F j (R.mu v))
    (hθ : ∀ x ∈ O.Mt v j, w j (O.e j (O.θ' v j x)) = thetaOp R F j (R.mu v) (y x))
    (hI : O.θ' v j ∘ₗ O.eX v j = O.e j ∘ₗ O.θ' v j ∧
      ∀ x ∈ LinearMap.range (O.eX v j), x - O.pr v j x ∈ LinearMap.ker (O.θ' v j)) :
    (withCoord O w).TjId j v (R.mu v) := by
  have h3 : ∀ x, O.θ' v j (O.pr v j (O.eX v j x)) = O.e j (O.θ' v j x) := fun x => by
    have := hI.2 _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.map_sub, sub_eq_zero] at this
    exact this.symm.trans (LinearMap.congr_fun hI.1 x)
  have h4 : ∀ x ∈ O.Mt v j, (withCoord O w).φ j ((thetaMat R F j (R.mu v)).mulVec
      (((A.fam.L j (R.mu v)).lPr (liftLvl F) (liftSub R F j (R.mu v))).mulVec (y x))) =
        O.θ' v j (O.pr v j (O.eX v j x)) := fun x hx => by
    rw [h3, Matrix.mulVec_mulVec]
    exact (w j).symm_apply_eq.2 (hθ x hx).symm
  apply le_antisymm
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := y.surjective x
    exact ⟨_, ⟨_, ⟨x, (hMt x).2 hx, rfl⟩, rfl⟩, (h4 x ((hMt x).2 hx)).symm⟩
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨y x, (hMt x).1 hx, rfl⟩, rfl⟩, h4 x hx⟩
end GlobalTheory.RealIndexBound

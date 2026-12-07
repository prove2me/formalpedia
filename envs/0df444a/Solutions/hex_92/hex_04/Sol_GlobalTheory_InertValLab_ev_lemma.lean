-- Prove2me | solution 1 for GlobalTheory.InertValLab.ev_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:21.539337+00:00
-- url     : https://prove2.me/submissions/f026f57f-81f6-4bb5-92d4-cfcce98d4a49

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_56.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatchedSphericalPairsCommuteCompositeLiftStatement
import Definitions.hex_15.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDualStatement
import Definitions.hex_7e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorsRowsRationalSelfAdjointLabelsStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_62.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualAntitoneListIffInertPrimeHeckeExponents
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_76.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertValuesIffInertLabelsCarriedEigensystems
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ae.hex_5e.Thm_GlobalTheory_T_matched_spherical_pairs_commute_composite_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
noncomputable section
open GlobalTheory GlobalTheory.InertValLab
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 4000000
namespace GlobalTheory.InertValLab
theorem _root_.solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (hCore : Core R.toRealDat F.lv2) (hSchur : SchurAll R.toRealDat)
    (hSF : IsSF R.toRealDat R.SF) (hEEc : ∀ c, R.EEc c = EEc R.toRealDat R.SF c)
    (hInj : ∀ p, ∀ w ∈ R.EEp3 p, LinearMap.adjoint (R.Th A3.A.μ0) w = 0 → w = 0)
    (hX : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ (R.HX A3.A.μ0).H) (hXops : GlobalTheory.Hk3.IsOpsX R.toRealDat A3.A.μ0 hX)
    (q : A3.fam3.base3.Ix) (e : Pl D.host.E → List ℤ → ℂ) (he : R.Carries q e) : ∃ v, v ≠ 0 ∧
      v ∈ Submodule.span ℂ (R.jX A3.A.μ0 '' ((A3.rowI A3.A.μ0).inertTypeEigenspaceSum q.1 : Set (A3.A.fam.R A3.A.μ0).S.Forms)) ∧
      ∀ P, Good R.toRealDat A3.A.μ0 P → ∀ cX c0, GlobalTheory.Hk3.MatchE R.toRealDat A3.A.μ0 P cX c0 →
        hX P cX v = GlobalTheory.Hk3.evC (Yc D 0) P (fun d => e P (dualLab d)) c0 • v := by
  have he1 : R.EEc e ≠ ⊥ := he.1
  have he2 : (R.EEc e).map (LinearMap.adjoint (R.Th A3.A.μ0)) ≤
      Submodule.span ℂ (R.jX A3.A.μ0 '' ((A3.rowI A3.A.μ0).inertTypeEigenspaceSum q.1 : Set (A3.A.fam.R A3.A.μ0).S.Forms)) := he.2
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he1
  refine ⟨LinearMap.adjoint (R.Th A3.A.μ0) w, ?_, he2 (Submodule.mem_map_of_mem hw), ?_⟩
  · intro h0
    have hle : R.EEc e ≤ R.EEp3 q := le_iSup₂_of_le (f := fun c (_ : R.Carries q c) => R.EEc c) e he le_rfl
    exact hw0 (hInj q w (hle hw) h0)
  · intro P hP cX c0 hM
    exact (GlobalTheory.T.matched_spherical_pairs_commute_composite_lift R.toRealDat F.lv2 hCore hSchur R.SF hSF A3.A.μ0 P hP cX c0 hM hX hXops).2 e w
      (by rw [← hEEc]; exact hw)
end GlobalTheory.InertValLab

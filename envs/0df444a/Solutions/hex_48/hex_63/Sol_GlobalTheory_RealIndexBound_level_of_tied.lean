-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.level_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:22.451412+00:00
-- url     : https://prove2.me/submissions/c7fa90b8-3944-4cc6-b191-d5cf113031e5

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_d6.hex_fe.Thm_Formalism_L2_Indef_Tree_exists_place3
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a2.hex_4c.Thm_GlobalTheory_OnTies_OnTie_e_eOp
import Theorems.hex_61.hex_89.Thm_GlobalTheory_OnTies_toForms_bijective
import Theorems.hex_73.hex_ae.Thm_GlobalTheory_OntoChain_goodOp_idem
import Theorems.hex_7e.hex_06.Thm_GlobalTheory_OntoChain_leafMackey
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_OntoChain_levelChar_spec
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_OntoChain_mem_base_iff
import Theorems.hex_5d.hex_ec.Thm_GlobalTheory_OntoChain_mirIncl_injective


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
open Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.OnTies GlobalTheory.FormTies
open scoped TensorProduct
variable {J : CoreJ D} [inst : Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F} {F : Face D A}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
attribute [local instance] GlobalTheory.RealIndexBound.runAlg
variable {fw : FWTie J R κ v₀} {hc : LawsCore J.toCore} {run : HeightOneSpectrum (𝓞 D.what₂.LL) → RunData J}
  {h : ∀ v, LawsP (run v).full.toTop} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D}
  {p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ}
  {wL wF : HeightOneSpectrum (𝓞 D.what₂.LL) → ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {nT : ℕ}
  {ℓ : ∀ i : Fin D.R.m, G → (LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l ≃ₗ[𝓞 D.host.E] LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l)}
  {ph : Fin D.R.m → ℂ} {c : OnConst} {s : ℕ}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution {O : OnObj ((R.toCx F).data F.cr false) (Mir R) c}
    (ht : OnObjLevelCompatibility F fw hc run h hinj EX p wL wF nT ℓ ph (mirIncl R) O) (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ)
    (h1 : R.grp_levels F) : (TieU O fun v => uniSub (Res R v) (rankPred D.R)) ∧ LeafMackey O ∧ LeafProj O := by
  obtain ⟨z, act, y, ht⟩ := ht
  obtain ⟨v, -⟩ := exists_place3 D.what₂.LL
  have t := (ht v ⟨0, lt_of_lt_of_le two_pos D.R.two_le_m⟩).1
  have hU : O.U = uni R := t.U_eq.trans (Subgroup.ext fun g => (mem_base_iff h1 _).trans
    ⟨fun ⟨u, hu, e⟩ => mirIncl_injective R e ▸ hu, fun hg => ⟨g, hg, rfl⟩⟩)
  have hψ : ∀ u ∈ uni R, O.ψ u = psiU (Res R) (rankPred D.R) (levelChar R F) _ u := fun u hu =>
    have hm := (mem_base_iff h1 _).2 ⟨u, hu, rfl⟩
    Subtype.ext ((t.ψ_eq u hm).trans ((levelChar_spec h1).val u hu hm).symm)
  obtain ⟨m1, m2, m3⟩ : IsMackey (uni R) (psiU (Res R) (rankPred D.R) (levelChar R F) _) :=
    leafMackey (F := F) c (supArgs R) h1
  refine ⟨hU, ?_, fun j => ⟨LinearMap.ext fun x => ?_, (ht v j).1.V₀_eq.symm⟩⟩
  · unfold LeafMackey
    rw [hU]
    refine ⟨(hψ 1 (one_mem _)).trans m1, fun u hu u' hu' => ?_, fun g hg => ?_⟩
    · rw [hψ _ (mul_mem hu hu'), hψ u hu, hψ u' hu', m2 u hu u' hu']
    · obtain ⟨u, hu, hu', hne⟩ := m3 g hg
      exact ⟨u, hu, hu', by rwa [hψ _ hu', hψ u hu]⟩
  · refine (toForms_bijective (T := (run v).full) (R := R) (h v) fw j (z j)).1 ?_
    refine ((ht v j).1.e_eOp _).trans ((congrArg (goodOp R j) ((ht v j).1.e_eOp x)).trans ?_)
    exact (LinearMap.congr_fun (goodOp_idem hX j) _).trans ((ht v j).1.e_eOp x).symm
end GlobalTheory.RealIndexBound

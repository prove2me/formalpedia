-- Prove2me | solution 1 for GlobalTheory.ChooseForms.single_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:31.813847+00:00
-- url     : https://prove2.me/submissions/390b73c0-02a3-401d-81f6-f7d920456df3

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
import Theorems.hex_74.hex_59.Thm_GlobalTheory_ChooseForms_Body_succ
import Theorems.hex_76.hex_a6.Thm_GlobalTheory_ChooseForms_abs_odd
import Theorems.hex_2d.hex_99.Thm_GlobalTheory_ChooseForms_abs_two
import Theorems.hex_d7.hex_f8.Thm_GlobalTheory_ChooseForms_isCj_iff
import Theorems.hex_dd.hex_9a.Thm_GlobalTheory_ChooseForms_continuous_cj
import Theorems.hex_aa.hex_c7.Thm_GlobalTheory_ChooseForms_eps_cj
import Theorems.hex_0f.hex_9f.Thm_GlobalTheory_ChooseForms_red_apply
import Theorems.hex_ee.hex_6c.Thm_GlobalTheory_ChooseForms_pairing
import Theorems.hex_ee.hex_ef.Thm_GlobalTheory_ChooseForms_resTriv_red
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ChooseForms_nu_pos_of_resIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_70.hex_64.Thm_GlobalTheory_TwistDet_cConj_cConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
open GlobalTheory.TwistDet
variable (K : Type) [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
namespace GlobalTheory.ChooseForms
theorem _root_.solution (hK : IsRes i K) {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)} (hρ : IsDual i s ρ) (hsd : SelfDual i s)
    (h1 : SpanOdd i s) (h2 : SpanTwo i s) (h3 : EqDim bkP i s) :
    ∃ R₀ : ℕ, ∀ z, IsTameInertiaElementAtTwistPrime X i z → ∀ L, Small i s L z → ∃ (h : Fin R₀ → GE N) (U : Subgroup (GE N)), (∀ a, h a ∈ L) ∧
      IsOpen (U : Set (GE N)) ∧ U.Normal ∧ ∀ (R : ℕ) (φ : Fin R → GE N), (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) →
        Body (cConj X) (selOn bkP i (Tgl i s) (1 : GE N →* Kˣ) K ∅) (selOn bkP i ρ (1 : GE N →* Kˣ) K ∅) φ
          (if nu X i = 0 then 0 else 1) := by
  obtain ⟨f1, f2, hd⟩ := h3 K hK ρ hρ
  have hεc : ∀ g, algebraMap (X.O0 i) K ((eps0 X i (cConj X g) : (X.O0 i)ˣ) : X.O0 i) =
      algebraMap (X.O0 i) K ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) := fun g => by rw [eps_cj]
  by_cases hl : ResIso i s K
  · rw [if_neg (nu_pos_of_resIso i s K hsd hl).ne']
    obtain ⟨A₁, hu, hA⟩ := hl
    obtain ⟨A, rfl⟩ := hu
    obtain ⟨R₀, hR⟩ := abs_two (ρ := red i K (Tgl i s)) (ρ' := red i K ρ) (cConj X) continuous_cj _ (pairing i s K hρ) hεc
      (cConj_cConj X) (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv (fun g m => by
        change (A : Matrix (Fin D.R.r) (Fin D.R.r) K).mulVec _ = red i K ρ g ((A : Matrix (Fin D.R.r) (Fin D.R.r) K).mulVec m)
        rw [red_apply, red_apply, Tgl_coe, hρ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hA (cConj X g) g (isCj_iff.2 (cConj_cConj X g).symm)]) _ _ hd
    refine ⟨R₀, fun z hz L hL => hR L hL.1 hL.2.1 (fun g hg => (hL.2.2.1 g _ (isCj_iff.2 rfl)).1 hg)
      (fun g hg => (resTriv_red i s K hK hρ (hL.2.2.2.2 g hg)).1) (fun g hg => (resTriv_red i s K hK hρ (hL.2.2.2.2 g hg)).2)
      fun n x y hx hy c hc => h2 K hK ρ hρ z hz L hL (A : Matrix (Fin D.R.r) (Fin D.R.r) K) A.isUnit hA n x y hx (fun a g g' hg => ?_) c fun h hh h' hh' => ?_⟩
    · rw [isCj_iff.1 hg]; exact hy a g
    · rw [isCj_iff.1 hh']; exact hc h hh
  · suffices H : ∃ R₀ : ℕ, ∀ z, IsTameInertiaElementAtTwistPrime X i z → ∀ L, Small i s L z → ∃ (h : Fin R₀ → GE N) (U : Subgroup (GE N)),
        (∀ a, h a ∈ L) ∧ IsOpen (U : Set (GE N)) ∧ U.Normal ∧ ∀ (R : ℕ) (φ : Fin R → GE N),
        (∀ a, ∃ b g, g * φ b * g⁻¹ * (h a)⁻¹ ∈ U) →
        Body (cConj X) (selOn bkP i (Tgl i s) (1 : GE N →* Kˣ) K ∅) (selOn bkP i ρ (1 : GE N →* Kˣ) K ∅) φ 0 by
      obtain ⟨R₀, H⟩ := H
      refine ⟨R₀, fun z hz L hL => ?_⟩
      obtain ⟨h, U, a1, a2, a3, a4⟩ := H z hz L hL
      refine ⟨h, U, a1, a2, a3, fun R φ hφ => ?_⟩
      split_ifs
      · exact a4 R φ hφ
      · exact (a4 R φ hφ).succ
    refine ⟨_, fun z hz L hL => abs_odd (ρ := red i K (Tgl i s)) (ρ' := red i K ρ) (cConj X) continuous_cj _
      (pairing i s K hρ) hεc L hL.1 hL.2.1 (fun g hg => (hL.2.2.1 g _ (isCj_iff.2 rfl)).1 hg)
      (fun g hg => (resTriv_red i s K hK hρ (hL.2.2.2.2 g hg)).1) (fun g hg => (resTriv_red i s K hK hρ (hL.2.2.2.2 g hg)).2)
      _ _ hd fun n n' x y hx hy c hc => h1 K hK hl ρ hρ z hz L hL n n' x y hx hy c fun h hh h' hh' => ?_⟩
    rw [isCj_iff.1 hh']; exact hc h hh
end GlobalTheory.ChooseForms

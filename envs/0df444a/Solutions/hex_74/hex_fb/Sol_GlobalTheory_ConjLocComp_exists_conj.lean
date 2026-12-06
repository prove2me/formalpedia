-- Prove2me | solution 1 for GlobalTheory.ConjLocComp.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:31.587109+00:00
-- url     : https://prove2.me/submissions/f43d1676-937f-43de-aa97-5ac48e2cef91

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClass
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplEquiv
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceCompletionEquivUnique
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_aa.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceLocalComponentConjEqInverseTranspose
import Theorems.hex_0e.hex_cd.Thm_GlobalTheory_ConjLocComp_map_invTranspose
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_00.hex_26.Thm_GlobalTheory_LocCompSplit_gl_map_symm_map
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_LocCompSplit_isIrreducible_comp_of_surjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_SplitComplHomeo_exists_complEquiv
import Theorems.hex_1f.hex_5e.Thm_GlobalTheory_TypeTame_conjSP_i
import Theorems.hex_c6.hex_ae.Thm_GlobalTheory_TypeTame_conjSP_loc
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_TypeTame_continuous_invTranspose
import Theorems.hex_3e.hex_6d.Thm_GlobalTheory_TypeTame_invTranspose_invTranspose
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_splitPlace_completion_equiv_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ConjLocComp
open GlobalTheory.TypeTame
namespace GlobalTheory.ConjLocComp
theorem _root_.solution {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ (GAf L n → W)) (s : SplitPlace L) (σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.w.adicCompletion L)))
    (hσ : IsLocS S s σ) :
    ∃ (κ : s.w.adicCompletion L ≃+* (conjSP s).w.adicCompletion L)
      (σ' : GlobalTheory.SmGL.IrrRep (GL (Fin n) ((conjSP s).w.adicCompletion L))) (e : σ.V ≃ₗ[ℂ] σ'.V),
      Continuous κ ∧ (∀ x : L, κ (algebraMap L _ x) = algebraMap L _ (IsCMField.complexConj L x)) ∧
      IsLocS S (conjSP s) σ' ∧
      ∀ g a, e (σ.ρ (invTranspose n g) a) = σ'.ρ (Matrix.GeneralLinearGroup.map κ.toRingHom g) (e a) := by
  obtain ⟨i, T, hi, hiL, hTi, hTm, hTe⟩ := hσ
  obtain ⟨i₀, hi₀, hi₀', hi₀L⟩ := GlobalTheory.SplitComplHomeo.exists_complEquiv L s
  obtain rfl := GlobalTheory.splitPlace_completion_equiv_unique L s i₀ i hi₀ hi hi₀L hiL
  obtain ⟨i', hi', hi'', hi'L⟩ := GlobalTheory.SplitComplHomeo.exists_complEquiv L (conjSP s)
  let j : s.v.adicCompletion (maximalRealSubfield L) ≃+* (conjSP s).w.adicCompletion L := i'
  let κ : s.w.adicCompletion L ≃+* (conjSP s).w.adicCompletion L := i₀.symm.trans j
  have hκ : Continuous κ := hi'.comp hi₀'
  have hκ' : Continuous κ.symm := hi₀.comp hi''
  let ψ : GL (Fin n) ((conjSP s).w.adicCompletion L) →* GL (Fin n) (s.w.adicCompletion L) :=
    (invTranspose n).comp (Matrix.GeneralLinearGroup.map κ.symm.toRingHom)
  have hψc : Continuous ψ :=
    (continuous_invTranspose n).comp (Continuous.units_map _ (continuous_id.matrix_map hκ'))
  have hψκ : ∀ g, ψ (Matrix.GeneralLinearGroup.map κ.toRingHom g) = invTranspose n g := fun g =>
    congrArg (invTranspose n) (GlobalTheory.LocCompSplit.gl_map_symm_map κ g)
  have hψs : Function.Surjective ψ := fun g =>
    ⟨Matrix.GeneralLinearGroup.map κ.toRingHom (invTranspose n g), by rw [hψκ, invTranspose_invTranspose]⟩
  have hj : ∀ g : GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L)),
      Matrix.GeneralLinearGroup.map j.toRingHom g =
        Matrix.GeneralLinearGroup.map κ.toRingHom (Matrix.GeneralLinearGroup.map i₀.toRingHom g) := fun g => by
    refine Units.ext (Matrix.ext fun a b => ?_)
    show j (g.val a b) = j (i₀.symm (i₀ (g.val a b)))
    rw [RingEquiv.symm_apply_apply]
  let σ' : GlobalTheory.SmGL.IrrRep (GL (Fin n) ((conjSP s).w.adicCompletion L)) :=
    ⟨σ.V, σ.ρ.comp ψ, fun v => (σ.smooth v).preimage hψc,
      GlobalTheory.LocCompSplit.isIrreducible_comp_of_surjective σ.ρ ψ hψs σ.irr⟩
  refine ⟨κ, σ', LinearEquiv.refl ℂ σ.V, hκ, fun x => ?_, ⟨i', T, hi', hi'L, hTi, hTm, fun x hx a => ?_⟩, fun g a => ?_⟩
  · rw [← hi'L, conjSP_i, IsCMField.complexConj_apply_apply, ← hiL]
    show j (i₀.symm (i₀ (s.i x))) = j (s.i x)
    rw [RingEquiv.symm_apply_apply]
  · have h1 : ψ (Matrix.GeneralLinearGroup.map j.toRingHom (invTranspose n (s.loc n x))) =
        Matrix.GeneralLinearGroup.map i₀.toRingHom (s.loc n x) := by
      rw [hj, hψκ, map_invTranspose, invTranspose_invTranspose]
    have h2 := hTe x hx a
    rw [← h1, ← conjSP_loc] at h2
    exact h2
  · show σ.ρ (invTranspose n g) a = σ.ρ (ψ (Matrix.GeneralLinearGroup.map κ.toRingHom g)) a
    rw [hψκ]
end GlobalTheory.ConjLocComp

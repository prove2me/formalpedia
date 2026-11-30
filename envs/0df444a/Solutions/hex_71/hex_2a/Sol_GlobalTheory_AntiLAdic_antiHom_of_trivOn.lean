-- Prove2me | solution 1 for GlobalTheory.AntiLAdic.antiHom_of_trivOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:15.573874+00:00
-- url     : https://prove2.me/submissions/cbd4ad3a-5ce4-46b4-b69b-c2245487246c

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Theorems.hex_9a.hex_86.Thm_GlobalTheory_AntiLAdic_conjHom_apply
import Theorems.hex_33.hex_98.Thm_GlobalTheory_AntiLAdic_isFrob_conjHom
import Theorems.hex_08.hex_27.Thm_GlobalTheory_AntiLAdic_continuous_conjHom
import Theorems.hex_c3.hex_cc.Thm_GlobalTheory_AntiLAdic_conjPl_symm
import Theorems.hex_b8.hex_ae.Thm_GlobalTheory_AntiLAdic_normV_conjPl
import Theorems.hex_a2.hex_3d.Thm_GlobalTheory_AntiLAdic_isPlaceOver_moveVal_conjPl
import Theorems.hex_77.hex_b4.Thm_GlobalTheory_AntiLAdic_val_mul_val_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_FrobDense_eq_one_of_frob
import Theorems.hex_a8.hex_2c.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob_unr
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_9d.hex_03.Thm_GlobalTheory_Mem_UnrAe_finite_ramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiLAdic
open NumberField IsDedekindDomain
open scoped Pointwise
namespace GlobalTheory.AntiLAdic
namespace _root_.GlobalTheory.AntiLAdic
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (c : E ≃ₐ[F] E), Module.finrank F E = 2 → c ≠ 1 → (∀ x, c (c x) = x) → (∀ (P : HeightOneSpectrum (𝓞 E)) (k : Fˣ), _root_.Formalism.L2.Host.ordF P (_root_.Formalism.L2.Host.upF F k) = _root_.Formalism.L2.Host.ordF (P.under (𝓞 F)) k) → ∀ (Ω : Type) [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (cc : Ω ≃+* Ω), (∀ x : E, cc (algebraMap E Ω x) = algebraMap E Ω (c x)) → ∀ (art : _root_.Neutral.B1.Ideles E →* _root_.GlobalTheory.HeckeGal.Gab E Ω), _root_.GlobalTheory.HeckeGal.IsGlobalArtin art → ∀ (l : ℕ) [Fact l.Prime] (ι : _root_.Formalism.ConjugateSelfDual.Qbar l ≃+* ℂ) (χ : _root_.Formalism.L2.Host.HChar E) (n : (E →+* ℂ) → ℤ) (r : _root_.Formalism.ConjugateSelfDual.G E Ω →* (_root_.Formalism.ConjugateSelfDual.Qbar l)ˣ), Continuous r → _root_.GlobalTheory.HeckeGal.IsLAdicOf art ι χ n r → χ.TrivOn F → _root_.Formalism.BasicNotions.AntiHom cc r := by
  intro F E _ _ _ _ _ c h2 hne hinv hr Ω _ _ _ cc hcc art hart l _ ι χ n r hrc hlad ht
  classical
  have hc : ∀ x : E, ∃ y : E, cc.symm (algebraMap E Ω x) = algebraMap E Ω y := fun x =>
    ⟨c.symm x, by rw [RingEquiv.symm_apply_eq, hcc, AlgEquiv.apply_symm_apply]⟩
  have hinv' : ∀ x, c.toRingEquiv (c.toRingEquiv x) = x := fun x => hinv x
  have hex := _root_.GlobalTheory.Mem.Chr.existsUnique_conjPl c.toRingEquiv
  choose conjPrime₂ hconjP using fun w => (hex w).exists
  have hconj2 : ∀ w, conjPrime₂ (conjPrime₂ w) = w := fun w =>
    (hex (conjPrime₂ w)).unique (hconjP (conjPrime₂ w)) (_root_.GlobalTheory.AntiLAdic.conjPl_symm hinv' (hconjP w))
  have hlfin : {w : HeightOneSpectrum (𝓞 E) | (l : 𝓞 E) ∈ w.asIdeal}.Finite := by
    have hI : Ideal.span {(l : 𝓞 E)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
    exact (Ideal.finite_factors hI).subset (fun w hw => Ideal.dvd_span_singleton.mpr hw)
  have hfin : {w : HeightOneSpectrum (𝓞 E) | ¬ χ.UnrAt w ∨ (l : 𝓞 E) ∈ w.asIdeal}.Finite :=
    (_root_.GlobalTheory.Mem.UnrAe.finite_ramified χ).union hlfin
  set T := hfin.toFinset with hT
  have hgood : ∀ w ∉ T, χ.UnrAt w ∧ (l : 𝓞 E) ∉ w.asIdeal := by
    intro w hw
    rw [hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or, not_not] at hw
    exact hw
  let φ : _root_.Formalism.ConjugateSelfDual.G E Ω →* (_root_.Formalism.ConjugateSelfDual.Qbar l)ˣ := (r.comp (_root_.GlobalTheory.AntiLAdic.conjHom cc hc)) * r
  have hφc : Continuous φ := by
    show Continuous (fun g => r (_root_.GlobalTheory.AntiLAdic.conjHom cc hc g) * r g)
    exact (hrc.comp (_root_.GlobalTheory.AntiLAdic.continuous_conjHom cc hc)).mul hrc
  have hφ : φ = 1 := by
    refine _root_.GlobalTheory.FrobDense.eq_one_of_frob E Ω art hart _ φ hφc
      (T ∪ T.image conjPrime₂) ?_
    intro v hv A hA σ hσ
    rw [Finset.mem_union, not_or] at hv
    have hv' : conjPrime₂ v ∉ T := by
      intro hmemT
      exact hv.2 (Finset.mem_image.mpr ⟨conjPrime₂ v, hmemT, hconj2 v⟩)
    obtain ⟨hU, hl⟩ := hgood v hv.1
    obtain ⟨hU', hl'⟩ := hgood (conjPrime₂ v) hv'
    have hA' := _root_.GlobalTheory.AntiLAdic.isPlaceOver_moveVal_conjPl hcc (hconjP v) hA
    have hσ' : _root_.Formalism.ConjugateSelfDual.IsFrob (F := E) (_root_.GlobalTheory.AntiRamConj.moveVal cc A) (_root_.Formalism.ConjugateSelfDual.normV (conjPrime₂ v))
        (_root_.GlobalTheory.AntiLAdic.conjHom cc hc σ) := by
      rw [_root_.GlobalTheory.AntiLAdic.normV_conjPl (hconjP v)]
      exact _root_.GlobalTheory.AntiLAdic.isFrob_conjHom cc hc hσ
    have r1 := hlad.frob_unr hart (Or.inl hl) hU hA hσ
    have r2 := hlad.frob_unr hart (Or.inl hl') hU' hA' hσ'
    have hval := _root_.GlobalTheory.AntiLAdic.val_mul_val_conj c h2 hne hr χ ht (hconjP v) hU hU'
    show r (_root_.GlobalTheory.AntiLAdic.conjHom cc hc σ) * r σ = 1
    apply Units.ext
    rw [Units.val_mul, r1, r2, Units.val_one, ← mul_inv, ← map_mul, ← Units.val_mul,
      mul_comm (χ.val (conjPrime₂ v)), hval, Units.val_one, map_one, inv_one]
  intro g g' hg'
  have hgg : g' = _root_.GlobalTheory.AntiLAdic.conjHom cc hc g :=
    AlgEquiv.ext fun x => by rw [hg', _root_.GlobalTheory.AntiLAdic.conjHom_apply]
  have h1 : r (_root_.GlobalTheory.AntiLAdic.conjHom cc hc g) * r g = 1 := DFunLike.congr_fun hφ g
  rw [hgg]
  exact eq_inv_of_mul_eq_one_left h1
end _root_.GlobalTheory.AntiLAdic
end GlobalTheory.AntiLAdic

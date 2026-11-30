-- Prove2me | solution 1 for GlobalTheory.AntiLAdic.val_mul_val_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:21.192719+00:00
-- url     : https://prove2.me/submissions/14b46b05-2c69-4d0a-9148-74c31ece51d2

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a2.hex_55.Thm_Formalism_L2_Host_HChar_resFin_apply
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_58.hex_23.Thm_GlobalTheory_HeckeProduct_locK_unr
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_ad.hex_2f.Thm_GlobalTheory_Mem_Chr_under_eq_iff_conjPl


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
variable {E : Type} [Field E] [NumberField E]
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.AntiLAdic
namespace _root_.GlobalTheory.AntiLAdic
theorem _root_.solution {F : Type} [Field F] [NumberField F] [Algebra F E] (c : E ≃ₐ[F] E)
    (h2 : Module.finrank F E = 2) (hne : c ≠ 1)
    (hr : ∀ (P : HeightOneSpectrum (𝓞 E)) (k : Fˣ), _root_.Formalism.L2.Host.ordF P (_root_.Formalism.L2.Host.upF F k) = _root_.Formalism.L2.Host.ordF (P.under (𝓞 F)) k)
    (χ : _root_.Formalism.L2.Host.HChar E) (ht : χ.TrivOn F) {v v' : HeightOneSpectrum (𝓞 E)} (h : _root_.GlobalTheory.Mem.Chr.ConjPl c.toRingEquiv v v')
    (hu : χ.UnrAt v) (hu' : χ.UnrAt v') : χ.val v * χ.val v' = 1 := by
  classical
  obtain ⟨u, hvu⟩ : ∃ u, HeightOneSpectrum.under (𝓞 F) v = u := ⟨_, rfl⟩
  have hv'u : HeightOneSpectrum.under (𝓞 F) v' = u :=
    ((_root_.GlobalTheory.Mem.Chr.under_eq_iff_conjPl c h2 hne v v').mpr (Or.inr h)).trans hvu
  have hmem : ∀ P, P ∈ _root_.Formalism.L2.Host.aboveF (L := E) F u ↔ P = v ∨ P = v' := by
    intro P
    unfold _root_.Formalism.L2.Host.aboveF
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, ← hvu,
      _root_.GlobalTheory.Mem.Chr.under_eq_iff_conjPl c h2 hne v P]
    constructor
    · rintro (hP | hP)
      · exact Or.inl hP
      · exact Or.inr ((_root_.GlobalTheory.Mem.Chr.existsUnique_conjPl _ v).unique hP h)
    · rintro (hP | hP)
      · exact Or.inl hP
      · exact Or.inr (hP ▸ h)
  have hloc : ∀ P, HeightOneSpectrum.under (𝓞 F) P = u → χ.UnrAt P →
      χ.locK P (_root_.Formalism.L2.Host.upF F (_root_.Formalism.L2.Host.unif u)) = χ.val P := by
    intro P hP hPu
    rw [_root_.GlobalTheory.HeckeProduct.locK_unr χ hPu, hr, hP, _root_.GlobalTheory.Mem.Chr.ordF_unif_self,
      zpow_one]
  have hprod := ht.1 u (_root_.Formalism.L2.Host.unif u)
  rw [_root_.Formalism.L2.Host.HChar.resFin_apply] at hprod
  by_cases hvv : v = v'
  · subst hvv
    have hset : _root_.Formalism.L2.Host.aboveF (L := E) F u = {v} := by
      ext P
      rw [hmem, Finset.mem_singleton, or_self]
    rw [hset, Finset.prod_singleton, hloc v hvu hu] at hprod
    rw [hprod, one_mul]
  · have hset : _root_.Formalism.L2.Host.aboveF (L := E) F u = {v, v'} := by
      ext P
      rw [hmem, Finset.mem_insert, Finset.mem_singleton]
    rw [hset, Finset.prod_pair hvv, hloc v hvu hu, hloc v' hv'u hu'] at hprod
    exact hprod
end _root_.GlobalTheory.AntiLAdic
end GlobalTheory.AntiLAdic

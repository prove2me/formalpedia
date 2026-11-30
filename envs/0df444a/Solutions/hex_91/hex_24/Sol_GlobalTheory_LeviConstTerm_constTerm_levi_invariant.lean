-- Prove2me | solution 1 for GlobalTheory.LeviConstTerm.constTerm_levi_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:44:03.459125+00:00
-- url     : https://prove2.me/submissions/f9bb5c9a-cf25-4cf5-8a87-cd3852e1577c

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
import Theorems.hex_97.hex_a8.Thm_GlobalTheory_LeviConstTerm_setIntegral_comp_aut
import Theorems.hex_b6.hex_95.Thm_GlobalTheory_LeviConstTerm_conjN_add
import Theorems.hex_63.hex_c5.Thm_GlobalTheory_LeviConstTerm_conjN_conjN
import Theorems.hex_1e.hex_0a.Thm_GlobalTheory_LeviConstTerm_continuous_conjN
import Theorems.hex_7d.hex_d5.Thm_GlobalTheory_LeviConstTerm_conjN_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_9c.hex_9d.Thm_GlobalTheory_LeviConstTerm_unip_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CuspRep_unip_add
import Theorems.hex_12.hex_c8.Thm_GlobalTheory_CuspRep_unip_algebraMap
import Theorems.hex_89.hex_ed.Thm_GlobalTheory_LeviGA_blkGL_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviConstTerm
variable {R : Type} [CommRing R] {a r : ℕ}
namespace GlobalTheory.LeviConstTerm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (hr : r ≤ a) [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E)) (𝓕 : Set (BlockIx a r → Ad E)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratN E a r) 𝓕 μ → μ 𝓕 = 1 → ∀ f : GA E a → ℂ, (∀ γ g, f (ratGL E a γ * g) = f g) → ∀ (γ : GL (Fin r) E × GL (Fin (a - r)) E) (g : GA E a), ∫ x in 𝓕, f (unip x * (ratGL E a (GlobalTheory.LeviGA.blkGL hr γ) * g)) ∂μ = ∫ x in 𝓕, f (unip x * g) ∂μ := by
  intro E _ _ _ a r hr _ _ μ 𝓕 hμ h𝓕 h1 f hf γ g
  haveI : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm
  haveI : Countable (ratN E a r) := by
    have : ((ratN E a r : AddSubgroup _) : Set (BlockIx a r → Ad E)) = Set.range
        (AddMonoidHom.compLeft (algebraMap E (Ad E)).toAddMonoidHom (BlockIx a r)) := AddMonoidHom.coe_range _
    change Countable (((ratN E a r : AddSubgroup _) : Set (BlockIx a r → Ad E)))
    rw [this]; exact (Set.countable_range _).to_subtype
  haveI : SecondCountableTopology (Ad E) := GlobalTheory.AdelicUnitaryTop.secondCountable_adele E
  haveI : LocallyCompactSpace (Ad E) := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele E
  set h : (BlockIx a r → Ad E) → ℂ := fun x => f (unip x * g) with hh
  have hinv : ∀ (γ : ratN E a r) (x : BlockIx a r → Ad E), h (γ +ᵥ x) = h x := by
    rintro ⟨_, e, rfl⟩ x
    change f (unip ((fun p => algebraMap E (Ad E) (e p)) + x) * g) = f (unip x * g)
    rw [unip_add, unip_algebraMap, mul_assoc, hf]
  obtain ⟨m, hm⟩ : ∃ m, m = GlobalTheory.LeviGA.blkGL hr γ := ⟨_, rfl⟩
  have hb : IsBlockSL2Embedding r m.val := hm ▸ GlobalTheory.LeviGA.blkGL_block hr γ
  have hb' : IsBlockSL2Embedding r m⁻¹.val := by
    rw [hm, ← map_inv]; exact GlobalTheory.LeviGA.blkGL_block hr γ⁻¹
  rw [← hm]
  have e1 : (ratGL E a m).val = m.val.map (algebraMap E (Ad E)) := rfl
  have e2 : (ratGL E a m)⁻¹.val = m⁻¹.val.map (algebraMap E (Ad E)) := rfl
  have hB : IsBlockSL2Embedding r (ratGL E a m).val := e1 ▸ hb.map _
  have hB' : IsBlockSL2Embedding r (ratGL E a m)⁻¹.val := e2 ▸ hb'.map _
  let T : (BlockIx a r → Ad E) ≃ₜ+ (BlockIx a r → Ad E) :=
    { toFun := conjN (ratGL E a m)⁻¹.val (ratGL E a m).val
      invFun := conjN (ratGL E a m).val (ratGL E a m)⁻¹.val
      left_inv := conjN_conjN hB' hB (Units.mul_inv _) (Units.mul_inv _)
      right_inv := conjN_conjN hB hB' (Units.inv_mul _) (Units.inv_mul _)
      map_add' := conjN_add _ _
      continuous_toFun := continuous_conjN _ _
      continuous_invFun := continuous_conjN _ _ }
  have hL : ∀ x, f (unip x * (ratGL E a m * g)) = h (T x) := fun x => by
    rw [← mul_assoc, unip_mul _ hB hB', mul_assoc, hf]; rfl
  simp_rw [hL]
  refine setIntegral_comp_aut (ratN E a r) μ 𝓕 h𝓕 h1 T ?_ ?_ h hinv
  · rintro _ ⟨e, rfl⟩
    exact ⟨conjN m⁻¹.val m.val e, (conjN_map (algebraMap E (Ad E)) _ _ e).symm⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨conjN m.val m⁻¹.val e, (conjN_map (algebraMap E (Ad E)) _ _ e).symm⟩
end GlobalTheory.LeviConstTerm

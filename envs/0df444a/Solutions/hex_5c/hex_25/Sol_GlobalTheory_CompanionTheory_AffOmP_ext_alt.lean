-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.ext_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:13:35.259179+00:00
-- url     : https://prove2.me/submissions/b2a9ec9e-d243-4c62-9c05-72cc7d6cc185

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {H : Type 1} [AddCommGroup H] [Module K H] {d a : ℕ}
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (Cl : (Fin a → Fin d) → A →ₗ[K] H)
    (h0 : ∀ I, ¬ Function.Injective I → Cl I = 0)
    (hs : ∀ (I : Fin a → Fin d) (π : Equiv.Perm (Fin a)) (x : A), Cl (I ∘ π) x = (Equiv.Perm.sign π : ℤ) • Cl I x)
    (hb : Function.Bijective fun x : Idx a d → A => ∑ J : Idx a d, Cl J.1 (x J)) :
    ∃ e : Om K A a ≃ₗ[K] H, ∀ (I : Fin a → Fin d) (x : A), e (x • exteriorPower.ιMulti A a (b ∘ I)) = Cl I x := by
  classical
  let ε : Idx a d ≃ Set.powersetCard (Fin d) a :=
    { toFun := fun J => Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono J.1 J.2)
      invFun := fun s => ⟨Set.powersetCard.ofFinEmbEquiv.symm s, (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono⟩
      left_inv := fun J => Subtype.ext (by
        funext k
        simp)
      right_inv := fun s => by
        have : OrderEmbedding.ofStrictMono (⇑(Set.powersetCard.ofFinEmbEquiv.symm s))
            (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono = Set.powersetCard.ofFinEmbEquiv.symm s := by
          ext k
          simp
        simp [this] }
  let B := (b.exteriorPower a).reindex ε.symm
  have hB : ∀ J : Idx a d, B J = exteriorPower.ιMulti A a (b ∘ J.1) := by
    intro J
    have e1 : ε J = Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono J.1 J.2) := rfl
    simp only [B, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply, exteriorPower.ιMulti_family, e1]
    simp
  let L : (Idx a d → A) →ₗ[K] H := ∑ J : Idx a d, (Cl J.1).comp (LinearMap.proj J)
  have hL : ∀ x, L x = ∑ J : Idx a d, Cl J.1 (x J) := fun x => by simp [L]
  have hLb : Function.Bijective L := by
    have : (L : (Idx a d → A) → H) = fun x => ∑ J : Idx a d, Cl J.1 (x J) := funext hL
    rw [this]
    exact hb
  let e : Om K A a ≃ₗ[K] H := (B.equivFun.restrictScalars K).trans (LinearEquiv.ofBijective L hLb)
  have hJ : ∀ (J : Idx a d) (x : A), e (x • exteriorPower.ιMulti A a (b ∘ J.1)) = Cl J.1 x := by
    intro J x
    change L (B.equivFun (x • exteriorPower.ιMulti A a (b ∘ J.1))) = _
    rw [← hB, map_smul, hL]
    rw [Finset.sum_eq_single J]
    · simp [Module.Basis.equivFun_apply]
    · intro J' _ hne
      have : (Finsupp.single J (1 : A)) J' = 0 := Finsupp.single_eq_of_ne hne
      simp [Module.Basis.equivFun_apply, this]
    · simp
  refine ⟨e, fun I x => ?_⟩
  by_cases hI : Function.Injective I
  · let π := Tuple.sort I
    have hm : Monotone (I ∘ π) := Tuple.monotone_sort I
    have hsm : StrictMono (I ∘ π) := hm.strictMono_of_injective (hI.comp π.injective)
    have e1 : I = (I ∘ π) ∘ (π⁻¹ : Equiv.Perm (Fin a)) := by
      funext k
      simp
    have h1 := hJ ⟨I ∘ π, hsm⟩ x
    have h2 : exteriorPower.ιMulti A a (b ∘ I) =
        (Equiv.Perm.sign (π⁻¹ : Equiv.Perm (Fin a)) : ℤ) • exteriorPower.ιMulti A a (b ∘ (I ∘ π)) := by
      conv_lhs => rw [e1]
      exact (exteriorPower.ιMulti A a (M := Ω[A⁄K])).map_perm (b ∘ (I ∘ π)) (π⁻¹ : Equiv.Perm (Fin a))
    rw [h2, smul_comm, map_zsmul, h1, ← hs]
    rw [← e1]
  · have h1 : exteriorPower.ιMulti A a (b ∘ I) = 0 :=
      (exteriorPower.ιMulti A a (M := Ω[A⁄K])).map_eq_zero_of_not_injective _ fun h => hI (Function.Injective.of_comp h)
    rw [h1, smul_zero, map_zero, h0 I hI]
    rfl
end GlobalTheory.CompanionTheory.AffOmP

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_finite_b8e274bb17e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:40:33.245168+00:00
-- url     : https://prove2.me/submissions/1ca74c38-9a73-4540-bc17-fc3d7a997f54

import Mathlib
import Definitions.hex_27.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeEmbedSt
import Definitions.hex_81.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeDecompSt
import Definitions.hex_95.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeIndepSt
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_78.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombCyclicSt
import Definitions.hex_08.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeBadFiniteSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_d8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSFree
import Theorems.hex_ae.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_embed_mem_cechBc_cdab47618b78
import Theorems.hex_20.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_cocycle_decomp_201b8517d253
import Theorems.hex_0e.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_part_cyclic_9d3b54374777
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree
theorem _root_.solution (hE : KHFreeEmbed.Statement) (hD : KHFreeDecomp.Statement) (hI : KHFreeIndep.Statement)
    (hC : KHCombContract.Statement) (hY : KHCombCyclic.Statement) (hF : KHFreeBadFinite.Statement)
    (d c : K → ℤ) (n : ℕ) :
    Module.Finite S (KH.cechHc ι (fun c => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (c + d)) c n) := by
  classical
  set Z := KH.cechZc ι (fun c => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (c + d)) c n
  set Bf := (hF K ι (c + d)).toFinset
  have hBf : ∀ a ∈ Bf, blockSum a = c + d ∧ Bad a := fun a ha => (hF K ι (c + d)).mem_toFinset.mp ha
  let gen : ((Σ k, ι k) → ℤ) → KH.CechC S ι (MRingOver S ι ⧸ (⊥ : Ideal (MRingOver S ι))) n :=
    fun a => embed S a n (singOne S (negSet a) n)
  have hgen : ∀ a ∈ Bf, gen a ∈ Z := fun a ha =>
    ⟨(hE S K ι a).2.1 c d (hBf a ha).1 n _, by
      change KH.cechD S ι _ n (embed S a n _) = 0
      rw [(hE S K ι a).1, (hY S K ι (negSet a) n (hBf a ha).2).1, map_zero]⟩

  let Ψ : (Bf → S) →ₗ[S] Z :=
    LinearMap.codRestrict Z (∑ x : Bf, (LinearMap.proj x : (Bf → S) →ₗ[S] S).smulRight (gen x.1))
      (fun s => by
        simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
        exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hgen x.1 x.2))
  have hΨ : ∀ t, (Ψ t : KH.CechC S ι (MRingOver S ι ⧸ (⊥ : Ideal (MRingOver S ι))) n) =
      ∑ x : Bf, t x • gen x.1 := fun t => by
    simp only [Ψ, LinearMap.codRestrict_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
  refine Module.Finite.of_surjective ((Submodule.mkQ _).comp Ψ) ?_
  intro x
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨A, f, hA, rfl, hcoc⟩ := cocycle_decomp hE hD hI hz
  choose! s hs hsb using fun a (ha : a ∈ A) => part_cyclic hC hY a (hcoc a ha)
  refine ⟨fun x => if x.1 ∈ A then s x.1 else 0, ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, hΨ]
  have hsum : ∑ x : Bf, (if x.1 ∈ A then s x.1 else 0) • gen x.1 = ∑ a ∈ A, s a • gen a := by
    rw [Finset.sum_coe_sort Bf (fun a => (if a ∈ A then s a else 0) • gen a)]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    refine Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_
    have hs0 : s a = 0 := by
      by_contra h0
      exact hna (Finset.mem_inter.mpr ⟨ha, (hF K ι (c + d)).mem_toFinset.mpr ⟨hA a ha, hsb a ha h0⟩⟩)
    rw [hs0, zero_smul]
  rw [hsum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun a ha => ?_
  have he : embed S a n (f a) - s a • gen a = embed S a n (f a - s a • singOne S (negSet a) n) := by
    rw [map_sub, map_smul]
  rw [he]
  exact embed_mem_cechBc hE (hA a ha) (hs a ha)
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree

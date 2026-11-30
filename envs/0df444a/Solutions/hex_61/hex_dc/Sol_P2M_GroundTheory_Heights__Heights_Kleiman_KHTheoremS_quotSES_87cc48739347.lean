-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_quotSES_87cc48739347
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:39.558021+00:00
-- url     : https://prove2.me/submissions/a0aaaf5d-e38f-40bc-abfe-c0afe77f4575

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_3a.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgSFreeSt
import Definitions.hex_54.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgFiltSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Theorems.hex_ed.hex_74.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_bot_isMultiHomogIdeal_5f54790e4e03
import Theorems.hex_b4.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_proof_3e1de966b9e3
import Theorems.hex_76.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_proof_09a1a8e80479
import Theorems.hex_49.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubquot_proof_ddca209f5ba6
import Theorems.hex_d4.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1GenerationDevissage_proof_680543fabc4b
import Theorems.hex_63.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_isMGraded_shift_8de855010c1d
import Theorems.hex_c6.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_proof_a93c73148448
import Theorems.hex_97.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_proof_5074117096db


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
theorem _root_.solution (V : Ideal (MRingOver S ι)) (hV : IsMultiHomogIdeal V) (e : K → ℤ) :
    KH.IsMGraded S ι (subGrading (fun d => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (d + e)) (idealSub V)) ∧
    KH.IsMGraded S ι (fun d => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (d + e)) ∧
    KH.IsMGraded S ι (fun d => KH.quotPart S V (d + e)) ∧
    KH.IsMGradedMap S ι (subGrading (fun d => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (d + e)) (idealSub V))
      (fun d => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (d + e)) (idealSub V).subtype ∧
    KH.IsMGradedMap S ι (fun d => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (d + e))
      (fun d => KH.quotPart S V (d + e)) (quotMap V) ∧
    Function.Injective (idealSub V).subtype ∧ Function.Surjective (quotMap V) ∧
    LinearMap.range (idealSub V).subtype = LinearMap.ker (quotMap V) := by
  have hF := H1VanishingDevissage.isMGraded_shift (QuotPartGraded.proof S K ι ⊥ bot_isMultiHomogIdeal) e
  refine ⟨?_, hF, H1VanishingDevissage.isMGraded_shift (QuotPartGraded.proof S K ι V hV) e, fun _ _ hx => hx,
    ?_, Submodule.injective_subtype _, ?_, ?_⟩
  · obtain ⟨T, hT, rfl⟩ := hV
    have hN : idealSub (Ideal.span T) =
        Submodule.span (MRingOver S ι) (Ideal.Quotient.mk (⊥ : Ideal (MRingOver S ι)) '' T) := by
      rw [idealSub, Ideal.span, Submodule.map_span]
      rfl
    have hH : ∀ x ∈ Ideal.Quotient.mk (⊥ : Ideal (MRingOver S ι)) '' T,
        ∃ c', x ∈ KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (c' + e) := by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨a, ha⟩ := hT f hf
      refine ⟨(fun k => (a k : ℤ)) - e, ?_⟩
      rw [sub_add_cancel]
      refine Submodule.subset_span ⟨f, ⟨fun k => Int.natCast_nonneg _, ?_⟩, rfl⟩
      have : (fun k => ((a k : ℤ)).toNat) = a := funext fun k => Int.toNat_natCast _
      rw [this]
      exact ha
    rw [hN]
    exact (GradedSubquot.proof S K ι _ _ _ _ hF hH hH le_rfl).1
  · intro d x hx
    refine (Submodule.span_le (p := (KH.quotPart S V (d + e)).comap ((quotMap V).restrictScalars S))).2 ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  · intro y
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective V y
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  · rw [Submodule.range_subtype, quotMap, Submodule.ker_liftQ, Submodule.ker_mkQ, idealSub]
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS

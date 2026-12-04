-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_proof_218cf4b1fe62
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:56.150686+00:00
-- url     : https://prove2.me/submissions/b663fb82-db0b-45d1-881c-f757c18e46cd

import Mathlib
import Definitions.hex_b6.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchFillDimension
import Definitions.hex_f3.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicFibreInfinite
import Definitions.hex_db.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCriticalImageNull
import Definitions.hex_8e.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteMapOpen
import Definitions.hex_68.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVanishNearPoint
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_2b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchFillDimension
import Theorems.hex_d1.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_of_fin_fee48b73a058
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial Topology MeasureTheory
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace BranchFillDimension
theorem _root_.solution (hHF : HolomorphicFibreInfinite.Statement) :
    BranchFillDimension.Statement := by
  intro σ _ I h w k r φ B hI hh hw hφd hφi hφm hB hcov
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let ψ : MvPolynomial σ ℂ ≃+* MvPolynomial (Fin (Fintype.card σ)) ℂ := (renameEquiv ℂ e).toRingEquiv
  have hψ : ∀ q, ψ q = rename e q := fun _ => rfl
  have hψs : ∀ q, ψ.symm q = rename e.symm q := fun _ => rfl
  let J : Ideal (MvPolynomial (Fin (Fintype.card σ)) ℂ) := I.comap ψ.symm
  have hJ : J.IsPrime := Ideal.comap_isPrime _ _
  have hmemJ : ∀ q, q ∈ J ↔ ψ.symm q ∈ I := fun _ => Iff.rfl
  let L : (σ → ℂ) →L[ℂ] (Fin (Fintype.card σ) → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm i)
  let M : (Fin (Fintype.card σ) → ℂ) →L[ℂ] (σ → ℂ) :=
    ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (e s)
  have hLM : ∀ x, L (M x) = x := fun x => funext fun i => by simp [L, M]
  have hML : ∀ z, M (L z) = z := fun z => funext fun s => by simp [L, M]
  have heval : ∀ z q, eval (L z) (ψ q) = eval z q := by
    intro z q
    have hc : L z ∘ e = z := funext fun s => by simp [L]
    rw [hψ, eval_rename, hc]
  have hZ : ∀ z, L z ∈ zeroLocus J ↔ z ∈ zeroSetIn I := by
    intro z
    constructor
    · intro hz q hq
      rw [← heval]
      exact hz _ (by rw [hmemJ, RingEquiv.symm_apply_apply]; exact hq)
    · intro hz q hq
      rw [← ψ.apply_symm_apply q, heval]
      exact hz _ ((hmemJ q).1 hq)
  have hdim : ringKrullDim (MvPolynomial σ ℂ ⧸ I) = ringKrullDim (MvPolynomial (Fin (Fintype.card σ)) ℂ ⧸ J) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I J ψ (Ideal.comap_symm (I := I) ψ))
  rw [hdim]
  refine BranchFillDimension.of_fin hHF _ J (ψ h) (L w) k r (L ∘ φ) (M ⁻¹' B) hJ ?_ ((hZ w).2 hw)
    (L.differentiable.comp_differentiableOn hφd) ?_ ?_ ?_ ?_
  · rw [hmemJ, RingEquiv.symm_apply_apply]
    exact hh
  · intro t ht t' ht' htt
    exact hφi ht ht' (by simpa [hML] using congrArg M htt)
  · intro t ht
    exact (hZ _).2 (hφm ht)
  · exact M.continuous.continuousAt.preimage_mem_nhds (by rwa [hML])
  · rintro x ⟨⟨hxZ, hxB⟩, hxh⟩
    rw [← hLM x] at hxZ hxh
    obtain ⟨t, ht, hteq⟩ := hcov ⟨⟨(hZ _).1 hxZ, hxB⟩, fun h0 => hxh (by simpa [heval] using h0)⟩
    exact ⟨t, ht, by simp [hteq, hLM]⟩
end BranchFillDimension
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets

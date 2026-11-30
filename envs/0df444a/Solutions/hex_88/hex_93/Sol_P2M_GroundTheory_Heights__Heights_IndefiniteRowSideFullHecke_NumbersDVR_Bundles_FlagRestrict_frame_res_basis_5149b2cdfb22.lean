-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_frame_res_basis_5149b2cdfb22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:03.943139+00:00
-- url     : https://prove2.me/submissions/14519ad4-b0af-4d1c-8900-52f4635deb65

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Theorems.hex_26.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_apply_7413009be642
import Theorems.hex_c8.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_stalk_coords_d51a0958292b
import Theorems.hex_5a.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_sum_e537bf2b181c
import Theorems.hex_2a.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_exists_coordMap_9df7ee33df0d
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_2c.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_one_4b03c195606b
import Theorems.hex_c0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_zero_ee2625e99caf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
variable (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {f : Ω}
  (hf : f ∈ chartRing O (mseg x) s) (hf0 : rs x Q f ≠ 0) {b : Fin N → V}
  (hlat : ∀ e, (∃ n : ℕ, f ^ n • e ∈ B.lat s) ↔ ∃ a : Fin N → Ω,
    (∀ q, ∃ n : ℕ, f ^ n * a q ∈ chartRing O (mseg x) s) ∧ e = ∑ q, a q • b q)
include hPQ hs hf hf0 hlat
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hb : LinearIndependent Ω b) (hsp : Submodule.span Ω (Set.range b) = ⊤) :
    LinearIndependent (FractionRing (MRingOver (kap O) ι ⧸ Q))
        (fun q => resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩) ∧
      Submodule.span (FractionRing (MRingOver (kap O) ι ⧸ Q))
        (Set.range fun q => resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩) = ⊤ := by
  let bas : Module.Basis (Fin N) Ω V := Module.Basis.mk hb (by rw [hsp])
  have hbas : ∀ q, bas q = b q := fun q => Module.Basis.mk_apply _ _ q
  obtain ⟨φ, hφ⟩ := exists_coordMap hPQ hs hf hf0 hlat bas hbas
  constructor
  · apply LinearIndependent.of_comp φ
    have e : ∀ q q', φ (resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩) q' =
        Pi.basisFun (FractionRing (MRingOver (kap O) ι ⧸ Q)) (Fin N) q q' := by
      intro q q'
      rw [hφ, Pi.basisFun_apply]
      have h1 : bas.equivFun (b q) q' = Pi.single (M := fun _ => Ω) q 1 q' := by
        rw [← hbas q, Module.Basis.equivFun_self]
        simp [Pi.single_apply, eq_comm]
      change rs x Q (bas.equivFun (b q) q') = _
      rw [h1, Pi.single_apply, Pi.single_apply]
      split_ifs
      · exact rs_one hPQ
      · exact rs_zero hPQ
    have e' : φ ∘ (fun q => resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩) =
        Pi.basisFun (FractionRing (MRingOver (kap O) ι ⧸ Q)) (Fin N) := by
      funext q q'
      exact e q q'
    rw [e']
    exact (Pi.basisFun _ _).linearIndependent
  · refine Submodule.eq_top_iff'.2 fun z => ?_
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    induction t using TensorProduct.induction_on with
    | zero => rw [Submodule.Quotient.mk_zero]; exact zero_mem _
    | tmul r m =>
      have e : (Submodule.Quotient.mk (r ⊗ₜ[ℤ] m) : resFibre O x Q B) = r • resMap O x Q B m := by
        rw [resMap_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      rw [e]
      refine Submodule.smul_mem _ r ?_
      obtain ⟨a, ha, hm⟩ := stalk_coords hPQ hs hf hf0 hlat m.2
      rw [resMap_sum hPQ hs hf hf0 hlat ha m hm]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
    | add u v hu hv => rw [Submodule.Quotient.mk_add]; exact add_mem hu hv
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict

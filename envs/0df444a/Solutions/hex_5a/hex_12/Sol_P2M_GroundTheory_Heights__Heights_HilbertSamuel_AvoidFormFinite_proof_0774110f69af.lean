-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_proof_0774110f69af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:41:41.376745+00:00
-- url     : https://prove2.me/submissions/ab9efa7c-43e8-4ecc-9e94-8b8072bc2740

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_44.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_isMultiHomog_prod_94f11c0ae7c8
import Theorems.hex_64.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_rep_0d66fa67b82d
import Theorems.hex_be.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_phi_smul_83773fc90192
import Theorems.hex_7e.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_sep_f8dcedc1a3b3
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open AvoidFormFinite
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace AvoidFormFinite
theorem _root_.solution : AvoidFormFinite.Statement := by
  intro K _ ι _ S G e he hG hS hcone
  classical
  obtain ⟨N₀, hrep⟩ := exists_rep hS hG he hcone
  let P : ((Σ k, ι k) → ℂ) → Prop := fun z => (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) ∧ ∀ s ∈ S, eval z s = 0
  let V : Set (Mon (ι := ι) (N₀ • e) → ℂ) := Set.range (fun z : {z // P z} => phi G e N₀ z.1)
  have horb : ∀ z t, P z → P t → phi G e N₀ z = phi G e N₀ t →
      ∃ r : K → ℂ, (∀ k, r k ≠ 0) ∧ z = fun p => r p.1 * t p := by
    intro z t hz ht hzt
    by_contra hn
    obtain ⟨Q, hQ, hQt, hQz⟩ := exists_sep he hz.1 ht.1 hn
    obtain ⟨d, hd⟩ := hrep 1 Q (by rw [one_smul]; exact hQ)
    have h1 := hd z hz.2 (hcone z hz.1 hz.2)
    have h2 := hd t ht.2 (hcone t ht.1 ht.2)
    rw [hzt, ← h2, hQt, zero_div, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact hQz h1
    · exact pow_ne_zero _ (hcone z hz.1 hz.2) h1
  choose pre hpre0 using fun v : V => v.2
  have hpre : ∀ v : V, phi G e N₀ (pre v).1 = v := fun v => hpre0 v
  have hli : LinearIndependent ℂ (fun v : V => (v : Mon (ι := ι) (N₀ • e) → ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hsep : ∀ j ∈ s.erase i, ∃ Q : MRingOver ℂ ι, IsMultiHomog Q e ∧ eval (pre j).1 Q = 0 ∧
        eval (pre i).1 Q ≠ 0 := by
      intro j hj
      refine exists_sep he (pre i).2.1 (pre j).2.1 ?_
      rintro ⟨r, hr, hrz⟩
      apply (Finset.mem_erase.1 hj).1
      apply Subtype.ext
      rw [← hpre j, ← hpre i, hrz, phi_smul hG N₀ r hr]
    choose! Q hQe hQz hQi using hsep
    have hF := isMultiHomog_prod (s.erase i) Q (fun _ => e) hQe
    rw [Finset.sum_const] at hF
    obtain ⟨d, hd⟩ := hrep _ _ hF
    have hval : ∀ v : V, ∑ ν, d ν * (v : Mon (ι := ι) (N₀ • e) → ℂ) ν =
        eval (pre v).1 (∏ j ∈ s.erase i, Q j) / eval (pre v).1 G ^ (s.erase i).card := by
      intro v
      rw [hd _ (pre v).2.2 (hcone _ (pre v).2.1 (pre v).2.2), hpre v]
    have h0 : ∑ v ∈ s, g v * (eval (pre v).1 (∏ j ∈ s.erase i, Q j) /
        eval (pre v).1 G ^ (s.erase i).card) = 0 := by
      simp_rw [← hval]
      have hz : ∀ ν, ∑ v ∈ s, g v * (v : Mon (ι := ι) (N₀ • e) → ℂ) ν = 0 := fun ν => by
        have := congrFun hsum ν
        simpa [Finset.sum_apply] using this
      calc ∑ v ∈ s, g v * ∑ ν, d ν * (v : Mon (ι := ι) (N₀ • e) → ℂ) ν
          = ∑ ν, d ν * ∑ v ∈ s, g v * (v : Mon (ι := ι) (N₀ • e) → ℂ) ν := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp [hz]
    rw [Finset.sum_eq_single i (fun v hv hvi => by
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hvi, hv⟩) (hQz v (Finset.mem_erase.2 ⟨hvi, hv⟩)),
        zero_div, mul_zero]) (fun h => absurd hi h)] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exfalso
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rw [map_prod] at h
        exact (Finset.prod_ne_zero_iff.2 fun j hj => hQi j hj) h
      · exact pow_ne_zero _ (hcone _ (pre i).2.1 (pre i).2.2) h
  haveI : Finite V := hli.finite_of_isNoetherian
  haveI := Fintype.ofFinite V
  refine ⟨Finset.univ.image fun v => (pre v).1, fun z hz hzS => ?_⟩
  let v : V := ⟨phi G e N₀ z, ⟨z, hz, hzS⟩, rfl⟩
  exact ⟨(pre v).1, Finset.mem_image_of_mem _ (Finset.mem_univ v),
    horb z (pre v).1 ⟨hz, hzS⟩ (pre v).2 (hpre v).symm⟩
end AvoidFormFinite
end GroundTheory.Heights₂.Heights.HilbertSamuel

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_proof_38923830f264
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:17:09.943155+00:00
-- url     : https://prove2.me/submissions/f32917ff-21c8-4da0-be48-2aea0d13e43e

import Mathlib
import Definitions.hex_7b.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StSemilocResidueFrac
import Definitions.hex_7c.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocFinite
import Definitions.hex_74.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocMaxIdeals
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsUnitOfNumMem
import Definitions.hex_1f.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocRankFrac
import Definitions.hex_7b.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocResidueFrac
import Theorems.hex_42.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_evLoc_spec_e16d5efc3bff
import Theorems.hex_05.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_isUnit_of_rep_302d1e1b094c
import Theorems.hex_b3.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_evLoc_ne_zero_iff_dca614484923
import Theorems.hex_05.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_aeval_memI_576bd686c249
import Theorems.hex_a9.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_mem_rangeSubfield_256513a2046f
import Theorems.hex_66.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_algebraMap_mem_of_int_12a3bf9bb8a6
import Theorems.hex_91.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_mem_of_atPrime_042fe231d9ab
import Theorems.hex_33.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFrac_length_quot_eq_relfinrank_5f604ca6cb09
import Theorems.hex_1e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_X_cf870dae9c4f
import Theorems.hex_fe.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocRankFrac_aeval_scale_div_83e03c384ca6
import Theorems.hex_67.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_exists_rep_569c3fcb9a3c
import Theorems.hex_d2.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_frHom_X_ne_zero_1717d23a360b
import Theorems.hex_00.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_frHom_eq_zero_iff_cc85a26563f0
import Theorems.hex_85.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_X
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 IndefiniteRowSideFullHecke.Inter
open SemilocResidueFrac SemilocRankFrac regularityLocalResidue_holds
namespace GroundTheory.Heights₂.Heights.Inter
namespace SemilocResidueFrac
theorem _root_.solution (hFin : SemilocFinite.Statement) (hMax : SemilocMaxIdeals.Statement) :
    SemilocResidueFrac.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' n s α W hv hP' hQ hs hsQ hW W' hW' _ G' i' hi' F _ _ hF
  classical
  have := hP'.2.1.1
  have := imageZ_isPrime_of_prime v P'
  let _ := (locToSemiloc hv P' W).toAlgebra
  have hW'p : W'.IsPrime := hW'.1.1
  have hPW' : P' ≤ W' := hW'.2.1
  have hWW : imageZ v W' = W := hW'.2.2
  have hWp : W.IsPrime := hW.1.1.1
  have hQW : imageZ v P' ≤ W := le_sup_left.trans hW.1.1.2
  have hFinAB := (hFin K ι K' ι' κ v P' n s α W hv hP' hQ hs hsQ hW).1
  obtain ⟨h𝔪, hloc⟩ := (hMax K ι K' ι' κ v P' n s α W hv hP' hQ hs hsQ hW).1 W' hW'
  let y' : (Σ k', ι' k') → G'.Φ' := fun q => G'.x' q / G'.x' ⟨q.1, i' q.1⟩
  have hx0 : ∀ k', G'.x' ⟨k', i' k'⟩ ≠ 0 := fun k' h =>
    hi' k' ((aeval_eq_zero_iff W' G'.x' G'.genericFibre_ker_target).1 (by rw [aeval_X]; exact h))
  let ρ' := evLoc P' W' hPW' G'.x' G'.genericFibre_ker_target
  let ρB := ρ'.comp (semiToLoc P' (fibreOver v P' W) W' hW')
  have hkerB : ∀ b, ρB b = 0 ↔ b ∈ semiMaxIdeal P' (fibreOver v P' W) W' hW' := fun b => by
    rw [semiMaxIdeal, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← not_iff_not, not_not,
      ← Ne, RingHom.comp_apply, evLoc_ne_zero_iff]
  have hnz : ∀ f : MRing ι, aeval (G'.x' ∘ v) f = 0 ↔ f ∈ W := fun f => by
    rw [← aeval_rename, aeval_eq_zero_iff W' G'.x' G'.genericFibre_ker_target, ← hWW]
    rfl
  have hA : ∀ (a : locRing (imageZ v P') W) (u w : MRing ι),
      (a : FractionRing (MRing ι ⧸ imageZ v P')) * frHom (imageZ v P') w = frHom (imageZ v P') u →
      ρB (algebraMap _ _ a) * aeval (G'.x' ∘ v) w = aeval (G'.x' ∘ v) u := by
    intro a u w e
    have hfr : ∀ f : MRing ι, fracMapZ v P' (frHom (imageZ v P') f) = frHom P' (rename v f) :=
      fun f => fracMapZ_algebraMap v P' f
    have e' := congrArg (fracMapZ v P') e
    rw [map_mul, hfr, hfr] at e'
    rw [← aeval_rename, ← aeval_rename]
    exact evLoc_spec P' W' hPW' G'.x' G'.genericFibre_ker_target
      (z := semiToLoc P' (fibreOver v P' W) W' hW' (locToSemiloc hv P' W a)) e'
  have hAunit : ∀ a : locRing (imageZ v P') W, ρB (algebraMap _ _ a) ≠ 0 → IsUnit a := fun a ha => by
    obtain ⟨u, w, c, hu, hw, hwW, e⟩ := exists_rep hWp a.2
    have h := hA a u w e
    refine isUnit_of_rep (imageZ v P') W hQW hu hw (fun huW => ha ?_) e
    rw [(hnz u).2 huW] at h
    exact (mul_eq_zero.1 h).resolve_right (mt (hnz w).1 hwW)
  have hch : ∀ {a b : K'}, a = b → G'.x' ⟨a, i' a⟩ = G'.x' ⟨b, i' b⟩ := by
    rintro a b rfl
    rfl
  have hsc : G'.x' = fun q => y' q * G'.x' ⟨q.1, i' q.1⟩ :=
    funext fun q => (div_mul_cancel₀ _ (hx0 q.1)).symm
  have hscv : G'.x' ∘ v = fun p => (y' ∘ v) p * G'.x' ⟨κ p.1, i' (κ p.1)⟩ := funext fun p => by
    show G'.x' (v p) = G'.x' (v p) / G'.x' ⟨(v p).1, i' (v p).1⟩ * G'.x' ⟨κ p.1, i' (κ p.1)⟩
    rw [hch (hv.2.2.1 p), div_mul_cancel₀ _ (hx0 _)]

  have hρ'L : ∀ z, ρ' z ∈ IntermediateField.adjoin F (Set.range y') := fun z => by
    obtain ⟨u, w, c, hu, hw, hwW, e⟩ := exists_rep hW'p z.2
    have h := evLoc_spec P' W' hPW' G'.x' G'.genericFibre_ker_target e
    have e2 := aeval_scale_div y' hx0 hu hw
    rw [← hsc] at e2
    rw [eq_div_of_mul_eq (mt (aeval_eq_zero_iff W' G'.x' G'.genericFibre_ker_target).1 hwW) h, e2]
    exact div_mem (aeval_memI (IntermediateField.adjoin F (Set.range y'))
        (fun q => IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩) u)
      (aeval_memI (IntermediateField.adjoin F (Set.range y')) (fun q => IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩) w)
  have hρAL₀ : ∀ a : locRing (imageZ v P') W, ρB (algebraMap _ _ a) ∈ IntermediateField.adjoin F (Set.range (y' ∘ v)) := fun a => by
    obtain ⟨u, w, c, hu, hw, hwW, e⟩ := exists_rep hWp a.2
    have h := hA a u w e
    have e2 := aeval_scale_div (y' ∘ v) (c := fun k => G'.x' ⟨κ k, i' (κ k)⟩) (fun k => hx0 _) hu hw
    rw [← hscv] at e2
    rw [eq_div_of_mul_eq (mt (hnz w).1 hwW) h, e2]
    exact div_mem (aeval_memI (IntermediateField.adjoin F (Set.range (y' ∘ v)))
        (fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩) u)
      (aeval_memI (IntermediateField.adjoin F (Set.range (y' ∘ v))) (fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩) w)

  have hinvB : ∀ b, ρB b ≠ 0 → ∃ c, ρB c * ρB b = 1 := fun b hb => by
    obtain ⟨c, i, hi, e⟩ := h𝔪.exists_inv fun h => hb ((hkerB b).2 h)
    refine ⟨c, ?_⟩
    have h := congrArg ρB e
    rwa [map_add, map_mul, (hkerB i).2 hi, add_zero, map_one] at h
  have hinvA : ∀ a : locRing (imageZ v P') W, ρB (algebraMap _ (semiLocRing P' (fibreOver v P' W)) a) ≠ 0 →
      ∃ c, ρB (algebraMap _ (semiLocRing P' (fibreOver v P' W)) c) * ρB (algebraMap _ _ a) = 1 :=
    fun a ha => by
      obtain ⟨u, rfl⟩ := hAunit a ha
      refine ⟨(↑(u⁻¹) : locRing (imageZ v P') W), ?_⟩
      rw [← map_mul ρB, ← map_mul (algebraMap _ _), Units.inv_mul, map_one, map_one]
  let SB := rangeSubfield ρB hinvB
  let SA := rangeSubfield (ρB.comp (algebraMap (locRing (imageZ v P') W) _)) hinvA
  have hLB : IntermediateField.adjoin F (Set.range y') ≤
      SB.toIntermediateField (algebraMap_mem_of_int hF SB) := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨q, rfl⟩
    have hz := mem_locRing_of_form hPW' (AvoidRing.isMultiHomog_X q.1 q.2)
      (AvoidRing.isMultiHomog_X q.1 (i' q.1)) (hi' q.1)
    have e := evLoc_spec P' W' hPW' G'.x' G'.genericFibre_ker_target (z := ⟨_, hz⟩) (u := X q) (w := X ⟨q.1, i' q.1⟩)
      (by rw [mul_assoc, inv_mul_cancel₀ (frHom_X_ne_zero hPW' hi' q.1), mul_one])
    rw [aeval_X, aeval_X] at e
    show y' q ∈ SB
    rw [show y' q = ρ' ⟨_, hz⟩ from (eq_div_of_mul_eq (hx0 q.1) e).symm]
    let _ := (semiToLoc P' (fibreOver v P' W) W' hW').toAlgebra
    exact mem_of_atPrime (semiMaxIdeal P' (fibreOver v P' W) W' hW') ρ' hkerB SB
      (mem_rangeSubfield ρB hinvB) _
  have hL₀A : IntermediateField.adjoin F (Set.range (y' ∘ v)) ≤
      SA.toIntermediateField (algebraMap_mem_of_int hF SA) := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨⟨k, i⟩, rfl⟩
    obtain ⟨j, hj⟩ := hW.2 k
    obtain ⟨⟨k0, i0⟩, hp0⟩ := hv.2.2.2 ⟨κ k, i' (κ k)⟩ ⟨k, rfl⟩
    obtain rfl : k0 = k := hv.1 ((hv.2.2.1 ⟨k0, i0⟩).symm.trans (congrArg Sigma.fst hp0))
    have mem : ∀ i₁ : ι k0, frHom (imageZ v P') (X ⟨k0, i₁⟩) * (frHom (imageZ v P') (X ⟨k0, j⟩))⁻¹ ∈
        locRing (imageZ v P') W := fun i₁ =>
      mem_locRing_of_form hQW (AvoidRing.isMultiHomog_X k0 i₁) (AvoidRing.isMultiHomog_X k0 j) hj
    have hj0 : frHom (imageZ v P') (X ⟨k0, j⟩) ≠ 0 := fun h => hj (hQW (frHom_eq_zero_iff.1 h))
    have val : ∀ i₁ : ι k0, ρB (algebraMap _ _ (⟨_, mem i₁⟩ : locRing (imageZ v P') W)) * G'.x' (v ⟨k0, j⟩) =
        G'.x' (v ⟨k0, i₁⟩) := fun i₁ => by
      have := hA ⟨_, mem i₁⟩ (X ⟨k0, i₁⟩) (X ⟨k0, j⟩)
        (by rw [mul_assoc, inv_mul_cancel₀ hj0, mul_one])
      rwa [aeval_X, aeval_X] at this
    have hxj : G'.x' (v ⟨k0, j⟩) ≠ 0 := fun h => hj ((hnz _).1 (by rw [aeval_X]; exact h))
    have e : (y' ∘ v) ⟨k0, i⟩ = ρB (algebraMap _ _ (⟨_, mem i⟩ : locRing (imageZ v P') W)) /
        ρB (algebraMap _ _ (⟨_, mem i0⟩ : locRing (imageZ v P') W)) := by
      rw [eq_div_of_mul_eq hxj (val i), eq_div_of_mul_eq hxj (val i0), div_div_div_cancel_right₀ hxj, hp0]
      show G'.x' (v ⟨k0, i⟩) / G'.x' ⟨(v ⟨k0, i⟩).1, i' (v ⟨k0, i⟩).1⟩ = _
      rw [hch (hv.2.2.1 _)]
    show (y' ∘ v) ⟨k0, i⟩ ∈ SA
    rw [e]
    exact div_mem (mem_rangeSubfield _ hinvA _) (mem_rangeSubfield _ hinvA _)
  have hle : IntermediateField.adjoin F (Set.range (y' ∘ v)) ≤ IntermediateField.adjoin F (Set.range y') :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨p, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨v p, rfl⟩)
  exact length_quot_eq_relfinrank (semiMaxIdeal P' (fibreOver v P' W) W' hW') ρB hkerB _ _ hle
    (fun b => hρ'L _) (fun y hy => hLB hy) hρAL₀ (fun y hy => hL₀A hy)
end SemilocResidueFrac
end GroundTheory.Heights₂.Heights.Inter

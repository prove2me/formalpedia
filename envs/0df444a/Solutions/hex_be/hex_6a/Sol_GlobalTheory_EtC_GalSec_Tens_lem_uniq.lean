-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.Tens.lem_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:52.221761+00:00
-- url     : https://prove2.me/submissions/950de916-86bd-4679-a426-bcd2e680ba15

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
import Theorems.hex_81.hex_be.Thm_GlobalTheory_EtC_GalSec_Tens_apply_mem_conj
import Theorems.hex_c7.hex_f5.Thm_GlobalTheory_EtC_GalSec_Tens_pick_spec
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
private theorem tens_idem_self {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Type} [CommRing B]
    (g₀ : Ω →+* B) (θ r : Ω) (hr : r ∈ Tens.conj K Ω θ) :
    Tens.idem (K := K) g₀ θ (g₀ r) ⟨r, hr⟩ = 1 := by
  classical
  unfold Tens.idem
  simp only [← map_sub, ← map_prod, ← map_mul]
  rw [inv_mul_cancel₀, map_one]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun e => ?_
  exact Finset.ne_of_mem_erase hj (Subtype.ext e.symm)
private theorem tens_idem_of_ne {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Type} [CommRing B]
    (g₀ : Ω →+* B) (θ r : Ω) (hr : r ∈ Tens.conj K Ω θ) (s : Tens.conj K Ω θ)
    (h : (⟨r, hr⟩ : Tens.conj K Ω θ) ≠ s) :
    Tens.idem (K := K) g₀ θ (g₀ r) s = 0 := by
  classical
  unfold Tens.idem
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := ⟨r, hr⟩) ?_ (sub_self _))
  exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
private theorem map_tens_idem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B C : Type} [CommRing B]
    [CommRing C] (f : B →+* C) (g₀ : Ω →+* B) (θ : Ω) (b : B) (s : Tens.conj K Ω θ) :
    f (Tens.idem (K := K) g₀ θ b s) = Tens.idem (K := K) (f.comp g₀) θ (f b) s := by
  unfold Tens.idem
  simp only [map_mul, map_prod, map_sub, RingHom.comp_apply]
private theorem map_tens_lev {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B C : Type} [CommRing B]
    [CommRing C] (f : B →+* C) (g₀ : Ω →+* B) {k : ℕ} (gs : Fin k → (Ω →+* B)) (θ : Ω)
    (φ : LCRing K Ω k) :
    f (Tens.lev g₀ gs θ φ) = Tens.lev (f.comp g₀) (fun i => f.comp (gs i)) θ φ := by
  unfold Tens.lev
  simp only [map_sum, map_mul, map_prod, map_tens_idem, RingHom.comp_apply]
private theorem tens_lev_legHom_eq_of_dependsOn {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (k : ℕ)
    (θ : Ω) (φ : LCRing K Ω k) (hφ : Tens.DependsOn K Ω k θ φ) :
    Tens.lev (legHom K Ω k 0) (fun i => legHom K Ω k i.succ) θ φ = φ := by
  classical
  ext g
  change LocallyConstant.evalRingHom g (Tens.lev (legHom K Ω k 0) (fun i => legHom K Ω k i.succ) θ φ) = φ g
  rw [map_tens_lev]
  have h0 : (LocallyConstant.evalRingHom g).comp (legHom K Ω k 0) = RingHom.id Ω := by
    ext a; simp [legHom]
  have h1 : ∀ i, ((LocallyConstant.evalRingHom g).comp (legHom K Ω k i.succ)) θ = g i θ := by
    intro i; simp [legHom, coord_apply]
  have hmem : ∀ i, g i θ ∈ Tens.conj K Ω θ := fun i => Tens.apply_mem_conj θ (g i)
  unfold Tens.lev
  simp only [h0, h1, RingHom.id_apply]
  rw [Finset.sum_eq_single (fun i => (⟨g i θ, hmem i⟩ : Tens.conj K Ω θ))]
  · dsimp only
    rw [Finset.prod_eq_one (fun i _ => by
      have := tens_idem_self (K := K) (RingHom.id Ω) θ (g i θ) (hmem i)
      rwa [RingHom.id_apply] at this), mul_one]
    exact hφ _ _ (fun i => Tens.pick_spec (K := K) k θ _ (fun j => hmem j) i)
  · intro t _ ht
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      have := tens_idem_of_ne (K := K) (RingHom.id Ω) θ (g i θ) (hmem i) (t i) (Ne.symm hi)
      rwa [RingHom.id_apply] at this), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
namespace GlobalTheory.EtC.GalSec.Tens
end GlobalTheory.EtC.GalSec.Tens
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
namespace GlobalTheory.EtC.GalSec.Tens
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (k : ℕ) (B : Type) [CommRing B] (u u' : GlobalTheory.EtC.GalSec.LCRing K Ω k →+* B), (∀ φ : GlobalTheory.EtC.GalSec.LCRing K Ω k, ∃ θ : Ω, GlobalTheory.EtC.GalSec.Tens.DependsOn K Ω k θ φ) → (∀ i, u.comp (GlobalTheory.EtC.GalSec.legHom K Ω k i) = u'.comp (GlobalTheory.EtC.GalSec.legHom K Ω k i)) → u = u' := by
  intro K Ω _ _ _ _ k B _ u u' hdep hleg
  ext φ
  obtain ⟨θ, hθ⟩ := hdep φ
  rw [← tens_lev_legHom_eq_of_dependsOn k θ φ hθ, map_tens_lev, map_tens_lev]
  simp only [hleg]
end GlobalTheory.EtC.GalSec.Tens

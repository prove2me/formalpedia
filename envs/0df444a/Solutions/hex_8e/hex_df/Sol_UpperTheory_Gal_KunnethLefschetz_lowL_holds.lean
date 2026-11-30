-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.lowL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:34.396324+00:00
-- url     : https://prove2.me/submissions/05d1464e-380d-48cb-b431-0bbba8303a35

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_e3.hex_5f.Def_Development_EtaleCohomology_EtaleTrace_H0LimitCoherence
import Definitions.hex_0f.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_LowLHolds
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_1d.hex_41.Thm_LateralTheory_EtaleTrace_H0LimitCoherence_rep_of
import Theorems.hex_b5.hex_f8.Thm_LateralTheory_EtaleTrace_H0LimitCoherence_tensor_form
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace LateralTheory.EtaleTrace.H0LimitCoherence
open scoped TensorProduct
namespace UpperTheory.Gal.KunnethLefschetz
private theorem sub_of (l : ℕ) [Fact l.Prime] {E : Spc} {n : ℤ} (h : ∀ j, Subsingleton (Ht (l ^ j) E n 0)) :
    Subsingleton (HQ l E n 0) := by
  have hx : ∀ x : Hl l E n 0, x = 0 := by
    intro x
    apply Subtype.ext
    funext j
    exact @Subsingleton.elim _ (h j) _ _
  refine ⟨fun z w => ?_⟩
  obtain ⟨b, x, -, rfl⟩ := tensor_form l z
  obtain ⟨c, y, -, rfl⟩ := tensor_form l w
  rw [hx x, hx y, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
end UpperTheory.Gal.KunnethLefschetz
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace LateralTheory.EtaleTrace.H0LimitCoherence
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution : LowL := by
  intro hI hP l _ k _ _ hl hR hT
  have hu : IsUnit ((l : ℕ) : Γ(S k, ⊤)) := by
    simpa using (isUnit_iff_ne_zero.mpr hl).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  obtain ⟨ω, hω, hone⟩ := hR.one_def (S k) hu
  obtain ⟨hsurj, hinj⟩ := rep_of ω
    (fun j z => by
      obtain ⟨a, ha⟩ := (hT j).1.1 z
      exact ⟨a, by rw [ha]; simp [lv, hω]⟩)
    (fun j a ha => (hT j).1.2 a (by simpa [lv, hω] using ha))
  let e : ℤ_[l] ≃ₗ[ℤ_[l]] Hl l (sch.obj (S k)) 0 0 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ_[l] _ ω)
      ⟨fun c d hcd => by
        have h0 : (c - d) • ω = 0 := by
          simpa [sub_smul, sub_eq_zero] using hcd
        exact sub_eq_zero.mp (hinj _ h0),
       fun x => by
        obtain ⟨c, hc⟩ := hsurj x
        exact ⟨c, by simp [hc]⟩⟩
  let Φ : V l (S k) 0 ≃ₗ[ℤ_[l]] ℚ_[l] :=
    (TensorProduct.congr (LinearEquiv.refl ℤ_[l] ℚ_[l]) e.symm).trans (TensorProduct.rid ℤ_[l] ℚ_[l])
  have hΦ : ∀ (q : ℚ_[l]) (u : Hl l (sch.obj (S k)) 0 0),
      Φ (q ⊗ₜ u) = ((e.symm u : ℤ_[l]) : ℚ_[l]) * q := by
    intro q u
    simp [Φ, Algebra.smul_def]
  have he : ∀ c : ℤ_[l], e.symm (c • ω) = c := by
    intro c
    rw [LinearEquiv.symm_apply_eq]
    rfl
  have hsm : ∀ r : ℚ_[l], r • oneV l (S k) = r ⊗ₜ ω := by
    intro r
    rw [hone, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hΦr : ∀ r : ℚ_[l], Φ (r • oneV l (S k)) = r := by
    intro r
    rw [hsm, hΦ]
    have := he 1
    rw [one_smul] at this
    rw [this]
    simp
  have key : ∀ (b : ℤ_[l]) (u : Hl l (sch.obj (S k)) 0 0), b ≠ 0 →
      ((b : ℚ_[l])⁻¹ ⊗ₜ[ℤ_[l]] u : V l (S k) 0) = 0 → u = 0 := by
    intro b u hb h
    have h1 := congrArg Φ h
    rw [hΦ, map_zero] at h1
    have hb' : (b : ℚ_[l]) ≠ 0 := fun h' => hb (Subtype.ext h')
    have h2 : ((e.symm u : ℤ_[l]) : ℚ_[l]) = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact h3
      · exact absurd h3 (inv_ne_zero hb')
    have h4 : e.symm u = 0 := Subtype.ext h2
    simpa using congrArg e h4
  have hpb : ∀ {X : Scheme} (y : S k ⟶ X) (q : ℚ_[l]) (x : Hl l (sch.obj X) 0 0),
      pb l y 0 (q ⊗ₜ x) = q ⊗ₜ pullHl l (sch.map y) 0 0 x := by
    intro X y q x
    simp only [pb, pullHQ, LinearMap.baseChange_tmul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X n hn
    exact sub_of l (fun j => ((In.a9 hI) (ZMod (l ^ j)) (tw (l ^ j) 0)).1 (sch.obj X) n hn)
  · intro n hn
    exact sub_of l (fun j => hP hI k (l ^ j) n 0 hn)
  · intro z
    obtain ⟨b, x, hb, rfl⟩ := tensor_form l z
    obtain ⟨c, rfl⟩ := hsurj x
    refine ⟨(c : ℚ_[l]) * (b : ℚ_[l])⁻¹, ?_, ?_⟩
    · apply Φ.injective
      rw [hΦr, hΦ, he]
    · intro r hr
      have h1 := congrArg Φ hr
      rw [hΦr, hΦ, he] at h1
      exact h1.symm
  · intro X p hp z hz
    obtain ⟨b, x, hb, rfl⟩ := tensor_form l z
    have hx : x = 0 := by
      apply Subtype.ext
      funext j
      apply ((hT j).2 p hp (x.1 j)).1
      intro y
      have h1 := hz y
      rw [hpb] at h1
      have h2 := key b _ hb h1
      exact congrArg (fun w : Hl l (sch.obj (S k)) 0 0 => w.1 j) h2
    rw [hx, TensorProduct.tmul_zero]
  · intro X p hp hc z y y'
    obtain ⟨b, x, hb, rfl⟩ := tensor_form l z
    rw [hpb, hpb]
    congr 1
    apply Subtype.ext
    funext j
    exact ((hT j).2 p hp (x.1 j)).2 hc y y'
end UpperTheory.Gal.KunnethLefschetz

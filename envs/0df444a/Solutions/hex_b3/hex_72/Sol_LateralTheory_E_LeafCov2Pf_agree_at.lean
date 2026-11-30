-- Prove2me | solution 1 for LateralTheory.E.LeafCov2Pf.agree_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:20.047474+00:00
-- url     : https://prove2.me/submissions/4a6583b1-4b19-41cc-ad80-63970558fe0f

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_d4.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_EtLocOfOpens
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



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov2Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafCov2Pf
theorem _root_.solution {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B) (hQ : QIso α I)
    (U : (Spec (CommRingCat.of B)).Opens) (hU : IsCompl' I U) (T : Scheme.{0})
    (a b : T ⟶ Spec (CommRingCat.of W))
    (h : a ≫ Spec.map (CommRingCat.ofHom α) = b ≫ Spec.map (CommRingCat.ofHom α)) (t : T)
    (ht : (a ≫ Spec.map (CommRingCat.ofHom α)) t ∉ U) :
    T.fromSpecResidueField t ≫ a = T.fromSpecResidueField t ≫ b := by
  set c := T.fromSpecResidueField t
  set φa := Spec.preimage (c ≫ a)
  set φb := Spec.preimage (c ≫ b)
  have ea : Spec.map φa = c ≫ a := Spec.map_preimage _
  have eb : Spec.map φb = c ≫ b := Spec.map_preimage _
  have hab : CommRingCat.ofHom α ≫ φa = CommRingCat.ofHom α ≫ φb := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ea, eb, Category.assoc, Category.assoc, h]
  have hI : I ≤ (show PrimeSpectrum B from (a ≫ Spec.map (CommRingCat.ofHom α)) t).asIdeal := by
    by_contra hn
    exact ht ((hU _).2 hn)
  obtain ⟨s⟩ : Nonempty (Spec (T.residueField t)) := ⟨IsLocalRing.closedPoint (T.residueField t)⟩
  have hpt : (a ≫ Spec.map (CommRingCat.ofHom α)) t = Spec.map (CommRingCat.ofHom α ≫ φa) s := by
    rw [Spec.map_comp, ea, Category.assoc, Scheme.Hom.comp_apply c, Scheme.fromSpecResidueField_apply]
  have hkill : ∀ x ∈ I, φa (α x) = 0 := by
    intro x hx
    have hx' := hI hx
    rw [hpt] at hx'
    change x ∈ Ideal.comap (CommRingCat.ofHom α ≫ φa).hom (show PrimeSpectrum (T.residueField t) from s).asIdeal at hx'
    have hb : (show PrimeSpectrum (T.residueField t) from s).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [Ideal.mem_comap, hb] at hx'
    simpa using hx'
  have hab' : ∀ x, φa (α x) = φb (α x) := fun x => by
    have := congrArg (fun f => f.hom x) hab
    simpa using this
  have hφ : φa = φb := by
    ext w
    obtain ⟨q, hq⟩ := hQ.2 (Ideal.Quotient.mk (I.map α) w)
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hq
    have hk : ∀ φ : CommRingCat.of W ⟶ T.residueField t, (∀ x ∈ I, φ (α x) = 0) →
        ∀ y ∈ I.map α, φ y = 0 := by
      intro φ hφ y hy
      have : I.map α ≤ RingHom.ker φ.hom :=
        Ideal.map_le_iff_le_comap.2 fun x hx => by simpa [RingHom.mem_ker] using hφ x hx
      exact this hy
    have h1 := hk φa hkill _ hq
    have h2 := hk φb (fun x hx => by rw [← hab']; exact hkill x hx) _ hq
    rw [map_sub] at h1 h2
    have h3 := hab' b'
    change φa w = φb w
    rw [sub_eq_zero] at h1 h2
    rw [← h1, ← h2]
    exact h3.symm ▸ rfl
  rw [← ea, ← eb, hφ]
end LateralTheory.E.LeafCov2Pf

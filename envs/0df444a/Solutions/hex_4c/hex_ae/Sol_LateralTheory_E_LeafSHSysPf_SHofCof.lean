-- Prove2me | solution 1 for LateralTheory.E.LeafSHSysPf.SHofCof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:37:02.83476+00:00
-- url     : https://prove2.me/submissions/fc1bd2ff-cd06-46af-bb99-c810119b423d

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Theorems.hex_20.hex_13.Thm_LateralTheory_E_LeafSHSysPf_unit_of_cof
import Theorems.hex_63.hex_08.Thm_LateralTheory_E_LeafSHSysPf_isLocalRing_of_cof
import Theorems.hex_82.hex_36.Thm_LateralTheory_E_LeafSHSysPf_monic_rep
import Theorems.hex_2d.hex_47.Thm_LateralTheory_E_LeafSHSysPf_root_of_cof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
attribute [instance] NSys.cat NSys.filt
open Polynomial IsLocalRing
namespace LateralTheory.E.LeafSHSysPf
theorem _root_.solution : LeafSHofCof := by
  intro J _ _ D c hc hC
  have hL := isLocalRing_of_cof D c hc hC
  obtain ⟨Ω, _, _, ω, H⟩ := hC
  have hmax : ∀ a : c.pt, a ∈ maximalIdeal c.pt ↔ ω a = 0 := fun a => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h; by_contra h'; exact h (unit_of_cof D c hc ω H a h')
    · intro h hu; have := hu.map ω; rw [h] at this; exact not_isUnit_zero this
  have : Nontrivial c.pt := ω.domain_nontrivial
  have hH : HenselianLocalRing c.pt := by
    refine { toIsLocalRing := hL, is_henselian := ?_ }
    intro f hf a₀ h1 h2
    obtain ⟨j, P, hP, hPm⟩ := monic_rep D c hc f hf
    have e : P.map (ω.comp (c.ι.app j).hom) = f.map ω := by rw [← Polynomial.map_map, hP]
    obtain ⟨b, hb, hbω⟩ := root_of_cof D c ω H j P hPm (ω a₀)
      (by rw [e, Polynomial.eval_map, eval₂_at_apply, ← hmax]; exact h1)
      (by rw [← derivative_map, e, derivative_map, Polynomial.eval_map, eval₂_at_apply]
          intro h0; have := h2.map ω; rw [h0] at this; exact not_isUnit_zero this)
    refine ⟨b, ?_, ?_⟩
    · rw [hP] at hb; exact hb
    · rw [hmax, map_sub, hbω, sub_self]
  refine ⟨hH, ?_⟩
  have hk : RingHom.ker (residue c.pt) ≤ RingHom.ker ω := fun a ha => by
    rw [RingHom.mem_ker, residue_eq_zero_iff] at ha; exact (hmax a).1 ha
  let ωb : ResidueField c.pt →+* Ω := RingHom.liftOfSurjective (residue c.pt) residue_surjective ⟨ω, hk⟩
  have hωb : ωb.comp (residue c.pt) = ω := RingHom.liftOfRightInverse_comp _ _ _ _
  refine IsSepClosed.of_exists_root _ (fun p hpm hirr hsep => ?_)
  have hl : p ∈ lifts (residue c.pt) := (lifts_iff_coeff_lifts p).2 (fun n => residue_surjective _)
  obtain ⟨pt, hpt, -, hptm⟩ := lifts_and_degree_eq_and_monic hl hpm
  obtain ⟨j, P, hP, hPm⟩ := monic_rep D c hc pt hptm
  have e : P.map (ω.comp (c.ι.app j).hom) = p.map ωb := by
    rw [← Polynomial.map_map, hP, ← hpt, Polynomial.map_map, hωb]
  have hdeg : (p.map ωb).degree ≠ 0 := by
    rw [degree_map]; intro h0
    exact hirr.not_isUnit (by rw [hpm.natDegree_eq_zero.1 (natDegree_eq_zero_iff_degree_le_zero.2 h0.le)]; exact isUnit_one)
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root (p.map ωb) hdeg hsep.map
  have hd := hsep.map (f := ωb) |>.aeval_derivative_ne_zero (x := y) (by rw [coe_aeval_eq_eval]; exact hy)
  rw [coe_aeval_eq_eval] at hd
  obtain ⟨b, hb, -⟩ := root_of_cof D c ω H j P hPm y (by rw [e]; exact hy)
    (by rw [← derivative_map, e]; exact hd)
  refine ⟨residue c.pt b, ?_⟩
  rw [← hpt, Polynomial.eval_map, eval₂_at_apply, ← hP, hb, map_zero]
end LateralTheory.E.LeafSHSysPf

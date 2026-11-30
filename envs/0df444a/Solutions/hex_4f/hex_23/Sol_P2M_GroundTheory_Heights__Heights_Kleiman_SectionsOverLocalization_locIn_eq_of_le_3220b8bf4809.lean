-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_3220b8bf4809
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:27:35.296857+00:00
-- url     : https://prove2.me/submissions/b8b39a6c-efc9-4fb0-ace8-a7df8ca90d6a

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A R : Subalgebra S Ω) (h : A ≤ R) (P : Ideal R) [hP : P.IsPrime]
    (hR : ∀ r : R, ∃ s : A, Subalgebra.inclusion h s ∉ P ∧ (r : Ω) * s ∈ A) :
    locIn R P = locIn A (P.comap (Subalgebra.inclusion h)) := by
  have ne0 : ∀ t : R, t ∉ P → (t : Ω) ≠ 0 := by
    intro t ht h0
    exact ht (by rw [show t = 0 from Subtype.ext h0]; exact P.zero_mem)
  apply le_antisymm
  · refine Subring.closure_le.mpr ?_
    rintro _ ⟨r, t, ht, rfl⟩
    obtain ⟨s, hs, hrs⟩ := hR r
    obtain ⟨s', hs', hts⟩ := hR t
    have hs0 : (s : Ω) ≠ 0 := ne0 _ hs
    have hs'0 : (s' : Ω) ≠ 0 := ne0 _ hs'
    have ht0 : (t : Ω) ≠ 0 := ne0 _ ht
    let a : A := ⟨(r : Ω) * s, hrs⟩
    let a' : A := ⟨(t : Ω) * s', hts⟩
    have hden : a' * s ∉ P.comap (Subalgebra.inclusion h) := by
      rw [Ideal.mem_comap, map_mul]
      have e : Subalgebra.inclusion h a' = t * Subalgebra.inclusion h s' := Subtype.ext rfl
      rw [e]
      intro hm
      rcases hP.mem_or_mem hm with hm | hm
      · rcases hP.mem_or_mem hm with hm | hm
        · exact ht hm
        · exact hs' hm
      · exact hs hm
    refine Subring.subset_closure ⟨a * s', a' * s, hden, ?_⟩
    show (r : Ω) / t = (r * s * s') / (t * s' * s)
    field_simp
  · refine Subring.closure_le.mpr ?_
    rintro _ ⟨a, b, hb, rfl⟩
    exact Subring.subset_closure ⟨Subalgebra.inclusion h a, Subalgebra.inclusion h b, hb, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

-- Prove2me | solution 1 for GlobalTheory.Ker.Mov.onto_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:22:26.993574+00:00
-- url     : https://prove2.me/submissions/3a5c0c65-19f1-4394-abb7-c69e706143b7

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Theorems.hex_31.hex_f0.Thm_GlobalTheory_Ker_Mov_onto_iff
import Theorems.hex_5f.hex_09.Thm_GlobalTheory_Ker_Mov_span_eq_top_of_into
import Theorems.hex_e2.hex_9d.Thm_GlobalTheory_Ker_Mov_into_smul
import Theorems.hex_1e.hex_8e.Thm_GlobalTheory_Ker_Mov_into_idq
import Theorems.hex_f9.hex_b5.Thm_GlobalTheory_Ker_Mov_idq_fg
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_Ker_Mov_idq_span
import Theorems.hex_af.hex_64.Thm_GlobalTheory_AdLat_exists_lattice_latOf
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Mov
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate GlobalTheory.SW
open scoped TensorProduct Matrix nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Ker.Mov
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG)
    (hs : Submodule.span E (L : Set (Fin n → E)) = ⊤) (m m' : Matrix (Fin n) (Fin n) (RA F E)) (h : m * m' = 1) :
    (∃ L' : Submodule (𝓞 E) (Fin n → E), (L'.FG ∧ Submodule.span E (L' : Set (Fin n → E)) = ⊤) ∧ Onto F m L L') ∧
    ∀ L' : Submodule (𝓞 E) (Fin n → E), L'.FG → Onto F m L L' →
      Submodule.span E (L' : Set (Fin n → E)) = ⊤ ∧ Onto F m' L' L ∧
      (∀ L'' : Submodule (𝓞 E) (Fin n → E), L''.FG → Onto F m L L'' → L'' = L') ∧
      (∀ m₂ (L'' : Submodule (𝓞 E) (Fin n → E)), Onto F m₂ L' L'' → Onto F (m₂ * m) L L'') ∧
      ∀ 𝔞 𝔟 : Ideal (𝓞 E), 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → Onto F m (𝔞 • L) (𝔞 • L') ∧
        Onto F m (idq 𝔞 𝔟 L) (idq 𝔞 𝔟 L') ∧ (idq 𝔞 𝔟 L).FG ∧
        Submodule.span E (idq 𝔞 𝔟 L : Set (Fin n → E)) = ⊤ := by
  have h' : m' * m = 1 := mul_eq_one_comm.1 h
  constructor
  · obtain ⟨Λ, -, h2, h3, h4⟩ := exists_lattice_latOf F E n L ⟨m, m', h, h'⟩ hL hs
    refine ⟨Λ, ⟨h2, h3⟩, fun u => ?_⟩
    rw [← SetLike.mem_coe, h4]
    exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, e.symm⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, e.symm⟩⟩
  · intro L' hL' H
    obtain ⟨H1, H2⟩ := (onto_iff h).1 H
    have hs' := span_eq_top_of_into h hL hs H1
    refine ⟨hs', (onto_iff h').2 ⟨H2, H1⟩, fun L'' hL'' K => ?_, fun m₂ L'' K u => ?_,
      fun 𝔞 𝔟 ha hb => ⟨(onto_iff h).2 ⟨into_smul H1 𝔞, into_smul H2 𝔞⟩,
        (onto_iff h).2 ⟨into_idq H1 𝔞 𝔟 hb, into_idq H2 𝔞 𝔟 hb⟩, idq_fg hL 𝔞 𝔟 hb, idq_span hs 𝔞 𝔟 ha⟩⟩
    · have hs'' := span_eq_top_of_into h hL hs ((onto_iff h).1 K).1
      ext v
      rw [← (hat_rational_points_and_approx F E n L'' hL'' hs'').1,
        ← (hat_rational_points_and_approx F E n L' hL' hs').1, K, H]
    · rw [K]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨z, hz, rfl⟩ := (H w).1 hw
        exact ⟨z, hz, Matrix.mulVec_mulVec _ _ _⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨m *ᵥ z, H1 z hz, (Matrix.mulVec_mulVec _ _ _).symm⟩
end GlobalTheory.Ker.Mov

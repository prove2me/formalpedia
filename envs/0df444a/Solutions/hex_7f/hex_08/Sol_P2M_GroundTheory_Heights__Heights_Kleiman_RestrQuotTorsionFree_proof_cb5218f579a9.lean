-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_RestrQuotTorsionFree_proof_cb5218f579a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:20:11.397921+00:00
-- url     : https://prove2.me/submissions/9bc41e23-6671-4149-b4ff-c52902babb4d

import Mathlib
import Definitions.hex_09.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsRestrQuotTorsionFree
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_31.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreSectionsFlat
import Definitions.hex_3a.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrQuotTorsionFree
import Theorems.hex_24.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_idealMod_of_algebraMap_mul_mem_d6a9246660b6
import Theorems.hex_f9.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_of_map_mem_map_31a912463f73
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace RestrQuotTorsionFree
theorem _root_.solution : RestrQuotTorsionFree.Statement.{u, w} := by
  intro S _ _ F _ _ _ Ω _ _ _ _ N x L qq hq hconst e hsub

  have hle : ∀ (p : Poly S N) (d : ℕ), p.IsHomogeneous d → aeval x p = 0 → p ∈ qq := by
    intro p d hp hp0
    refine mem_of_map_mem_map (F := F) hq hconst (hsub.le ?_)
    rw [mem_primeOf_of_isHomogeneous x (hp.map _), MvPolynomial.aeval_map_algebraMap]
    exact hp0
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro s t hst
  by_cases hs : s = 0
  · exact Or.inl hs
  right
  have hsC : (C s : Poly S N) ∉ qq := fun h => hs (hconst s h)
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hst
  rw [Submodule.Quotient.mk_eq_zero]
  have hmL : ∀ I, (m : Ω) ∈ L.sub I := by
    have := m.2
    simp only [SubSystem.secs, Submodule.mem_iInf, Submodule.restrictScalars_mem] at this
    exact this
  have hst' : ∀ I, algebraMap S Ω s * (m : Ω) ∈ idealMod qq I * L.sub I := by
    intro I
    have h := (Submodule.mem_iInf _).mp (Submodule.mem_comap.mp hst) I
    rw [Submodule.restrictScalars_mem, SubSystem.twist_sub_eq_mul_of_line] at h
    rw [← Algebra.smul_def]
    exact h
  refine Submodule.mem_comap.mpr ((Submodule.mem_iInf _).mpr fun I => ?_)
  rw [Submodule.restrictScalars_mem, SubSystem.twist_sub_eq_mul_of_line]
  obtain ⟨L', hL'⟩ := L.invertible I
  have key : Submodule.span (chartRing S x I) {(m : Ω)} * L' ≤ idealMod qq I := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
    have hmb : (m : Ω) * b ∈ (1 : Submodule (chartRing S x I) Ω) := hL' ▸ Submodule.mul_mem_mul (hmL I) hb
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hmb
    refine mem_idealMod_of_algebraMap_mul_mem hq hle I hsC (by rw [← ha]; exact a.2) ?_
    have h5 : algebraMap S Ω s * (m : Ω) * b ∈ idealMod qq I * L.sub I * L' := by
      exact Submodule.mul_mem_mul (hst' I) hb
    rw [mul_assoc (idealMod qq I), hL', mul_one, mul_assoc] at h5
    exact h5
  have hspan : Submodule.span (chartRing S x I) {(m : Ω)} ≤ idealMod qq I * L.sub I := by
    calc Submodule.span (chartRing S x I) {(m : Ω)}
        = Submodule.span (chartRing S x I) {(m : Ω)} * (L' * L.sub I) := by rw [mul_comm L', hL', mul_one]
      _ = Submodule.span (chartRing S x I) {(m : Ω)} * L' * L.sub I := (mul_assoc _ _ _).symm
      _ ≤ idealMod qq I * L.sub I := mul_le_mul' key le_rfl
  exact hspan (Submodule.mem_span_singleton_self _)
end RestrQuotTorsionFree
end GroundTheory.Heights₂.Heights.Kleiman

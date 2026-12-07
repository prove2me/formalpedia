-- Prove2me | solution 1 for PositivityTheory.Sph.Stab.sup_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:35.721332+00:00
-- url     : https://prove2.me/submissions/e2b0d1f2-c93d-4f81-aed3-657c4f5f2e52

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
import Theorems.hex_3e.hex_b6.Thm_PositivityTheory_Sph_Stab_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
variable {S A : Submodule ℂ V} {U : Set H} {T : H → Module.End ℂ V}
namespace PositivityTheory.Sph
namespace Stab
theorem _root_.solution {s : V} (hs : s ∈ S) (hgen : ∀ φ ∈ S, φ ∈ A ⊔ Submodule.span ℂ {z | ∃ h ∈ U, z = T h s})
    (hline : ∀ φ ∈ S, ∃ (m : ℕ) (k : Fin (m + 1) → H) (w : Fin (m + 1) → ℂ) (c : ℂ),
      (∀ i, k i ∈ U ∧ w i • T (k i) s = s) ∧ ∑ i, w i • T (k i) φ - c • s ∈ A)
    {P P' : Submodule ℂ V} (h : Stab S A U T P) (h' : Stab S A U T P') (hP : P ≠ S) (hP' : P' ≠ S) : P ⊔ P' ≠ S := by
  intro e
  have hs' : s ∈ P ⊔ P' := e ▸ hs
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hs'
  obtain ⟨m, k, w, c, hw, hc⟩ := hline x (h.2.1 hx)
  have hxP : ∑ i, w i • T (k i) x ∈ P := P.sum_mem fun i _ => P.smul_mem _ (h.2.2 _ (hw i).1 x hx)
  have hyP : ∑ i, w i • T (k i) y ∈ P' := P'.sum_mem fun i _ => P'.smul_mem _ (h'.2.2 _ (hw i).1 y hy)
  have hsum : ∑ i, w i • T (k i) x + ∑ i, w i • T (k i) y = ((m + 1 : ℕ) : ℂ) • s := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← smul_add, ← map_add, hxy, (hw _).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have h1 : c • s ∈ P := by
    have := P.sub_mem hxP (h.1 hc)
    rwa [sub_sub_cancel] at this
  have h2 : (((m + 1 : ℕ) : ℂ) - c) • s ∈ P' := by
    have e2 : (((m + 1 : ℕ) : ℂ) - c) • s = ∑ i, w i • T (k i) y + (∑ i, w i • T (k i) x - c • s) := by
      rw [sub_smul, ← hsum]; abel
    rw [e2]
    exact P'.add_mem hyP (h'.1 hc)
  by_cases hc0 : c = 0
  · subst hc0
    refine Stab.not_mem hgen h' hP' ?_
    have := P'.smul_mem (((m + 1 : ℕ) : ℂ))⁻¹ h2
    rwa [sub_zero, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m), one_smul] at this
  · refine Stab.not_mem hgen h hP ?_
    have := P.smul_mem c⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
end Stab
end PositivityTheory.Sph

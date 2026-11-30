-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.ext_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:42.62898+00:00
-- url     : https://prove2.me/submissions/dade0e60-31bb-40f7-954d-87aaf5bbf3f0

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {k : Type*} [Field k] {a j : ℕ} (hj : j ≤ a) (v : Fin j → (Fin a → k))
    (hv : LinearIndependent k v) : ∃ H : GL (Fin a) k, ∀ i (l : Fin j), H.val i (Fin.castLE hj l) = v l i := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span k (Set.range v))
  have hfin : Module.finrank k C = a - j := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 : Module.finrank k (Submodule.span k (Set.range v)) = j := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    have h3 : Module.finrank k (Fin a → k) = a := Module.finrank_fin_fun k
    omega
  obtain ⟨bC, -⟩ : ∃ bC : Module.Basis (Fin (a - j)) k C, True :=
    ⟨Module.finBasisOfFinrankEq k C hfin, trivial⟩
  have hw : LinearIndependent k (C.subtype ∘ bC) :=
    bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  have hdisj : Disjoint (Submodule.span k (Set.range v)) (Submodule.span k (Set.range (C.subtype ∘ bC))) := by
    have hle : Submodule.span k (Set.range (C.subtype ∘ bC)) ≤ C := by
      rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact (bC m).2
    exact hC.disjoint.mono_right hle
  have hvw := hv.sum_type hw hdisj
  obtain ⟨e, he⟩ : ∃ e : Fin a ≃ Fin j ⊕ Fin (a - j),
      e = (finCongr (by omega : a = j + (a - j))).trans finSumFinEquiv.symm := ⟨_, rfl⟩
  have hf := hvw.comp e e.injective
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin a) (Fin a) k, M = Matrix.of fun i m => (Sum.elim v (C.subtype ∘ bC) (e m)) i :=
    ⟨_, rfl⟩
  have hcolM : M.col = Sum.elim v (C.subtype ∘ bC) ∘ e := by
    ext m i
    simp [hM, Matrix.col]
  have hMu : IsUnit M := by
    rw [← linearIndependent_cols_iff_isUnit, hcolM]
    exact hf
  refine ⟨hMu.unit, fun i l => ?_⟩
  have hel : e (Fin.castLE hj l) = Sum.inl l := by
    rw [he, Equiv.trans_apply, Equiv.symm_apply_eq]
    apply Fin.ext
    simp
  show M i (Fin.castLE hj l) = v l i
  rw [hM, Matrix.of_apply, hel]
  rfl
end PositivityTheory.Rg.Ming.NfX

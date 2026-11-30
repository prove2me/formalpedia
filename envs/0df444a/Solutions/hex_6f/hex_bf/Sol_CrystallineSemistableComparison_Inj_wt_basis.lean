-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.wt_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:36:08.217328+00:00
-- url     : https://prove2.me/submissions/0759d7f4-2f72-43f4-96e1-405451845ec7

import Mathlib
import Definitions.hex_97.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ExistsWeightBasisFiltration
import Theorems.hex_e3.hex_cd.Thm_CrystallineSemistableComparison_Inj_exists_weight_basis_filtration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
open Submodule
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (F : ℕ → Set H) (hF : Antitone F) (h0 : F 0 = Set.univ) (N : ℕ) (hN : ∀ x ∈ F N, x = 0) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) K H) (w : Fin m → ℕ),
      ∀ s, b s ∈ F (w s) ∧ ∀ x ∈ F (w s + 1), b.coord s x = 0 := by
  obtain ⟨s, w, hli, hs, hspan⟩ := exists_weight_basis_filtration (K := K) F N (fun j hj x hx => hN x (hF hj hx)) N
  have hli' : LinearIndependent K ((↑) : s → H) := hli
  have htop : ⊤ ≤ span K (Set.range ((↑) : s → H)) := by
    rw [Subtype.range_coe]
    intro x _
    have := hspan 0 (by omega) (h0 ▸ Set.mem_univ x)
    exact span_mono (fun v hv => hv.1) this
  let b0 := Module.Basis.mk hli' htop
  have hb0 : ∀ v, b0 v = (v : H) := fun v => Module.Basis.mk_apply hli' htop v
  have : Finite s := Module.Finite.finite_basis b0
  haveI : Fintype s := Fintype.ofFinite s
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, b0.reindex e, fun t => w (e.symm t), fun t => ⟨?_, ?_⟩⟩
  · rw [Module.Basis.reindex_apply, hb0]
    exact (hs _ (e.symm t).2).1
  · intro x hx
    rw [Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
    have hx' := hspan (w (e.symm t) + 1) (by omega) hx
    have himg : {v | v ∈ s ∧ w (e.symm t) + 1 ≤ w v} = b0 '' {u : s | w (e.symm t) + 1 ≤ w u} := by
      ext v
      constructor
      · rintro ⟨hv, hw⟩
        exact ⟨⟨v, hv⟩, hw, hb0 _⟩
      · rintro ⟨u, hu, rfl⟩
        rw [hb0]
        exact ⟨u.2, hu⟩
    rw [himg, SetLike.mem_coe, Module.Basis.mem_span_image] at hx'
    by_contra hne
    have := hx' (Finsupp.mem_support_iff.mpr hne)
    simp at this
end CrystallineSemistableComparison.Inj

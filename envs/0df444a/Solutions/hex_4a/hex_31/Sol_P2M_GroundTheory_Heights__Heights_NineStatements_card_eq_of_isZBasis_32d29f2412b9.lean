-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_card_eq_of_isZBasis_32d29f2412b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T21:31:14.928825+00:00
-- url     : https://prove2.me/submissions/71d392b0-bc22-405a-a3a5-daec25b36477

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
omit [IsCMField Em]
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution {I : Submodule (𝓞 Em) (Fin N → Em)} {ρ : ℕ} {v : Fin ρ → Fin N → Em}
    (hv : IsNzFamily I ρ v) {m : ℕ} {b : Fin m → Fin N → Em} (hb : IsZBasis I b) :
    m = Module.finrank ℚ Em * ρ := by
  classical
  set ω := NumberField.integralBasis Em
  have hbQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hb.1
  have hvE : LinearIndependent Em v := (LinearIndependent.iff_fractionRing (𝓞 Em) Em).1 hv.2.2.1
  set w : _ × Fin ρ → Fin N → Em := fun p => ω p.1 • v p.2
  have hw : LinearIndependent ℚ w := linearIndependent_smul ω.linearIndependent hvE
  have hspan : Submodule.span ℚ (Set.range b) = Submodule.span ℚ (Set.range w) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hbk : b k ∈ I := (hb.2 _).2 (Submodule.subset_span ⟨k, rfl⟩)
      set T := Submodule.span (𝓞 Em) (Set.range v)
      have hmem : T.toAddSubgroup.relIndex I.toAddSubgroup • b k ∈ T.toAddSubgroup :=
        AddSubgroup.nsmul_relIndex_mem _ hbk
      have hT : ∀ t ∈ T, t ∈ Submodule.span ℚ (Set.range w) := by
        intro t ht
        obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 Em)).1 ht
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [← algebraMap_smul Em (a k) (v k), ← ω.sum_repr (algebraMap (𝓞 Em) Em (a k)),
          Finset.sum_smul]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, k), rfl⟩)
      have hn : (T.toAddSubgroup.relIndex I.toAddSubgroup : ℚ) ≠ 0 := by exact_mod_cast hv.2.2.2
      have := Submodule.smul_mem _ ((T.toAddSubgroup.relIndex I.toAddSubgroup : ℚ)⁻¹) (hT _ hmem)
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul] at this
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      have hpI : w p ∈ I := by
        show ω p.1 • v p.2 ∈ I
        rw [integralBasis_apply, algebraMap_smul]
        exact I.smul_mem _ (hv.2.1 p.2)
      exact Submodule.span_le_restrictScalars ℤ ℚ _ ((hb.2 _).1 hpI)
  have h1 := finrank_span_eq_card hbQ
  have h2 := finrank_span_eq_card hw
  rw [hspan, h2, Fintype.card_prod, Fintype.card_fin, ← Module.finrank_eq_card_basis ω] at h1
  simpa using h1.symm
end GroundTheory.Heights₂.Heights.NineStatements

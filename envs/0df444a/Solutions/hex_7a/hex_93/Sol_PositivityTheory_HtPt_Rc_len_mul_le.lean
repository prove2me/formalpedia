-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.len_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:53:41.818254+00:00
-- url     : https://prove2.me/submissions/375f5e8a-5f39-495f-9c39-6fe0dd661b73

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d4.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcProj
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_6e.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProdIccFin
import Theorems.hex_31.hex_76.Thm_PositivityTheory_HtPt_Rc_gens_of_len
import Theorems.hex_db.hex_48.Thm_ReciprocityTheory_PGsh_Up_prod_le_of_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (hv : v.Integers R) {A B D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup D] [Module R D] (ι : A →ₗ[R] B) (π : B →ₗ[R] D)
    (hπ : Function.Surjective π) (hex : ∀ x, π x = 0 → x ∈ LinearMap.range ι) {a b d : NNReal}
    (ha : HasLen v R A a) (hb : HasLen v R B b) (hd : HasLen v R D d) : a * d ≤ b := by
  obtain ⟨m, α, ⟨e⟩, rfl⟩ := ha
  obtain ⟨n, γ, ⟨e'⟩, rfl⟩ := hd
  obtain ⟨u, hu0, hu⟩ := gens_of_len e
  obtain ⟨w, hw0, hw⟩ := gens_of_len e'
  choose z hz using fun j => hπ (w j)
  have hk : ∀ x, π x = 0 → ∃ r : Fin m → R, x = ∑ i, r i • ι (u i) := by
    intro x hx
    obtain ⟨y, rfl⟩ := hex x hx
    obtain ⟨r, rfl⟩ := hu y
    exact ⟨r, by simp⟩
  have h := prod_le_of_gen hv hb (Fin.append (fun i => ι (u i)) z) ?_ (Fin.append α γ) ?_
  · rw [Fin.prod_univ_add] at h
    simpa using h
  · rw [eq_top_iff]
    intro x _
    obtain ⟨s, hs⟩ := hw (π x)
    obtain ⟨r, hr⟩ := hk (x - ∑ j, s j • z j) (by simp [hz, ← hs])
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Fin.append r s, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← hr, sub_add_cancel]
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine ⟨0, ?_⟩
      simp [← map_smul, hu0]
    · obtain ⟨r, hr⟩ := hk (γ j • z j) (by rw [map_smul, hz, hw0])
      refine ⟨Fin.append r 0, ?_⟩
      rw [Fin.sum_univ_add]
      have hlt : ∀ i : Fin m, Fin.castAdd n i < Fin.natAdd m j := fun i => by
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        have := i.2
        omega
      simp [hlt, hr]
end PositivityTheory.HtPt.Rc

-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.flag_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:56.887406+00:00
-- url     : https://prove2.me/submissions/d24ac9d7-b12f-4e6f-9b92-f8b602149f47

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_c6.hex_de.Thm_PositivityTheory_HtPt_Rb_sum_cut
import Theorems.hex_98.hex_6a.Thm_PositivityTheory_HtPt_Rb_aflatT
import Theorems.hex_8c.hex_55.Thm_PositivityTheory_HtPt_Rb_triang_strong
import Theorems.hex_b6.hex_36.Thm_ReciprocityTheory_PGsh_Up_Tot_hasLen_equiv
import Theorems.hex_44.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Tot_hasLen_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ σ : MulChar F R, IsFund p σ → ∀ (n : ℕ) (b : Module.Basis (Fin n) F N), ∃ d : Fin n → Fin f → R, (∀ (i : Fin n) (s : Fin f), idealD p AA.carrier (flagSub b i) (b i) (σ ^ p ^ (s : ℕ)) = Ideal.span {d i s}) ∧ HasLen v R (AFQuot p AA.carrier) (∏ i, ∏ s, v (algebraMap R C (d i s))) := by
  intro p _ C _ _ _ v R _ _ hv hp F _ _ _ _ f hc N _ _ _ _ AA hst σ hσ n b
  obtain ⟨hfg, ⟨e⟩, hgr, hD⟩ := aflatT p C v R hv hp F f hc N AA hst σ hσ n b
  set L := afLatT p f b σ AA.carrier with hL
  let ρ : Fin f → (Fin n × Fin f → R) →ₗ[R] (Fin n → R) := fun s =>
    LinearMap.funLeft R R fun j => (j, s)
  choose d hd hlen using fun s => triang_strong C v R hv n (L.map (ρ s)) (hfg.map _)
  refine ⟨fun i s => d s i, fun i s => ?_, ?_⟩
  · ext c
    rw [hD, hd]
    constructor
    · rintro ⟨l, hl, -, h2, h3⟩
      exact ⟨ρ s l, Submodule.mem_map_of_mem hl, h2, h3⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, h2, h3⟩
      exact ⟨_, hgr l hl s, fun j hj => if_neg hj, fun j hj => (if_pos rfl).trans (h2 j hj),
        (if_pos rfl).trans h3⟩
  · let θ : (Fin n × Fin f → R) →ₗ[R] ((s : Fin f) → (Fin n → R) ⧸ L.map (ρ s)) :=
      LinearMap.pi fun s => Submodule.mkQ _ ∘ₗ ρ s
    have hsurj : Function.Surjective θ := by
      intro q
      choose u hu using fun s => Submodule.Quotient.mk_surjective _ (q s)
      exact ⟨fun j => u j.2 j.1, funext hu⟩
    have hker : LinearMap.ker θ = L := by
      ext l
      constructor
      · intro h
        rw [← sum_cut l]
        refine L.sum_mem fun s _ => ?_
        obtain ⟨l', hl', e'⟩ : ρ s l ∈ L.map (ρ s) :=
          (Submodule.Quotient.mk_eq_zero _).1 (congrFun (LinearMap.mem_ker.1 h) s)
        have : cut s l = cut s l' := by
          funext ⟨j, t⟩
          by_cases ht : t = s
          · subst ht
            simpa [cut, ρ] using (congrFun e' j).symm
          · simp [cut, ht]
        rw [this]
        exact hgr l' hl' s
      · intro h
        funext s
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem h)
    rw [Finset.prod_comm]
    exact Tot.hasLen_equiv
      (e.trans ((Submodule.quotEquivOfEq _ _ hker).symm.trans (θ.quotKerEquivOfSurjective hsurj)))
      (Tot.hasLen_pi _ _ hlen)
end PositivityTheory.HtPt.Rb

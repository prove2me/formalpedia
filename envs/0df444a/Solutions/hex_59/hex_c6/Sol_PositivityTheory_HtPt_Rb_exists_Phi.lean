-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.exists_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:04:10.882676+00:00
-- url     : https://prove2.me/submissions/ef265115-0935-44d8-af7f-58ea0ccc7391

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_44.hex_a4.Thm_PositivityTheory_HtPt_Rb_Phi_apply
import Theorems.hex_64.hex_d5.Thm_PositivityTheory_HtPt_Rb_addFun_sum
import Theorems.hex_d7.hex_46.Thm_PositivityTheory_HtPt_Rb_mem_pFun
import Theorems.hex_0b.hex_a6.Thm_PositivityTheory_HtPt_Rb_mem_pInt_iff
import Theorems.hex_ed.hex_13.Thm_PositivityTheory_HtPt_Rb_moore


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
theorem _root_.solution (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
    {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C] (hv : v.Integers R)
    (hp : v (p : C) < 1) {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F p] {f : ℕ}
    (hc : Fintype.card F = p ^ f) {N : Type} [AddCommGroup N] [Module F N] {σ : MulChar F R}
    (hσ : IsFund p σ) {n : ℕ} (b : Module.Basis (Fin n) F N) {g : N → C}
    (hg : g ∈ linFun R p N) : ∃ l, g - Phi C p f b σ l ∈ pFun R p N := by
  choose r hr using hg.1
  choose β hβ _ using fun i : Fin n =>
    moore p C v R hv hp F f hc σ hσ (fun a => r (a • b i)) fun a a' => by
      rw [← mem_pInt_iff hv.hom_inj, map_sub, map_sub, hr, hr, hr, add_smul]
      exact hg.2 _ _
  refine ⟨fun j => β j.1 j.2, mem_pFun.2 fun x => ?_⟩
  have h1 := addFun_sum hg.2 Finset.univ fun i => b.repr x i • b i
  rw [b.sum_repr] at h1
  have h2 := (mem_pInt_iff hv.hom_inj p _).2
    (Ideal.sum_mem _ (t := Finset.univ) fun i _ => hβ i (b.repr x i))
  convert Submodule.add_mem _ h1 h2 using 1
  rw [Pi.sub_apply, Phi_apply, Fintype.sum_prod_type, Finset.sum_sub_distrib, map_sub]
  simp only [map_sum, hr]
  ring
end PositivityTheory.HtPt.Rb

-- Prove2me | solution 1 for GlobalTheory.RestrTensIrr.fin_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:43.297873+00:00
-- url     : https://prove2.me/submissions/058b57b0-0ad8-4dd4-a70e-7909f33bbb1c

import Mathlib
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIrreducibleOfCountableDimensionIrreducibleStatement
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_31.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorProductIrreducibleCountableDimen
import Theorems.hex_5b.hex_f7.Thm_GlobalTheory_RestrTensIrr_restr_of
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.RestrTensIrr
open GlobalTheory.SmallThetaModules Formalism.MainNotions.KudlaSiegelWeil
variable {ι : Type} [DecidableEq ι] {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]
namespace GlobalTheory.RestrTensIrr
theorem _root_.solution {s ξ₀ : ∀ i, N i} (h0 : Restr s ξ₀) (S : Finset ι) {i : ι} (hi : i ∈ S)
    (T : Module.End ℂ (RTens s)) (a : Module.End ℂ (N i))
    (hT : ∀ ξ, Restr s ξ → T (pureT s ξ) = pureT s (Function.update ξ i (a (ξ i)))) :
    ∀ x ∈ fin s ξ₀ S, T x ∈ fin s ξ₀ S := by
  have : fin s ξ₀ S ≤ (fin s ξ₀ S).comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rw [hT ξ (restr_of h0 S hξ)]
    refine Submodule.subset_span ⟨_, fun k hk => ?_, rfl⟩
    rw [Function.update_of_ne (show k ≠ i by rintro rfl; exact hk hi)]
    exact hξ k hk
  exact fun x hx => this hx
end GlobalTheory.RestrTensIrr

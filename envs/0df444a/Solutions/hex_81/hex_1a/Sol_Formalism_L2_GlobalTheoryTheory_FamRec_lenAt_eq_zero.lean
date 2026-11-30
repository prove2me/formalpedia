-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.lenAt_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:27.689372+00:00
-- url     : https://prove2.me/submissions/a8d1a3ae-3b9a-44ec-896f-974af4569f18

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
omit [Module K V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (w : slopeLatticeData.FinPl K) (A B : Submodule (𝓞 K) V)
    (h : ∀ y ∈ A, ∃ s : 𝓞 K, s ∉ w.1 ∧ s • y ∈ B) : slopeLatticeData.lenAt w A B = 0 := by
  have := w.2.isPrime
  unfold slopeLatticeData.lenAt
  refine Module.length_eq_zero_iff.2 ((IsLocalizedModule.subsingleton_iff w.1.primeCompl
    (LocalizedModule.mkLinearMap w.1.primeCompl (A ⧸ B.comap A.subtype))).2 ?_)
  intro q
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨s, hs, hsy⟩ := h y.1 y.2
  refine ⟨s, hs, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  show (s • y : A).1 ∈ B
  exact hsy
end Formalism.L2.GlobalTheoryTheory.FamRec

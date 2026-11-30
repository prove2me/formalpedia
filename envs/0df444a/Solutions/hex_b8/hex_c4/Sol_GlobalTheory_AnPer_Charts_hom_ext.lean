-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:22.34167+00:00
-- url     : https://prove2.me/submissions/d6420d3a-3877-458c-9096-38b29de253ac

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
open CategoryTheory GlobalTheory.CatCoh
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
open GlobalTheory.AnPer.Charts
variable {F : Fam I g Λ} (K : Charts F)
variable {K}
attribute [instance] Obj.ring Obj.alg
namespace GlobalTheory.AnPer.Charts
theorem _root_.solution {T T' : K.Obj} {f f' : T ⟶ T'} (h : ∀ c, f.φ c = f'.φ c) (h' : f.deg = f'.deg) : f = f' := by
  obtain ⟨φ, d, le, mem, cl⟩ := f
  obtain ⟨φ', d', le', mem', cl'⟩ := f'
  obtain rfl : φ = φ' := AlgHom.ext h
  obtain rfl : d = d' := h'
  rfl
end GlobalTheory.AnPer.Charts

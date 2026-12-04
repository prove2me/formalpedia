-- Prove2me | solution 1 for GlobalTheory.JetTieCompare.transition_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:38.214528+00:00
-- url     : https://prove2.me/submissions/b12dea00-82a9-4231-9b97-618cda28eb84

import Mathlib
import Definitions.hex_41.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetEntries
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Theorems.hex_b6.hex_6e.Thm_GlobalTheory_JetTieCompare_mem_int_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.JetTieCompare
open GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetEntries (IsRBasis)
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.JetTieCompare
theorem _root_.solution (D : D7) (ρ : D.host.E → ℂ_[p]) {N : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {g h : Matrix (Fin N) (Fin N) ℂ_[p]} (hg : IsRBasis D ρ L g) (hh : IsRBasis D ρ L h) (a b : Fin N) :
    ‖(h⁻¹ * g) a b‖ ≤ 1 := by
  have h1 : (fun k => g k b) ∈ Submodule.span 𝓞_ℂ_[p] (Set.range fun a : Fin N => fun k => h k a) := by
    rw [hh.2, ← hg.2]
    exact Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
  have h2 : (fun k => g k b) = h.mulVec fun a => (c a : ℂ_[p]) := by
    rw [← hc]
    funext k
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h3 : (h⁻¹ * g) a b = (h⁻¹.mulVec fun k => g k b) a := rfl
  rw [h3, h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hh.1), Matrix.one_mulVec]
  exact (mem_int_iff _).1 (c a).2
end GlobalTheory.JetTieCompare

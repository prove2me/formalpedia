-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_rrDef_of_244669549706
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:37:51.795306+00:00
-- url     : https://prove2.me/submissions/fb55df78-cf65-4983-bf7d-483e67f6db82

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Theorems.hex_9b.hex_48.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_of_local_752b601e4654


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (Λ : Submodule (𝓞 D.what₂.LL) S.RR.V)
    (h : ∀ w y, S.jEE y ∈ S.RRset (D.what₂.muAt w) ↔ y ∈ Λ) (hL : S.RR.L = Λ) : S.RRDef := by
  intro x
  have hs : ∀ w, Submodule.span (𝓞 D.what₂.LL) {y | S.jEE y ∈ S.RRset (D.what₂.muAt w)} = Λ := fun w => by
    have : {y | S.jEE y ∈ S.RRset (D.what₂.muAt w)} = (Λ : Set S.RR.V) := Set.ext fun y => h w y
    rw [this, Submodule.span_eq]
  rw [hL]
  constructor
  · intro hx w
    exact ⟨1, fun h1 => (D.plEq w).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by
      rw [one_smul, hs]; exact hx⟩
  · intro hx
    refine mem_of_local Λ x fun P hP => ?_
    have hne : P ≠ ⊥ := fun hb => RingOfIntegers.not_isField D.what₂.LL
      (Ring.isField_iff_maximal_bot.mpr (hb ▸ hP))
    obtain ⟨d, hd, hdx⟩ := hx (D.plEq.symm ⟨P, hP.isPrime, hne⟩)
    rw [hs] at hdx
    rw [Equiv.apply_symm_apply] at hd
    exact ⟨d, hd, hdx⟩
end Formalism.BasicNotions.Examples₂.NZ

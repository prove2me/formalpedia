-- Prove2me | solution 1 for GlobalTheory.ParahoricConjBlocks.mem_val_map_conj_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:06.367543+00:00
-- url     : https://prove2.me/submissions/86c41afb-a753-4db1-9566-a845efc4671a

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ParahoricConjBlocks
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (K : Subgroup (GL n k)) (t : GL n k)
    (y : Matrix n n k) :
    y ∈ Units.val '' ((K.map (MulAut.conj t).toMonoidHom ⊓ K : Subgroup (GL n k)) : Set (GL n k)) ↔
      y ∈ Units.val '' (K : Set (GL n k)) ∧
        (t⁻¹ : GL n k).val * y * t.val ∈ Units.val '' (K : Set (GL n k)) := by
  constructor
  · rintro ⟨g, ⟨hg1, hg2⟩, rfl⟩
    replace hg1 : g ∈ K.map (MulAut.conj t).toMonoidHom := hg1
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hg1
    exact ⟨⟨g, hg2, rfl⟩, ⟨_, hg1, by simp⟩⟩
  · rintro ⟨⟨g, hg, rfl⟩, ⟨h, hh, e⟩⟩
    refine ⟨g, ⟨?_, hg⟩, rfl⟩
    show g ∈ K.map (MulAut.conj t).toMonoidHom
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    have : t⁻¹ * g * t = h := Units.ext (by simp [e])
    rwa [this]
end GlobalTheory.ParahoricConjBlocks

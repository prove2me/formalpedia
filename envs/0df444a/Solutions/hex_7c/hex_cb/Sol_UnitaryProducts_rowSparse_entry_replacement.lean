-- Prove2me | solution 1 for UnitaryProducts.rowSparse_entry_replacement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:20.737027+00:00
-- url     : https://prove2.me/submissions/d12699e9-1e6e-4104-aa85-4b98a651e17c

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
public import Definitions.hex_4a.hex_84.Def_UnitaryProducts_Approximation_EntryError

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A B : 𝕄} {s : ℕ}
    (hs : RowSparse s A) (hz : ∀ i j, A i j = 0 → B i j = 0) :
    RowSparse s B ∧ RowSparse s (A - B) := by
  classical
  have key : ∀ C : 𝕄, (∀ i j, A i j = 0 → C i j = 0) → RowSparse s C := fun C hC i ↦
    (Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj h ↦ hj (hC i j h))).trans (hs i)
  exact ⟨key B hz, key _ fun i j h ↦ by rw [Matrix.sub_apply, h, hz i j h, sub_self]⟩
end UnitaryProducts

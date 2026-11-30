-- Prove2me | solution 1 for PolyaBridge.SpectralMinmax.minmax_eq_reciprocal_of_eigenfamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:46.456968+00:00
-- url     : https://prove2.me/submissions/767bf9a2-9749-4ad9-af39-17c8e3794cd2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_26.hex_66.Thm_PolyaBridge_SpectralMinmax_minmax_lower_of_eigenfamily
public import Theorems.hex_ca.hex_db.Thm_PolyaBridge_SpectralMinmax_minmax_upper_of_eigenfamily

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.SpectralMinmax
theorem _root_.solution (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (hSym : ∀ u v, B u v = B v u)
    {j : ℕ} (hj : 0 < j)
    (f : CompactSpectral.PositiveEigenFamily (CoerciveForm.formInverse J B hB) j) :
    CoreMinmax.formMinmaxOn B J ⊤ j = ENNReal.ofReal (1 / f.values (j - 1)) :=
  le_antisymm (minmax_upper_of_eigenfamily J B hB hj f)
    (minmax_lower_of_eigenfamily J hJ B hB hSym hj f)
end PolyaBridge.SpectralMinmax

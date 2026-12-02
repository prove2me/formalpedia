-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqDer.pderiv_upG_ne
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:17:24.254444+00:00
-- url     : https://prove2.me/submissions/d68f3e9d-3dc3-4441-9587-81ea67ab8b16

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_CharacterGerms_Interface
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Derivative

set_option autoImplicit false
noncomputable section
open Formalism.L2.FormalSeriesBounds
variable {C : Type} [Field C] {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem solution (g g' : Fin 2) (h : g' ≠ g) (k : I g) (F : MvPowerSeries (I g') C) :
    MvPowerSeries.pderiv C (⟨g, k⟩ : WV I) (upG g' F) = 0 := by
  classical
  have hne : (⟨g, k⟩ : WV I) ∉ Set.range (fun x : I g' => (⟨g', x⟩ : WV I)) := by
    rintro ⟨x, hx⟩
    exact h (congrArg Sigma.fst hx)
  change MvPowerSeries.pderiv C (⟨g, k⟩ : WV I)
    (MvPowerSeries.subst (MvPowerSeries.X ∘ (fun x : I g' => (⟨g', x⟩ : WV I))) F) = 0
  rw [← MvPowerSeries.rename_eq_subst]
  ext μ
  rw [MvPowerSeries.coeff_pderiv, map_zero]
  have hc : MvPowerSeries.coeff (μ + Finsupp.single (⟨g, k⟩ : WV I) 1)
      (MvPowerSeries.rename (fun x : I g' => (⟨g', x⟩ : WV I)) F) = 0 := by
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨ν, hν⟩
    have hn := Finsupp.mapDomain_of_notMem_range ν (⟨g, k⟩ : WV I) hne
    rw [hν] at hn
    exact Nat.succ_ne_zero _ (by simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using hn)
  rw [hc, zero_mul]

#check solution
#print axioms solution

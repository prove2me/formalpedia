-- Prove2me | solution 1 for GlobalTheory.NL.ExtLattice.X_pow_dvd_entry_of_fintype
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:15.231604+00:00
-- url     : https://prove2.me/submissions/13571884-c7f0-42c7-aa56-e42daf69d135

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonOfWachBasis
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_6f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachModuleOfXPowSmulFrobeniusGamma
import Theorems.hex_b2.hex_18.Thm_GlobalTheory_NL_WachMat_X_pow_dvd_entry
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1600000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ExtLattice
set_option maxHeartbeats 1600000
theorem solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l)
    (s : ℕ) (LL : FinExt l) (h : Good K s LL) {ι : Type} [Fintype ι] [DecidableEq ι] (a m m' : ℕ)
    (B G G₁ Pm P₁ P₁' : Matrix ι ι (AA K LL))
    (hG : ∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : AA K LL)})
    (hG₁ : ∀ i j, (G₁ - 1) i j ∈ Ideal.span {(letπ : AA K LL)})
    (hγ : ((HW l).W K s LL h).X ^ a • (G * B.map (((HW l).W K s LL h).γA ((HW l).W K s LL h).gam)) =
      (((HW l).W K s LL h).γA ((HW l).W K s LL h).gam ((HW l).W K s LL h).X ^ a) • (B * G₁))
    (hP : P₁ * P₁' = (((HW l).W K s LL h).Q ^ m') • (1 : Matrix ι ι (AA K LL)))
    (hφ : Pm * B.map ((HW l).W K s LL h).φA = (((HW l).W K s LL h).Q ^ m) • (B * P₁)) :
    ∀ i j, ((HW l).W K s LL h).X ^ a ∣ B i j := by
  set e := Fintype.equivFin ι
  set f := Matrix.reindexAlgEquiv (AA K LL) (AA K LL) e
  have hf : ∀ (Z : Matrix ι ι (AA K LL)) i j, f Z i j = Z (e.symm i) (e.symm j) := fun Z i j => rfl
  have hmap : ∀ (g : AA K LL → AA K LL) (Z : Matrix ι ι (AA K LL)), (f Z).map g = f (Z.map g) :=
    fun g Z => rfl
  have key := GlobalTheory.NL.WachMat.X_pow_dvd_entry D HW l K s LL h (Fintype.card ι) a m m'
    (f B) (f G) (f G₁) (f Pm) (f P₁) (f P₁') ?_ ?_ ?_ ?_ ?_
  · intro i j
    have := key (e i) (e j)
    rwa [hf, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · intro i j
    rw [← map_one f, ← map_sub, hf]
    exact hG _ _
  · intro i j
    rw [← map_one f, ← map_sub, hf]
    exact hG₁ _ _
  · rw [hmap, ← map_mul, ← map_smul, hγ, map_smul, map_mul]
  · rw [← map_mul, hP, map_smul, map_one]
  · rw [hmap, ← map_mul, hφ, map_smul, map_mul]

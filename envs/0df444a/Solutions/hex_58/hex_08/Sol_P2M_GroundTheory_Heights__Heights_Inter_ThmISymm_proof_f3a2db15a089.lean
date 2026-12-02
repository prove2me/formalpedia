-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_proof_f3a2db15a089
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:50:25.217149+00:00
-- url     : https://prove2.me/submissions/c78045dd-e4bb-41ba-94ef-2910b49dc0d4

import Mathlib
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_3d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsWellDefined
import Definitions.hex_ac.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ThmIExistsFamily
import Definitions.hex_80.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChoice
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_6a.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmISymm
import Theorems.hex_0d.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_lastFix_396ad53668d1
import Theorems.hex_f4.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_swap_last_390af0da09e6
import Theorems.hex_9c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_snoc_comp_swap_d689c6061328
import Theorems.hex_f5.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmISymm_snoc_snoc_comp_swap_2783ae7a74db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
namespace ThmISymm
theorem _root_.solution (hSwap : Swap.Statement) (hRS : RPositionAdd.Statement) (hFC : FibreCompStatement)
    (hEU : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.ExistsUniqueStatement (ZMod p) ι)
    (hSy : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.SymmStatement (ZMod p) ι)
    (hGN : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.GeoNumStatement ι) :
    ThmISymm.Statement := by
  intro K _ ι _ I hR
  suffices h : ∀ n P, IsArithVar P n → ∀ L : Fin n → HermLine ι, (∀ j, IsSmoothHerm (L j)) →
      ∀ σ : Equiv.Perm (Fin n), I P n (L ∘ σ) = I P n L from
    fun P n L σ hP hL => h n P hP L hL σ
  intro n
  induction n with
  | zero =>
    intro P _ L _ σ
    congr 1
    funext j
    exact j.elim0
  | succ n ih =>
    cases n with
    | zero =>
      intro P _ L _ σ
      congr 1
      funext j
      exact congrArg L (Fin.ext (by have := (σ j).isLt; have := j.isLt; omega))
    | succ m =>
      intro P hP
      suffices hc : ∀ σ ∈ Submonoid.closure
          (Set.range fun i : Fin (m + 1) => Equiv.swap i.castSucc i.succ),
          ∀ L : Fin (m + 1 + 1) → HermLine ι, (∀ j, IsSmoothHerm (L j)) →
            I P (m + 1 + 1) (L ∘ σ) = I P (m + 1 + 1) L by
        intro L hL σ
        refine hc σ ?_ L hL
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      intro σ hσ
      induction hσ using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro L hL
        refine Fin.lastCases ?_ (fun i => ?_) i
        · have hdec : L = Fin.snoc (Fin.snoc (Fin.init (Fin.init L)) (Fin.init L (Fin.last m)))
              (L (Fin.last (m + 1))) := by simp [Fin.snoc_init_self]
          have hs : ∀ j, IsSmoothHerm (Fin.init (Fin.init L) j) := fun j => hL _
          dsimp only
          rw [Fin.succ_last, hdec, ThmISymm.snoc_snoc_comp_swap]
          exact (ThmISymm.swap_last I hR hRS hSwap hP hs (hL _) (hL _)).symm
        · have hdec : L = Fin.snoc (Fin.init L) (L (Fin.last (m + 1))) := by simp [Fin.snoc_init_self]
          have hs : ∀ j, IsSmoothHerm (Fin.init L j) := fun j => hL _
          dsimp only
          rw [Fin.succ_castSucc, hdec, ThmISymm.snoc_comp_swap]
          exact ThmISymm.lastFix I (fun p _ => hEU p K ι) (fun p _ => hSy p K ι) (hGN K ι) hFC hR hP ih
            (Fin.init L) hs _ (hL _) _
      | one =>
        intro L _
        rfl
      | mul x y _ _ hx hy =>
        intro L hL
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hy (L ∘ x) (fun j => hL (x j)), hx L hL]
end ThmISymm
end GroundTheory.Heights₂.Heights.Inter

-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinLeviPf.SA.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:00:21.281292+00:00
-- url     : https://prove2.me/submissions/7db88f3d-23da-4cf3-bd8c-a15ed4df9325

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open scoped TensorProduct
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinLeviPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
variable {G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)}
namespace Formalism.L2.SG.Pf.FinLeviPf
namespace SA
theorem _root_.solution (h : SA (u := u) G G')
    (hu : Formalism.UG.cT (sigA X.B.I) G' * X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) * G' =
      X.B.I.J.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))) : SA (u := u) G' G := by
  have hc1 : ∀ b, (G - 1) *ᵥ eA X b ∈ SpL (eA X) b.1 := h.c1
  have hmono : ∀ {m m' : ℕ}, m ≤ m' → SpL (eA X) m ≤ SpL (eA X) m' := by
    intro m m' hm
    unfold SpL
    exact Submodule.span_mono (Set.image_mono fun c hc => lt_of_lt_of_le hc hm)
  have hemem : ∀ (c : Fin D.R.rS) (m : ℕ), c.1 < m → eA X c ∈ SpL (eA X) m := by
    intro c m hc
    unfold SpL
    exact Submodule.subset_span ⟨c, hc, rfl⟩
  have hGe : ∀ c : Fin D.R.rS, G' *ᵥ eA X c = eA X c + (G' - 1) *ᵥ eA X c := by
    intro c
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have key : ∀ k : ℕ, ∀ b : Fin D.R.rS, b.1 < k → (G' - 1) *ᵥ eA X b ∈ SpL (eA X) b.1 := by
    intro k
    induction k with
    | zero => intro b hb; exact absurd hb (Nat.not_lt_zero _)
    | succ k ih =>
      intro b hb
      have e1 : (G' - 1) *ᵥ eA X b = -(G' *ᵥ ((G - 1) *ᵥ eA X b)) := by
        rw [Matrix.mulVec_mulVec, mul_sub, h.inv1, mul_one, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
        abel
      rw [e1]
      refine Submodule.neg_mem _ ?_
      have hle : SpL (eA X) b.1 ≤ (SpL (eA X) b.1).comap (Matrix.mulVecLin G') := by
        conv_lhs => unfold SpL
        rw [Submodule.span_le]
        rintro _ ⟨c, hc, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
        have hc' : c.1 < b.1 := hc
        rw [hGe c]
        exact Submodule.add_mem _ (hemem c b.1 hc')
          (hmono (le_of_lt hc') (ih c (lt_of_lt_of_le hc' (Nat.lt_succ_iff.mp hb))))
      have h3 := hle (hc1 b)
      rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h3
  refine ⟨hu, h.inv2, h.inv1, fun a => key _ a (Nat.lt_succ_self _), ?_⟩
  have e1 : (G' - 1) *ᵥ zA X u = -(G' *ᵥ ((G - 1) *ᵥ zA X u)) := by
    rw [Matrix.mulVec_mulVec, mul_sub, h.inv1, mul_one, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [e1]
  refine Submodule.neg_mem _ ?_
  have hle : SpL (eA X) D.R.rS ≤ (SpL (eA X) D.R.rS).comap (Matrix.mulVecLin G') := by
    conv_lhs => unfold SpL
    rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hGe c]
    exact Submodule.add_mem _ (hemem c _ c.2) (hmono (le_of_lt c.2) (key _ c (Nat.lt_succ_self _)))
  have h3 := hle h.c2
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h3
end SA
end Formalism.L2.SG.Pf.FinLeviPf

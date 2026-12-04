-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.q_pow_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:13:17.660461+00:00
-- url     : https://prove2.me/submissions/14f34a01-8422-4a70-8c6d-05203e55402e

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {E V : Type} [Field E] [NumberField E] [StarRing E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (δ : V ≃ₗ[E] V) (W : Submodule E V) (hW : W.map (δ : V →ₗ[E] V) = W)
    (hX : (⊥ : Submodule E V).map (δ : V →ₗ[E] V) = ⊥) (m : ℕ) (hδm : ∀ v, (δ ^ m) v = v) :
    qEquiv δ W ⊥ hW hX ^ m = 1 := by
  have key : ∀ k : ℕ, ∀ w : W, ∃ w' : W, (w' : V) = (δ ^ k) (w : V) ∧
      (qEquiv δ W ⊥ hW hX ^ k) (Submodule.Quotient.mk w) = Submodule.Quotient.mk w' := by
    intro k
    induction k with
    | zero => intro w; exact ⟨w, by rw [pow_zero]; rfl, by rw [pow_zero]; rfl⟩
    | succ k ih =>
      intro w
      obtain ⟨w', h1, h2⟩ := ih (δ.ofSubmodules W W hW w)
      refine ⟨w', ?_, ?_⟩
      · rw [h1, pow_succ]
        rfl
      · rw [pow_succ]
        change (qEquiv δ W ⊥ hW hX ^ k) (qEquiv δ W ⊥ hW hX (Submodule.Quotient.mk w)) = _
        rw [← h2]
        rfl
  ext q
  refine Submodule.Quotient.induction_on _ q fun w => ?_
  obtain ⟨w', h1, h2⟩ := key m w
  rw [h2]
  have e : w' = w := Subtype.ext (by rw [h1, hδm])
  rw [e]
  rfl
end Formalism.L2.SG.PoincareInHH.Cut.GU

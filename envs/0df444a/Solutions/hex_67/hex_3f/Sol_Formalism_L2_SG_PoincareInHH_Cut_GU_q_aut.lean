-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.q_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:19:48.469069+00:00
-- url     : https://prove2.me/submissions/79414326-8596-4079-891f-386dd91dbca2

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob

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
    (hX : (⊥ : Submodule E V).map (δ : V →ₗ[E] V) = ⊥) (Λ : Submodule (𝓞 E) V) (hδΛ : ∀ v, δ v ∈ Λ ↔ v ∈ Λ) :
    qEquiv δ W ⊥ hW hX ∈ Formalism.L2.Col.autLat (qLat Λ W ⊥) := by
  unfold qEquiv qLat
  show Formalism.HermitianLatticesTheory.gmap _ _ = _
  unfold Formalism.HermitianLatticesTheory.gmap
  apply le_antisymm
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hq
    refine ⟨δ.ofSubmodules W W hW w, ?_, rfl⟩
    show δ (w : V) ∈ Λ
    exact (hδΛ (w : V)).2 hw
  · rintro _ ⟨w, hw, rfl⟩
    have e1 : δ (((δ.ofSubmodules W W hW).symm w : W) : V) = (w : V) :=
      congrArg Subtype.val ((δ.ofSubmodules W W hW).apply_symm_apply w)
    refine ⟨Submodule.Quotient.mk ((δ.ofSubmodules W W hW).symm w),
      ⟨(δ.ofSubmodules W W hW).symm w, ?_, rfl⟩, ?_⟩
    · show (((δ.ofSubmodules W W hW).symm w : W) : V) ∈ Λ
      rw [← hδΛ, e1]
      exact hw
    · show Submodule.Quotient.mk ((δ.ofSubmodules W W hW) ((δ.ofSubmodules W W hW).symm w)) =
        Submodule.Quotient.mk w
      rw [LinearEquiv.apply_symm_apply]
end Formalism.L2.SG.PoincareInHH.Cut.GU

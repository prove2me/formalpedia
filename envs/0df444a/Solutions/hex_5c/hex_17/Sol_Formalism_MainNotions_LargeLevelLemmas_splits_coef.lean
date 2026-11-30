-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.splits_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:48:47.593912+00:00
-- url     : https://prove2.me/submissions/ad2104a8-cb68-4772-9be0-9cafb242f4e3

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7}
namespace Formalism.MainNotions.LargeLevelLemmas
theorem _root_.solution {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)}
    {hw : w ∈ placesOver D.host.E (D.nd.l i)} (C : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw) :
    Splits (Qp := ℚ_[D.nd.l i]) (K := Br.Kw D.nbr i w hw) ↥C.LL.1 := by
  refine ⟨C.LL.2, ?_⟩
  have hmem : ∀ (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Om (D.nd.l i)) (x : Br.Kw D.nbr i w hw),
      τ x ∈ C.LL.1 := fun τ x => C.le ((D.nbr i w hw).LL_split τ x)
  let e : (Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥C.LL.1) ≃
      (Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Om (D.nd.l i)) :=
    { toFun := fun f => C.LL.1.val.comp f
      invFun := fun τ => τ.codRestrict C.LL.1.toSubalgebra (hmem τ)
      left_inv := fun f => by ext x; rfl
      right_inv := fun τ => by ext x; rfl }
  rw [Fintype.card_congr e]
  exact AlgHom.card _ _ _
end Formalism.MainNotions.LargeLevelLemmas

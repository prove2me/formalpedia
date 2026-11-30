-- Prove2me | solution 1 for Formalism.L2.Herm.ClassTie.card_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:57:13.415288+00:00
-- url     : https://prove2.me/submissions/98b2e433-650b-4d2c-bfd2-8273ba8ca0e2

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Herm
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Herm
namespace ClassTie
theorem _root_.solution {hc : CMData F E} {S : HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Af F))} {cls : Type} {stab : cls → Type}
    [∀ c, Group (stab c)] {lat : cls → Submodule (𝓞 E) S.V} (X : ClassTie hc S Lb U stab lat) (c : cls) :
    Nat.card (stab c) = Nat.card {γ : UF hc S // bc (inclE (F := F) (Af F)) (γ : GL (Fin S.rank) E) ∈
      U.map (MulAut.conj (X.y c : GL (Fin S.rank) (E ⊗[F] Af F))).toMonoidHom} := by
  rw [Nat.card_congr (MonoidHom.ofInjective (X.stabI_inj c)).toEquiv]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun γ => X.stabI_range c γ))
end ClassTie
end Formalism.L2.Herm

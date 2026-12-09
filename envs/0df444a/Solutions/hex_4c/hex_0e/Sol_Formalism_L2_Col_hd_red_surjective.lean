-- Prove2me | solution 1 for Formalism.L2.Col.hd_red_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:13.015562+00:00
-- url     : https://prove2.me/submissions/f1319c35-753a-46bb-8fed-cc1a2051429d

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Theorems.hex_04.hex_fc.Thm_Formalism_L2_Col_hd_fam_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ST : Finset (Pl E)} {π : 𝓞 E} {T : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) : Function.Surjective (hd_red ST) := by
  rintro ⟨c, c'⟩
  choose x hx using fun P : ST => Submodule.mkQ_surjective P.1.asIdeal (c P)
  choose x' hx' using fun P : ST => Submodule.mkQ_surjective (conjPrime₂ P.1).asIdeal (c' P)
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal (hd_fam_coprime hc) (Sum.elim x x')
  refine ⟨r, Prod.ext (funext fun P => ?_) (funext fun P => ?_)⟩
  · show Submodule.mkQ P.1.asIdeal r = c P
    rw [← hx P]
    exact (Submodule.Quotient.eq _).2 (hr (Sum.inl P))
  · show Submodule.mkQ (conjPrime₂ P.1).asIdeal r = c' P
    rw [← hx' P]
    exact (Submodule.Quotient.eq _).2 (hr (Sum.inr P))
end Formalism.L2.Col

-- Prove2me | solution 1 for GlobalTheory.CxCoh.VertQ.vertical_h0_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:21:10.479134+00:00
-- url     : https://prove2.me/submissions/923953b4-d4e4-4bd1-bd56-af7f8b2f4ee0

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_07.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniverses
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CxCoh_VertQ_components_of_D0_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertQ
universe a b
variable {C : Type a} [Category.{0} C] {C' : Type b} [Category.{0} C']
namespace GlobalTheory.CxCoh.VertQ
theorem _root_.solution {K : Cx C} {K' : Cx C'} (m : CxMap K K') (hq : m.QAll) :
    Function.Injective m.vert.h0 := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨g, hg⟩ h
  have hg' := components_of_D0_eq_zero _ g (AddMonoidHom.mem_ker.1 hg)
  apply Subtype.ext
  funext T
  have hT : m.a0 T (g T) = 0 := congrFun (congrArg Subtype.val h) T
  exact (hq T).inj0 _ (hg'.2 T) hT
end GlobalTheory.CxCoh.VertQ

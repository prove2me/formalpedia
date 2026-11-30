-- Prove2me | solution 1 for GlobalTheory.CxCoh.VertQ.vertical_h0_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:12.633884+00:00
-- url     : https://prove2.me/submissions/f7a95201-3272-4b05-8f5f-aaa5b2d93bc8

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_07.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniverses
import Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CxCoh_VertQ_components_of_D0_eq_zero
import Theorems.hex_c4.hex_9a.Thm_GlobalTheory_CxCoh_VertQ_D0_eq_zero_of_compat_of_d0_eq_zero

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
    Function.Surjective m.vert.h0 := by
  rintro ⟨y, hy⟩
  have hy' := components_of_D0_eq_zero K' y (AddMonoidHom.mem_ker.1 hy)
  choose x hx0 hxa using fun T => (hq T).surj0 (y T) (hy'.2 T)
  refine ⟨⟨x, AddMonoidHom.mem_ker.2 (D0_eq_zero_of_compat_of_d0_eq_zero (K.res m.G) x (fun T T' φ => ?_) hx0)⟩, Subtype.ext (funext hxa)⟩
  show x T' - K.M0.map (m.G.map φ) (x T) = 0
  apply (hq T').inj0
  · rw [map_sub, hx0 T', K.diffZero_natural, hx0 T, map_zero, sub_zero]
  · rw [map_sub, hxa T', m.compDegreeZero_natural, hxa T]
    exact hy'.1 T T' φ
end GlobalTheory.CxCoh.VertQ

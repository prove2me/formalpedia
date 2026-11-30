-- Prove2me | solution 1 for UpperTheory.GalC.Alg.qK_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:03.147328+00:00
-- url     : https://prove2.me/submissions/224b5e21-ee69-430e-8a10-d42823705dc9

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_18.hex_ff.Thm_UpperTheory_GalC_Alg_qK_act
import Theorems.hex_d1.hex_55.Thm_UpperTheory_GalC_Alg_mem_eig
import Theorems.hex_20.hex_81.Thm_UpperTheory_GalC_Alg_exists_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution {x : X} (hx : x ∉ S) {v : FractionRing O ⊗[O] M} (hv : v ∈ heckeEig T act x) : qK T act S v = 0 := by
  obtain ⟨f, h0, h1⟩ := exists_sep T hs x
  have z : resT T S f = 0 := Subtype.ext (funext fun y => h1 y.1 fun e => hx (e ▸ y.2))
  have := qK_act T act S f v
  rw [z, map_zero, LinearMap.baseChange_zero, LinearMap.zero_apply, (mem_eig T act).1 hv f, map_smul] at this
  exact (smul_eq_zero.1 this.symm).resolve_left ((map_ne_zero_iff _ (IsFractionRing.injective O _)).2 h0)
end UpperTheory.GalC.Alg

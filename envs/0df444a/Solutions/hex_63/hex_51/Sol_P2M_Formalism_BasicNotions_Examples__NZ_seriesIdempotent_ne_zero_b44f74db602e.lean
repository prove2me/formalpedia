-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_seriesIdempotent_ne_zero_b44f74db602e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:56:24.256451+00:00
-- url     : https://prove2.me/submissions/ba345a58-09b1-48e1-921b-a08003dc0b63

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Theorems.hex_e7.hex_2b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_monicOf_injective_4015bdca9fef
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
import Theorems.hex_c9.hex_e0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eSum_ne_zero_b19627b390a7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Polynomial Formalism.CyclotomicNorms NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R}
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {what₂ : Rows.Data R} (N : NData R H what₂)
variable {K : Type} [Field K]
variable (es : ∀ k, (ZMod (H.g k))[X] → MonoidAlgebra K (GL (Fin R.r) (ZMod (H.g k))))
  (hidem : ∀ k f, es k f * es k f = es k f) (hcen : ∀ k f a, es k f * a = a * es k f)
  (horth : ∀ k f f', f ≠ f' → es k f * es k f' = 0)
include hidem horth
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (f : ∀ k, N.PlG k → (ZMod (H.g k))[X]) (hf : GoodT N f) (hne : ∀ k v, es k (f k v) ≠ 0) :
    e0F N es ≠ 0 := by
  have e : (fun k v => monicOf (fun i : Fin R.r => (f k v).coeff i)) = f := by
    funext k v
    exact Formalism.CyclotomicNorms.Sqf.monicOf_coeffs _ ((hf k).1.1 v).1 ((hf k).1.1 v).2.1
  unfold e0F
  apply eSum_ne_zero (I := Ix N) (G := fun kv => GL (Fin R.r) (ZMod (H.g kv.1)))
    (L := fun kv => Fin R.r → ZMod (H.g kv.1)) (E := fun kv a => es kv.1 (monicOf a))
    (S := fun a => GoodT N fun k v => monicOf (a ⟨k, v⟩)) (b := fun kv : Ix N => fun i : Fin R.r => (f kv.1 kv.2).coeff i)
  · intro i l
    exact hidem i.1 (monicOf l)
  · intro i x y hxy
    exact horth i.1 _ _ (fun h => hxy (monicOf_injective h))
  · show GoodT N fun k v => monicOf (fun i : Fin R.r => (f k v).coeff i)
    rw [e]
    exact hf
  · intro kv
    show es kv.1 (monicOf fun i : Fin R.r => (f kv.1 kv.2).coeff i) ≠ 0
    rw [Formalism.CyclotomicNorms.Sqf.monicOf_coeffs _ ((hf kv.1).1.1 kv.2).1 ((hf kv.1).1.1 kv.2).2.1]
    exact hne kv.1 kv.2
end Formalism.BasicNotions.Examples₂.NZ

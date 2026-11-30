-- Prove2me | solution 1 for GlobalTheory.ZH.DivCrd.div_iff_mem_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:22.941655+00:00
-- url     : https://prove2.me/submissions/71413079-a171-405a-b44f-1c5162fffcf3

import Mathlib
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_d2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DivIffMemNonzeroLocus
import Theorems.hex_8a.hex_7a.Thm_GlobalTheory_ZH_DivCrd_div_of_mem
import Theorems.hex_5f.hex_ae.Thm_GlobalTheory_ZH_DivCrd_crd_eq_val_mul
import Theorems.hex_65.hex_ee.Thm_GlobalTheory_ZH_DivCrd_mem_of_div_pt
import Theorems.hex_2d.hex_e5.Thm_GlobalTheory_ZH_DivCrd_mem_of_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DivCrd
open GlobalTheory.Points CrdCalc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {N : RatModel o Ω} {X : Scheme.{0}} {a : N.Z ⟶ X}
  {H : LB X} {J : Type} {s : J → H.Sec} {t : J → Ω}
namespace GlobalTheory.ZH.DivCrd
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (N : RatModel o Ω) (X : Scheme.{0}) (a : N.Z ⟶ X) (H : LB X) (J : Type) (s : J → H.Sec) (t : J → Ω), H.IsLB → ⨆ j, nonzeroLocus (s j) = ⊤ → Crd H s (N.pt ≫ a) t → (∀ (i : J) (z : N.Z), N.Div t i z ↔ a z ∈ nonzeroLocus (s i)) ∧ ∀ (K : Type) [Field K] (x : Sp K ⟶ N.Z) (v : J → K) (k : J), Crd H s (x ≫ a) v → N.Div t k (x (IsLocalRing.closedPoint K)) → v k ≠ 0 ∧ ∀ j, v j = N.val x (t j / t k) * v k :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hH hs ht =>
    ⟨fun _ _ => ⟨mem_of_div hH hs ht, div_of_mem hH ht⟩,
      fun _ _ x _ _ hv hk => crd_eq_val_mul hH ht hv (mem_of_div_pt hH hs ht x hk)⟩
end GlobalTheory.ZH.DivCrd

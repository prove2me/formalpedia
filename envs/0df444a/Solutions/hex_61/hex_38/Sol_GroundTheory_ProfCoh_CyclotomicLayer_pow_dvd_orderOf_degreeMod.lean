-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.pow_dvd_orderOf_degreeMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:59.357495+00:00
-- url     : https://prove2.me/submissions/05698eb8-76e5-4e1c-8da8-fb9328aca229

import Mathlib
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
import Theorems.hex_61.hex_a4.Thm_GroundTheory_ProfCoh_CyclotomicLayer_pow_dvd_addOrderOf_toZModPow
import Theorems.hex_dc.hex_ad.Thm_GroundTheory_Global_Cyclotomic_toPadicInt_degree
import Theorems.hex_6b.hex_66.Thm_GroundTheory_Global_Cyclotomic_toZModPow_toPadicInt
import Theorems.hex_1c.hex_5a.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_castHom_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (r : ℕ+) (q : Nat.Primes) {n e a : ℕ} (hqr : (q : ℕ) ^ a ∣ (r : ℕ))
    (hna : n + e ≤ a) {σ : Gal(ℚ̄/ℚ)}
    (hσ : PadicInt.toZModPow n (Multiplicative.toAdd (degreeComponent q σ)) ≠ 0) :
    (q : ℕ) ^ e ∣ orderOf (degreeMod r σ) := by
  let f : Multiplicative (ZMod r) →* Multiplicative (ZMod ((q : ℕ) ^ a)) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hqr (ZMod ((q : ℕ) ^ a))).toAddMonoidHom
  refine dvd_trans ?_ (orderOf_map_dvd f _)
  have hf : f (degreeMod r σ) = Multiplicative.ofAdd
      (PadicInt.toZModPow a (Multiplicative.toAdd (degreeComponent q σ))) := by
    rw [← toPadicInt_degree, toZModPow_toPadicInt]
    exact congrArg Multiplicative.ofAdd
      (ProfiniteInteger.castHom_proj (m := primePowPNat (q : ℕ) a) hqr (Multiplicative.toAdd (degree σ)))
  rw [hf, orderOf_ofAdd_eq_addOrderOf]
  exact pow_dvd_addOrderOf_toZModPow hna hσ
end GroundTheory.ProfCoh.CyclotomicLayer

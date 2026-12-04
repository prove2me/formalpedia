-- Prove2me | solution 1 for GlobalTheory.UU.ProdTransl.value_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:58:10.255082+00:00
-- url     : https://prove2.me/submissions/b3e36341-416b-49c1-9f82-f9c4e3c99869

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubNDescentTelescope
import Definitions.hex_02.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompOneLeft
import Definitions.hex_8d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLimitUnit
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionTranslateTorus
import Definitions.hex_7b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProdExpOppositeTranslates
import Theorems.hex_25.hex_3b.Thm_GlobalTheory_cubN_descent_opposite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ProdTransl
namespace GlobalTheory.UU.ProdTransl
theorem _root_.solution {A A' B O : Type} [CommGroup A] [CommGroup A'] [CommGroup B] [CommRing O] (Θ : B → B → B → Oˣ)
    (θ' : A' → A' → A' → Oˣ) (p : A →* B) (q : A →* A') (W : A → Oˣ) (hc : IsCub θ')
    (h : ∀ x y u, θ' (q x) (q y) (q u) * W (x * y) * W (x * u) * W (y * u) * W 1 =
      W (x * y * u) * W x * W y * W u * Θ (p x) (p y) (p u)) (k : ℕ) (x y : A) (hx : q x = 1) (X Y : B) (hX : X = p x)
    (hY : Y = p y) (n n' : Oˣ) (hn : n * W 1 = W x) (hn' : n' * W 1 = W (x ^ k)⁻¹) (s s' t : O)
    (ht : t = (cubN Θ k 1 X Y * Θ Y (X ^ k) (X ^ k)⁻¹ * (n ^ k * n')).val * (s * s')) :
    (W y).val ^ (k + 1) * t = (W (x * y)).val ^ k * s * ((W ((x ^ k)⁻¹ * y)).val ^ 1 * s') := by
  have e := cubN_descent_opposite A A' Oˣ (fun a b c => Θ (p a) (p b) (p c)) θ' q W hc h k x y hx
  have c : cubN (fun a b c => Θ (p a) (p b) (p c)) k 1 x y = cubN Θ k 1 (p x) (p y) := by
    simp only [cubN, map_mul, map_one, map_pow]
  rw [c, map_inv, map_pow, ← hX, ← hY, ← hn, ← hn', mul_comm y, mul_pow] at e
  have e' : W y ^ (k + 1) * (cubN Θ k 1 X Y * Θ Y (X ^ k) (X ^ k)⁻¹ * (n ^ k * n')) =
      W (x * y) ^ k * W ((x ^ k)⁻¹ * y) := by
    apply mul_right_cancel (b := W 1 ^ (k + 1))
    rw [← e, pow_succ (W 1)]
    generalize W y ^ (k + 1) = u₁
    generalize W 1 ^ k = u₂
    generalize n ^ k = u₃
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel
  have e'' := congrArg Units.val e'
  rw [Units.val_mul, Units.val_mul (W (x * y) ^ k), Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at e''
  rw [ht, ← _root_.mul_assoc, e'']
  ring
end GlobalTheory.UU.ProdTransl

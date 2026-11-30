-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.eq_zero_of_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:58.718011+00:00
-- url     : https://prove2.me/submissions/69499e80-ed18-4677-bd11-4c126c648db9

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
import Theorems.hex_a1.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyGen_zero_f
import Theorems.hex_a1.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyGen_smul_f
import Theorems.hex_7e.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_regular
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
variable {R : Type} [CommRing R] {Y : Scheme.{0}}
variable {p : Y ⟶ Sp R} {M : LB Y}
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
theorem _root_.solution [IsDomain R] [Flat p] {a : R} (ha : a ≠ 0) {s : SecMod p M}
    (h : a • s = 0) : s = 0 := by
  refine SecMod.ext fun i => fn_ext fun y hy => cst_regular p y ha ?_
  have e := congrArg (gs (𝟙 Y) y (M.U i)) (congrArg (fun s : SecMod p M => LB.Sec.f s i) h)
  simp only [smul_f, zero_f] at e
  rw [gs_mul _ y _ hy, gs_constFn p _ _ y hy, Category.id_comp] at e
  have z : gs (𝟙 Y) y (M.U i) (0 : Γ(Y, M.U i)) = 0 := by
    rw [gs_eq _ y _ hy]
    exact map_zero (CommRingCat.Hom.hom (Y.presheaf.germ (𝟙 Y ⁻¹ᵁ M.U i) y hy))
  show cst p y a * _ = cst p y a * gs (𝟙 Y) y (M.U i) (0 : Γ(Y, M.U i))
  rw [z, MulZeroClass.mul_zero]
  exact e.trans z
end GlobalTheory.CompanionTheory.Ar.Sl.KeyGen

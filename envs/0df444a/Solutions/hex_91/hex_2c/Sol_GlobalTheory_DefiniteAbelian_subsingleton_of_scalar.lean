-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.subsingleton_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:36.453908+00:00
-- url     : https://prove2.me/submissions/b6bbc46a-5400-4990-9d31-d485ffe8c9b2

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {X k : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [Field k]
    (u : X →+ X) {m d : ℕ} (hd : d.Prime) (hm : 4 * m = 1 + d) (hu : ∀ x, u (u x) + m • x = u x) (c : k)
    (hc : ∀ (f : X →+ k) x, f (u x) = c * f x) : Subsingleton X := by
  classical
  by_contra hX
  rw [not_subsingleton_iff_nontrivial] at hX
  let b := Module.Free.chooseBasis ℤ X
  let J := Module.Free.ChooseBasisIndex ℤ X
  obtain ⟨i₀⟩ : Nonempty J := b.index_nonempty
  let U : Matrix J J ℤ := LinearMap.toMatrix b b u.toIntLinearMap
  have hU : U * U + (m : Matrix J J ℤ) = U := by
    have : u.toIntLinearMap * u.toIntLinearMap + (m : Module.End ℤ X) = u.toIntLinearMap := by
      ext x; simpa using hu x
    have h2 := congrArg (LinearMap.toMatrixAlgEquiv b) this
    rwa [map_add, map_mul, map_natCast] at h2
  have hco : ∀ i j, ((U i j : ℤ) : k) = c * ((1 : Matrix J J ℤ) i j : ℤ) := fun i j => by
    have := hc ((Int.castAddHom k).comp (b.coord i).toAddMonoidHom) (b j)
    simpa [U, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm] using this
  let n : ℤ := U i₀ i₀
  have hn : (n : k) = c := by simpa using hco i₀ i₀
  let l := ringChar k
  have hdiv : ∀ i j, (l : ℤ) ∣ (U - (n : Matrix J J ℤ)) i j := fun i j => by
    rw [← CharP.intCast_eq_zero_iff k l, Matrix.sub_apply, Int.cast_sub, hco, ← hn, Matrix.intCast_apply, Matrix.one_apply]
    split_ifs <;> simp
  choose B hB using hdiv
  let B' : Matrix J J ℤ := Matrix.of B
  have hUB : U = (l : Matrix J J ℤ) * B' + (n : Matrix J J ℤ) := by
    rw [← sub_eq_iff_eq_add, ← nsmul_eq_mul]
    ext i j
    rw [hB]; simp [B']
  let ψ : Matrix J J ℤ →+* Module.End ℂ (J → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := J)).toRingEquiv.toRingHom.comp (Int.castRingHom ℂ).mapMatrix
  have : Nonempty J := ⟨i₀⟩
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (ψ B')
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hint : IsIntegral ℤ z := by
    obtain ⟨p, hp, hp0⟩ : IsIntegral ℤ (ψ B') := (Algebra.IsIntegral.isIntegral (R := ℤ) B').map ψ.toIntAlgHom
    refine ⟨p, hp, ?_⟩
    have e := Module.End.aeval_apply_of_hasEigenvector (p := p.map (algebraMap ℤ ℂ)) hv
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hp0, Polynomial.eval_map] at e
    exact (smul_eq_zero.1 e.symm).resolve_right hv.2
  have hUv : ψ U v = ((l : ℂ) * z + n) • v := by
    rw [hUB, map_add, map_mul, map_natCast, map_intCast, LinearMap.add_apply, Module.End.mul_apply, hv.apply_eq_smul,
      Module.End.natCast_apply, Module.End.intCast_apply, add_smul, mul_smul, Nat.cast_smul_eq_nsmul,
      Int.cast_smul_eq_zsmul]
  set y : ℂ := (l : ℂ) * z + n with hy
  have hy2 : y * y + m = y := by
    have e := congrArg (fun M => ψ M v) hU
    simp only [map_add, map_mul, map_natCast, LinearMap.add_apply, Module.End.mul_apply, hUv, map_smul,
      Module.End.natCast_apply] at e
    have hcast : ψ (m : Matrix J J ℤ) = (m : Module.End ℂ (J → ℂ)) := map_natCast ψ m
    rw [hcast, Module.End.natCast_apply, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul] at e
    exact smul_left_injective ℂ hv.2 e
  have hm' : (4 : ℝ) * m = 1 + d := by exact_mod_cast hm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hre := congrArg Complex.re hy2
  have him := congrArg Complex.im hy2
  simp at hre him
  have h1 : y.re = 1 / 2 := by
    by_contra h
    have h0 : y.im = 0 := by
      have : (2 * y.re - 1) * y.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left fun e => h (by linarith)
    rw [h0] at hre
    nlinarith [sq_nonneg (2 * y.re - 1)]
  have h2 : 4 * (y.im * y.im) = d := by rw [h1] at hre; linarith
  have h3 : y.im = l * z.im := by simp [hy]
  have hint2 : IsIntegral ℤ ((z - starRingEnd ℂ z) ^ 2) :=
    (hint.sub (hint.map (starRingEnd ℂ).toIntAlgHom)).pow 2
  have hl0 : (l : ℝ) ≠ 0 := by
    intro e
    rw [h3, e] at h2
    linarith
  have hq : (z - starRingEnd ℂ z) ^ 2 = algebraMap ℚ ℂ (-(d : ℚ) / (l : ℚ) ^ 2) := by
    rw [Complex.sub_conj, mul_pow, Complex.I_sq]
    have : (2 * z.im) ^ 2 = (d : ℝ) / (l : ℝ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hl0), ← h2, h3]; ring
    rw [← Complex.ofReal_pow, this]
    simp [neg_div]
  rw [hq, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at hint2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint2
  have hl0' : (l : ℚ) ≠ 0 := by exact_mod_cast hl0
  have ht' : (d : ℤ) = (l : ℤ) * l * (-t) := by
    have : (d : ℚ) = (l : ℚ) * l * (-t) := by
      rw [eq_intCast] at ht
      rw [ht]; field_simp
    exact_mod_cast this
  have hdv : l * l ∣ d := by exact_mod_cast (Dvd.intro _ ht'.symm : (l : ℤ) * l ∣ d)
  exact CharP.ringChar_ne_one (R := k) (Nat.isUnit_iff.1 (hd.squarefree l hdv))
end GlobalTheory.DefiniteAbelian

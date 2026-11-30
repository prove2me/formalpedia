-- Prove2me | solution 1 for GlobalTheory.Dict.Poisson.half_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:39.593688+00:00
-- url     : https://prove2.me/submissions/ec53cb79-39be-474e-b9d2-5507211afb24

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
import Theorems.hex_78.hex_6e.Thm_GlobalTheory_Dict_Poisson_ctr_smul
import Theorems.hex_58.hex_c7.Thm_GlobalTheory_Dict_Poisson_smul_mem_std
import Theorems.hex_3e.hex_d9.Thm_GlobalTheory_Dict_Poisson_nat_smul_mem_smul
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_91.hex_1d.Thm_GlobalTheory_SW_TensLat_int_smul_mem
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat GlobalTheory.SW.Base
open scoped ComplexConjugate Real Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {M N s : ℕ} {Λ : Lt E n} {L : Lt E r} {P Q : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Poisson
theorem _root_.solution (hΛ : Λ ∈ Vset E n M) (hsM : s.Coprime M)
    (hs : ∀ v ∈ Λ, (s : E) • v ∈ stdL E n) (hMP : (M : 𝓞 E) ∈ P) (hNP : (N : 𝓞 E) ∈ P)
    (hN : ∀ v ∈ stdL E n, (N : E) • v ∈ Λ) {Y : Matrix (Fin n) (Fin r) E} {t : 𝓞 E}
    (h : ∀ k, ∃ u ∈ L, t • Y k = (2 * N) • u) {v : Fin n → E} (hv : v ∈ Λ) :
    t • ctr ((2 : E)⁻¹ • Y) v ∈ P • L := by
  choose u hu hYu using h
  have hstd : ∀ x ∈ stdL E n, ∀ k, IsIntegral ℤ (x k) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      intro k
      by_cases hka : k = a
      · subst hka; simpa using isIntegral_one
      · simpa [Pi.single_apply, hka] using isIntegral_zero
    | zero => intro k; exact isIntegral_zero
    | add x y _ _ h1 h2 => intro k; exact (h1 k).add (h2 k)
    | smul c x _ h =>
      intro k
      rw [Pi.smul_apply, Algebra.smul_def]
      exact (RingOfIntegers.isIntegral_coe c).mul (h k)
  have e : t • ctr ((2 : E)⁻¹ • Y) v = ∑ k, cc (v k) • ((N : E) • u k) := by
    rw [ctr_smul, ctr, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm t ((2 : E)⁻¹), smul_comm t (cc (v k)), hYu k, ← Nat.cast_smul_eq_nsmul E,
      Nat.cast_mul, Nat.cast_ofNat]
    simp only [smul_smul]
    congr 1
    ring
  rw [e]
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hsM
  have hab' : (a : E) * s + b * M = 1 := by exact_mod_cast hab
  refine Submodule.sum_mem _ fun k _ => ?_
  have c1 : cc ((s : E) * v k) = (s : E) * cc (v k) := by simp [cc]
  have c2 : cc ((N : E) * v k) = (N : E) * cc (v k) := by simp [cc]
  have e2 : cc (v k) • ((N : E) • u k) = (a : E) • ((N : E) • (cc ((s : E) * v k) • u k)) +
      (b : E) • ((M : E) • (cc ((N : E) * v k) • u k)) := by
    rw [c1, c2]
    simp only [smul_smul, ← add_smul]
    congr 1
    linear_combination (-(cc (v k) * (N : E))) * hab'
  rw [e2]
  have i1 : IsIntegral ℤ (cc ((s : E) * v k)) := map_isIntegral_int _ (hstd _ (hs v hv) k)
  have i2 : IsIntegral ℤ (cc ((N : E) * v k)) :=
    map_isIntegral_int _ (hstd _ (smul_mem_std hΛ hN hv) k)
  refine add_mem ?_ ?_
  · rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (nat_smul_mem_smul hNP (int_smul_mem i1 (hu k))) a
  · rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (nat_smul_mem_smul hMP (int_smul_mem i2 (hu k))) b
end GlobalTheory.Dict.Poisson

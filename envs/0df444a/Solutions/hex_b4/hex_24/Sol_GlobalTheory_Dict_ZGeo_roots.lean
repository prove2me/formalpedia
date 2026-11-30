-- Prove2me | solution 1 for GlobalTheory.Dict.ZGeo.roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:06:55.594083+00:00
-- url     : https://prove2.me/submissions/b770f437-42d8-43ff-a452-cd59496fae8f

import Mathlib
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_67.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreIsotropicPointsInjectiveRoots
import Theorems.hex_77.hex_ca.Thm_GlobalTheory_Dict_ZGeo_ex_add
import Theorems.hex_9a.hex_72.Thm_GlobalTheory_Dict_ZGeo_ex_pow
import Theorems.hex_62.hex_2f.Thm_GlobalTheory_Dict_ZGeo_ex_of_mem
import Theorems.hex_1d.hex_47.Thm_GlobalTheory_Dict_ZGeo_ex_act
import Theorems.hex_36.hex_af.Thm_GlobalTheory_Dict_ZGeo_nsmul_inv_smul
import Theorems.hex_15.hex_e5.Thm_GlobalTheory_Dict_ZGeo_levPt_levRep
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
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
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ZGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw} {x : Frame X.Ψ r}
  {L : Lt E r} {y : FrPt Xo c ℂ} (A : AnFib X bas idx e x L y)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Dict.ZGeo
theorem _root_.solution {N : ℕ} (hN : 0 < N) {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hm : IsMark l L mk) (hA : A.Marked mk)
    (hM : l.M ∣ N) {Y : Fin r → E} {q : LevQ Dw l}
    (h1 : ∃ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), Submodule.Quotient.mk a = q ∧ Y - ((l.M : E)⁻¹) • mk a ∈ L)
    (h2 : ∃ j : ℕ, ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • Y = (2 * N) • u) :
    A.ex (pv X idx x ((N : E)⁻¹ • Y)) ^ N = levPt Xo y.x (levRep q) ∧
      (∃ j : ℕ, KilledBy Xo (l.Mb ^ j) (A.ex (pv X idx x ((N : E)⁻¹ • Y)))) ∧
      ∃ u ∈ L, (N ^ 2 : ℕ) • ((N : E)⁻¹ • Y) = (2 : ℕ) • u := by
  have hN0 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨a, ha, hq, hw⟩ := h1
  obtain ⟨j, hj⟩ := h2
  refine ⟨?_, ⟨j, ?_⟩, ?_⟩
  · rw [GlobalTheory.Dict.ZGeo.ex_pow, nsmul_inv_smul hN, ← hq, levPt_levRep, hA a ha,
      ← sub_add_cancel Y ((l.M : E)⁻¹ • mk a), GlobalTheory.Dict.ZGeo.ex_add, ex_of_mem A hw, _root_.one_mul]
  · intro s hs
    rw [ex_act]
    apply ex_of_mem A
    obtain ⟨w, hw', hsw⟩ := hj s hs
    have e : (s : E) • ((N : E)⁻¹ • Y) = w + w := by
      funext t
      have h3 := congrFun hsw t
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h3 ⊢
      have hs' : algebraMap (𝓞 E) E s = (s : E) := rfl
      rw [Algebra.smul_def, hs'] at h3
      field_simp
      linear_combination h3
    rw [e]
    exact L.add_mem hw' hw'
  · have hMb : ((l.M : ℕ) : 𝓞 E) ∈ l.Mb := by
      have hm2 : ((l.M : ℕ) : 𝓞 E) ∈ l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
        rw [l.prod]
        exact Ideal.mem_span_singleton_self _
      exact SetLike.le_def.1 (Ideal.mul_le_left (I := l.Mb) (J := l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E))) hm2
    obtain ⟨u', hu', hsu⟩ := hj _ (Ideal.pow_mem_pow hMb j)
    obtain ⟨t, ht⟩ := (l.odd.pow : Odd (l.M ^ j))
    obtain ⟨k, hk⟩ := hM
    have hM0 : 0 < l.M := by have := l.three_le; omega
    have e1 : N • ((l.M : E)⁻¹ • mk a) = k • mk a := by
      rw [hk, mul_comm, mul_smul, nsmul_inv_smul hM0]
    have hV : N • Y ∈ L := by
      have e2 : N • Y = N • (Y - (l.M : E)⁻¹ • mk a) + N • ((l.M : E)⁻¹ • mk a) := by
        rw [← smul_add, sub_add_cancel]
      rw [e2, e1]
      exact L.add_mem (nsmul_mem hw N) (nsmul_mem (hm.mem a) k)
    refine ⟨N • N • u' - t • (N • Y), L.sub_mem (nsmul_mem (nsmul_mem hu' N) N) (nsmul_mem hV t), ?_⟩
    have ht' : ((l.M : E)) ^ j = 2 * (t : E) + 1 := by exact_mod_cast ht
    funext i
    have h3 := congrFun hsu i
    simp only [← Nat.cast_smul_eq_nsmul E] at h3 ⊢
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h3 ⊢
    rw [Algebra.smul_def, map_pow, map_natCast, ht'] at h3
    have hh : (N : E) ^ 2 * ((N : E)⁻¹ * Y i) = N * Y i := by
      rw [sq, _root_.mul_assoc, mul_inv_cancel_left₀ hN0]
    linear_combination hh + (N : E) * h3
end GlobalTheory.Dict.ZGeo

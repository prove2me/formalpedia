-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.coeff_of_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:25.535907+00:00
-- url     : https://prove2.me/submissions/758108a8-6dfe-4107-b07d-5e35c47ef5ac

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Theorems.hex_5e.hex_e1.Thm_PositivityTheory_Xgf_OntoKer_P_smul
import Theorems.hex_e3.hex_88.Thm_PositivityTheory_Xgf_OntoKer_linIndep
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {P : D.La →+ (Fin g → ℂ)}
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution (hP : IsPeriod D ty P) (b : Fin g → Bool) (a : ∀ k, PureType.lat hP (sgnRt H (b k))) (N : ℕ)
    (hN0 : 0 < N) (hN : ∀ y : D.La, N • y ∈ Submodule.span (OK H) (Set.range fun k => (a k : D.La)))
    (s : Fin g → ℂ) (y : D.La) (hs : ∑ k, s k • P (a k) = P y) :
    ∃ α : Fin g → OK H, ∀ k, (N : ℂ) * s k = kap ty H (b k) (α k) := by
  have hli := linIndep hP b a N hN0 hN
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (OK H)).1 (hN y)
  refine ⟨c, fun k => ?_⟩
  have e1 : ∑ k, ((N : ℂ) * s k) • P (a k) = (N : ℂ) • P y := by
    simp only [mul_smul, ← Finset.smul_sum, hs]
  have e2 : ∑ k, kap ty H (b k) (c k) • P (a k) = (N : ℂ) • P y := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← hc, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subalgebra.smul_def, P_smul hP (a k) (c k)]
  have hsum : ∑ k, ((N : ℂ) * s k - kap ty H (b k) (c k)) • P (a k) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, e1, e2, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ hsum k)
end PositivityTheory.Xgf.OntoKer

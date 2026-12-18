-- Prove2me | solution 1 for GlobalTheory.CovHt.DeepOfSrc.mean_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:58:37.061631+00:00
-- url     : https://prove2.me/submissions/651d8a89-8bc3-43fc-abf4-58a7be483c7c

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionaryStatement
import Definitions.hex_ed.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainmentStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalSystemOfSiegelStatement
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_b6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivial
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepStOfSrcSt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_f3.hex_3a.Thm_Formalism_L2_Pj_Par_F_eq
import Theorems.hex_b1.hex_7a.Thm_Formalism_MainNotions_GL3Theta_IsModel_toU
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_af.hex_9a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CoveringAbelianLocusSmooth_IsChartAt_unif
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_60.hex_65.Thm_GlobalTheory_ShFam_Lv_F_eq
import Theorems.hex_be.hex_e2.Thm_GlobalTheory_ShFam_exists_lv_iff
import Theorems.hex_13.hex_c7.Thm_GlobalTheory_ShFam_nonempty_src_of_sig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.DeepOfSrc
open GlobalTheory.ShFam
namespace GlobalTheory.CovHt.DeepOfSrc
theorem _root_.solution {C : ℝ} (hS : SrcAt C) (hx : SysExSt) (D : D7) (A : Amb D) (Dw : Datum A.H) (l : Level A.H)
    (Xo : Moduli Dw l) (N : ℕ) (hN : Dw.p + Dw.q = N) (hq : Dw.q < Dw.p) (hq0 : 0 < Dw.q) (hf : 2 < D.R.f * (N - 1))
    (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (hL : IsLargeFor A l.M')
    (hc : l.M'.primeFactors.card ≤ 15) :
    ∃ c' : Coeff l, c'.F = fieldLL D ∧ ∃ U' : UnfFam Xo c' N (-D.host.xi0),
      MeanAll (fun σ => GlobalTheory.ThetaDictCompare.toU (U'.U σ)) (xiR D) (ell D) C := by
  obtain ⟨κ, rfl⟩ := (exists_lv_iff A l).2 ⟨hg, hL⟩
  have hX := fun l => GlobalTheory.Moduli.moduli_scheme_exists _ A.H Dw l (by omega)
  obtain ⟨X, hXo⟩ : ∃ X : ∀ l : Level A.H, Moduli Dw l, X κ.l = Xo :=
    ⟨Function.update (fun l => (hX l).some) κ.l Xo, Function.update_self ..⟩
  subst hXo
  obtain ⟨s, ⟨t⟩⟩ := hx _ A.H Dw (by omega) X
  let S : Sig A N Dw.p := ⟨Dw, rfl, hN, by omega, X, s, t⟩
  obtain ⟨z⟩ := nonempty_src_of_sig S κ
  exact ⟨κ.c, κ.F_eq, z.unif, hS D A N Dw.p S κ z (by omega) (by omega) hf hc⟩
end GlobalTheory.CovHt.DeepOfSrc

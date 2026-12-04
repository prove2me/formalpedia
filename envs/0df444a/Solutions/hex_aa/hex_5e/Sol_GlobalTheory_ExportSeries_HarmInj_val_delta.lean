-- Prove2me | solution 1 for GlobalTheory.ExportSeries.HarmInj.val_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:38:03.021999+00:00
-- url     : https://prove2.me/submissions/8547c6b9-f85b-48c1-86db-1e69828f16d4

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
import Theorems.hex_77.hex_5e.Thm_GlobalTheory_ExportSeries_HarmInj_val_plus
import Theorems.hex_0f.hex_85.Thm_GlobalTheory_ExportSeries_HarmInj_val_minus
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
namespace GlobalTheory.ExportSeries.HarmInj
theorem _root_.solution {D : D7} {m n : ℕ} (w : Weight D n) (hG : w.Good) (hm : ∀ τ, w.p τ + w.q τ ≤ m) (y : GLR D n)
    (h0 : ∀ τ (a b : Fin n), b < a → (y τ).val a b = 0) (h1 : ∀ τ a, (y τ).val a a = 1)
    (h0' : ∀ τ (a b : Fin n), b < a → ((y τ)⁻¹).val a b = 0) (h1' : ∀ τ a, ((y τ)⁻¹).val a a = 1) :
    MvPolynomial.aeval (fockPt w.p y) (w.delta m) = ∏ τ, ∏ i ∈ Finset.range (w.q τ),
      revSign (i + 1) ^ (w.am τ i - if i + 1 < w.q τ then w.am τ (i + 1) else 0) := by
  rw [Weight.delta, delta, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hle := hG.le τ
  have hmτ := hm τ
  rw [deltaAt, map_mul, map_prod, map_prod, Finset.prod_eq_one, one_mul]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [map_pow, val_minus w.p y τ (i + 1) (by omega) (by omega) (h0' τ) (h1' τ)]
  · intro i hi
    have hi := Finset.mem_range.1 hi
    rw [map_pow, val_plus w.p y τ (i + 1) (by omega) (by omega) (by omega) (h0 τ) (h1 τ), one_pow]
end GlobalTheory.ExportSeries.HarmInj

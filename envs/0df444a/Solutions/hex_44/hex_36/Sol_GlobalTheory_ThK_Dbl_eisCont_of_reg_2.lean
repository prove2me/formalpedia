-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.eisCont_of_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:49.905861+00:00
-- url     : https://prove2.me/submissions/1144fb65-98b1-4892-a2e3-34b1f9a51275

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_77.hex_44.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EisCont
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_ThK_Dbl_one_le_height_GL2
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_ThK_Dbl_An_RegOn_mono
import Theorems.hex_81.hex_60.Thm_GlobalTheory_ThK_Dbl_An_Reg_contAt
import Theorems.hex_aa.hex_16.Thm_GlobalTheory_ThK_Dbl_An_Reg_eventually
import Theorems.hex_2c.hex_40.Thm_GlobalTheory_ThK_Dbl_An_Reg_punct
import Theorems.hex_73.hex_d2.Thm_GlobalTheory_ThK_Dbl_An_Reg_remove
import Theorems.hex_2d.hex_ef.Thm_GlobalTheory_ThK_Dbl_An_preconn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution {f Ê : ℂ → G2 σ Y → ℂ} {t : ℝ} (h1 : ∀ s : ℂ, t < s.re → ∀ x, HasSum (eisTerm (f s) x) (Ê s x))
    (h2 : ∀ x, DifferentiableOn ℂ (Ê · x) {s | t < s.re})
    (h3 : ∀ s₀, ∃ (k : ℕ) (H : ℂ → G2 σ Y → ℂ), An.Reg (fun x : G2 σ Y => (ht2 x : ℝ)) H s₀ ∧
      ∀ᶠ s in 𝓝[≠] s₀, ∀ x, H s x = (s - s₀) ^ k * Ê s x) :
    ∃ U, IsEisCont f U Ê ∧ ∀ s₀, ∃ k, IsRegAt Ê s₀ k := by
  have disc : ∀ s : ℂ, ∀ᶠ z in 𝓝[≠] s, z ∈ {s | An.Reg (fun x : G2 σ Y => (ht2 x : ℝ)) Ê s} := fun s =>
    let ⟨_, _, a, e⟩ := h3 s
    a.punct one_le_height_GL2 e
  refine ⟨_, ⟨isOpen_iff_mem_nhds.2 fun s hs => hs.eventually, An.preconn disc, disc, ⟨t, fun s hs => ⟨?_, h1 s hs⟩⟩,
    fun x s hs => ?_, fun y hy => (An.Reg.contAt hy.1 y.2).continuousWithinAt, fun s hs => ?_⟩, fun s => ?_⟩
  · obtain ⟨_, _, a, e⟩ := h3 s
    exact a.remove one_le_height_GL2 e ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs) h2
  · obtain ⟨S, hS, a⟩ := hs
    exact ((a.hol x).differentiableAt hS).differentiableWithinAt
  · obtain ⟨S, hS, -, -, C, N, hC⟩ := hs
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hS
    exact ⟨r, C, N, r0, fun z hz => hC z (hr hz)⟩
  · obtain ⟨k, H, ⟨S, hS, a⟩, e⟩ := h3 s
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (inter_mem hS (eventually_nhdsWithin_iff.1 e))
    have b := a.mono fun z hz => (hr hz).1
    exact ⟨k, r, H, r0, fun z hz => (hr hz).2, b.hol, b.cont, b.grow⟩
end GlobalTheory.ThK.Dbl

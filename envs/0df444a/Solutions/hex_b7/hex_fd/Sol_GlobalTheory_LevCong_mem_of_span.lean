-- Prove2me | solution 1 for GlobalTheory.LevCong.mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:46.940722+00:00
-- url     : https://prove2.me/submissions/f33f5a08-84ec-41c6-a23f-8c323eebd226

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_06.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportCongruenceOfFrameVectors
import Theorems.hex_d7.hex_5e.Thm_GlobalTheory_LevCong_toAf_mem_hatV
import Theorems.hex_77.hex_92.Thm_GlobalTheory_LevCong_hatV_mono
import Theorems.hex_da.hex_37.Thm_GlobalTheory_LevCong_toAf_sub
import Theorems.hex_60.hex_77.Thm_GlobalTheory_LevCong_toAf_zero
import Theorems.hex_93.hex_c4.Thm_GlobalTheory_LevCong_smul_mem_hatV
import Theorems.hex_e4.hex_ac.Thm_GlobalTheory_LevCong_fadd
import Theorems.hex_7f.hex_6c.Thm_GlobalTheory_LevCong_fsmul
import Theorems.hex_54.hex_60.Thm_GlobalTheory_LevCong_sum_sub_one
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevCong
variable {D : D7}
namespace GlobalTheory.LevCong
theorem _root_.solution {r : ℕ} (Λ : Lt D.host.E r) (β : Fin r → Fin r → D.host.E) (𝔪 I : Ideal (𝓞 D.host.E))
    (hβ : ∀ i, β i ∈ Λ) (h𝔪I : 𝔪 ≤ I) (m : Matrix (Fin r) (Fin r) (AfE D))
    (κ' : Matrix (Fin r) (Fin r) (𝓞 D.host.E))
    (hκ : ∀ i j, κ' i j - (1 : Matrix (Fin r) (Fin r) (𝓞 D.host.E)) i j ∈ I)
    (hfr : ∀ i, m *ᵥ toAf (β i) - toAf (∑ j, κ' j i • β j) ∈ hatV (𝔪 • Λ)) :
    ∀ s ∈ Submodule.span (𝓞 D.host.E) (Set.range β), m *ᵥ toAf (D := D) s - toAf s ∈ hatV (I • Λ) := by
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have e : m *ᵥ toAf (D := D) (β i) - toAf (β i) = (m *ᵥ toAf (β i) - toAf (∑ j, κ' j i • β j)) +
        toAf (∑ j, (κ' j i - (1 : Matrix (Fin r) (Fin r) (𝓞 D.host.E)) j i) • β j) := by
      rw [sum_sub_one, toAf_sub, sub_add_sub_cancel]
    rw [e]
    exact add_mem (hatV_mono (Submodule.smul_mono_left h𝔪I) (hfr i))
      (toAf_mem_hatV (sum_mem fun j _ => Submodule.smul_mem_smul (hκ j i) (hβ j)))
  | zero => rw [toAf_zero, Matrix.mulVec_zero, sub_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [fadd]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [fsmul]; exact smul_mem_hatV c (fun y hy => Submodule.smul_mem _ c hy) hx
end GlobalTheory.LevCong

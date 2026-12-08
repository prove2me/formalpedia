-- Prove2me | solution 1 for GlobalTheory.LatAlmostStd.eventually_latV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:07:16.845322+00:00
-- url     : https://prove2.me/submissions/5ca37f68-b2a2-4966-b5ed-d3fc2289d17e

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntSmulMemOfFg
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Theorems.hex_03.hex_8b.Thm_GlobalTheory_LatAlmostStd_exists_commensurable
import Theorems.hex_01.hex_89.Thm_GlobalTheory_LatAlmostStd_intSupp_single_mul
import Theorems.hex_05.hex_65.Thm_GlobalTheory_LatAlmostStd_IntSupp_inv_smul
import Theorems.hex_83.hex_93.Thm_GlobalTheory_LatAlmostStd_tmul_eq
import Theorems.hex_ec.hex_55.Thm_GlobalTheory_LatAlmostStd_eventually_notMem
import Theorems.hex_fb.hex_cb.Thm_GlobalTheory_LatAlmostStd_smul_eq_of_mem_idAt
import Theorems.hex_f8.hex_99.Thm_GlobalTheory_LatAlmostStd_tmul_mem_intAt
import Theorems.hex_ea.hex_45.Thm_GlobalTheory_LatAlmostStd_plc_tmul
import Theorems.hex_38.hex_bb.Thm_GlobalTheory_LatAlmostStd_plc_finPart
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatAlmostStd
variable {D : D7}
namespace GlobalTheory.LatAlmostStd
theorem _root_.solution : ∀ (D : D7) (S : HSp D) (L : Lat S), Submodule.IsLattice D.host.E L → ∀ᶠ v : Pl D in cofinite, ∀ y : Fin S.rank → AE D, y ∈ latV S L (· = v) ↔ ∀ i, y i ∈ intAt D (· = v) := by
  intro D S L hL
  obtain ⟨N, hN, h₁, h₂⟩ := exists_commensurable L hL
  filter_upwards [eventually_notMem (F := D.host.F) hN] with v hv y
  constructor
  · intro hy i
    have hle : latV S L (· = v) ≤ (intGrp D (· = v)).comap (Pi.evalAddMonoidHom (fun _ => AE D) i) := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨α, hα, hs, _, rfl, x, hx, rfl⟩
      obtain ⟨o, ho⟩ := h₁ x hx i
      change (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 * x i) : AE D) ∈ intAt D (· = v)
      rw [one_mul, tmul_eq α _ hN, ← ho]
      exact tmul_mem_intAt (IntSupp.inv_smul ⟨hα, hs⟩ hv) o
    exact hle hy
  · intro hy
    rw [← Finset.univ_sum_single y]
    refine sum_mem fun i _ => ?_
    have hle : intAE D ≤ (latV S L (· = v)).comap ((AddMonoidHom.single (fun _ => AE D) i).comp (plc v)) := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨α, hα, o, rfl⟩
      have h := (intSupp_single_mul v hα).inv_smul hv
      refine AddSubgroup.subset_closure ⟨_, h.1, h.2, 1, rfl, _, h₂ i o, ?_⟩
      change (Pi.single i (plc v _) : Fin S.rank → AE D) = _
      rw [plc_tmul, tmul_eq _ _ hN]
      ext j
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero, TensorProduct.tmul_zero]
    have h := hle (hy i).2
    change (Pi.single i (plc v _) : Fin S.rank → AE D) ∈ latV S L (· = v) at h
    rwa [plc_finPart, smul_eq_of_mem_idAt (hy i).1] at h
end GlobalTheory.LatAlmostStd

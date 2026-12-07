-- Prove2me | solution 2 for GlobalTheory.RowIndex.volume_ratio_eq_signature_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:33:21.714619+00:00
-- url     : https://prove2.me/submissions/8a9fe398-0e06-4a4b-a0ea-52f7be280efd

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Theorems.hex_ec.hex_69.Thm_GlobalTheory_RowIndex_mem_mL
import Theorems.hex_de.hex_90.Thm_GlobalTheory_RowIndex_mem_span_of_zmod
import Theorems.hex_2b.hex_a3.Thm_GlobalTheory_RowIndex_vol_ratio_frame
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c5.hex_98.Thm_GlobalTheory_RowIndex_split_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open GlobalTheory.RowLev GlobalTheory.RowLev.Inhab IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D),
    (X.B.μf X.B.I.Kset).toReal / X.volK2 = Formalism.MainNotions.StandardLattice.idxSig D (D.host.g 0) (D.host.g 1) := by
  intro D X
  have hm := D.R.two_le_m
  obtain ⟨a, ha⟩ := D.R.m_even
  have hN : D.R.r = D.R.rS + D.R.k + 1 + D.R.rS := by unfold Ranks.r Ranks.rS; omega
  have hE : Module.finrank ℚ D.host.E = 2 * D.R.f := by
    rw [D.host.finrank_cmField, Ranks.f, Ranks.n]
    ring
  have hs := fun i => split_facts X.ιE (D.host.g_prime i) (D.nd.g_split i)
  obtain ⟨i1, i2, i3⟩ := X.vectorsInLattice
  obtain ⟨y, hy, ey⟩ := mem_mL.1 (X.ew_full _ i2)
  refine vol_ratio_frame hN X.n_eq D.host.g D.host.g_prime D.host.g_ne (fun i => (hs i).2.1) (fun i => (hs i).2.2)
    (by unfold Ranks.f Ranks.n; positivity) (fun i => (hs i).1.trans hE) X.B.g X.g_eq _ rfl ⟨X.ew, X.ew_int⟩ (Subtype.ext X.ew_idem)
    (Subtype.ext X.ew_orth) (fun a => ⟨X.e0 a, (i1 a).1⟩) (fun a => ⟨X.f0 a, (i1 a).2⟩) ⟨X.z0, i2⟩
    (fun i => ⟨X.bw i, (i3 i).1⟩) (fun i => ⟨X.bwd i, (i3 i).2⟩) ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    (fun a c => ⟨mem_span_of_zmod (X.gramIntegral a c).1, mem_span_of_zmod (X.gramIntegral a c).2.1, mem_span_of_zmod ?_⟩)
    (mem_span_of_zmod X.formsAtZero.1) (fun a => ⟨mem_span_of_zmod (X.formsAtZero.2 a).1, mem_span_of_zmod (X.formsAtZero.2 a).2⟩)
    (fun i => ⟨mem_span_of_zmod (X.weightVectorsIntegral i).1, mem_span_of_zmod (X.weightVectorsIntegral i).2.1, fun a =>
      ⟨mem_span_of_zmod ((X.weightVectorsIntegral i).2.2 a).1, mem_span_of_zmod ((X.weightVectorsIntegral i).2.2 a).2.1,
        mem_span_of_zmod ((X.weightVectorsIntegral i).2.2 a).2.2.1, mem_span_of_zmod ((X.weightVectorsIntegral i).2.2 a).2.2.2⟩⟩)
    (fun i j => mem_span_of_zmod ?_) (fun i => Subtype.ext (X.bw_w i).symm) X.B.μf
  · refine ey.trans ?_
    show _ = (((X.B.g : ℕ) : IntAf X.B.I.F X.B.I.E) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • y
    rw [Subring.coe_natCast]
  · have h := (X.gramIntegral a c).2.2
    split_ifs at h ⊢ <;> exact h
  · have h := X.bw_dual i j
    split_ifs at h ⊢ <;> exact h
end GlobalTheory.RowIndex

-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_goodW_exists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:29.66497+00:00
-- url     : https://prove2.me/submissions/0d7da3bb-bc6b-4056-875f-659b5d24a9ea

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_27.hex_c6.Thm_Formalism_MainNotions_S_Inh_amp_z_exists
import Theorems.hex_8d.hex_0b.Thm_Formalism_MainNotions_S_Inh_amp_kapN_pos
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (hθ : 0 < θ)
    (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    (hπ : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HType D.R.k D.R.rS z (uS D w τ))
    (hπ' : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HType D.R.k D.R.rS z (uS D w' τ))
    (hW : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HHaarW D.R.k D.R.rS z)
    (hG : amp_HHaarG D.R.k D.R.rS)
    (hQ : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HQuot D.R.k D.R.rS z) :
    ∃ W : LocW D.R.k D.R.rS, GoodW D τ w w' θ W := by
  obtain ⟨z, hzW, hzT⟩ := amp_z_exists D.R.k D.R.rS (Tr D w) hT.le
  obtain ⟨z', hzW', hzT'⟩ := amp_z_exists D.R.k D.R.rS (Tr D w') hT'.le
  have hz0 : 0 < Tz D.R.k D.R.rS z := by rw [hzT]; exact hT
  have hz0' : 0 < Tz D.R.k D.R.rS z' := by rw [hzT']; exact hT'
  obtain ⟨Wp, i1, i2, i3, π, hπ1⟩ := hπ z hzW hz0
  obtain ⟨Wq, j1, j2, j3, π', hπ2⟩ := hπ' z' hzW' hz0'
  obtain ⟨μW, hμW, hμW1⟩ := hW z hzW hz0
  obtain ⟨μW', hμW', hμW1'⟩ := hW z' hzW' hz0'
  obtain ⟨μG, hμG⟩ := hG
  have hk := amp_kapN_pos D θ hθ
  obtain ⟨νS, hνS⟩ := hQ z hzW hz0 μG μW (kapN D θ) hμG hμW hμW1 hk.1 hk.2
  obtain ⟨νS', hνS'⟩ := hQ z' hzW' hz0' μG μW' (kapN D θ) hμG hμW' hμW1' hk.1 hk.2
  exact ⟨{ Wp := Wp, p1 := i1, p2 := i2, p3 := i3, Wq := Wq, q1 := j1, q2 := j2, q3 := j3, π := π, π' := π', z := z, z' := z', μG := μG, μW := μW, μW' := μW', μN := haarLie (Nset D.R.k D.R.rS) (kapN D θ), νS := νS, νS' := νS' }, hπ1, hπ2, hzW, hzW', hzT, hzT', hμG, hμW, hμW1, hμW', hμW1', rfl, hνS, hνS'⟩
end Formalism.MainNotions.S.Inh
